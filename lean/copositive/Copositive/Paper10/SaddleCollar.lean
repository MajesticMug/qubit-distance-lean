import Copositive.Paper10.SaddleTransfer

/-!
# Uniform extension beyond the critical fraction

First exclude a whole neighborhood of zero angle by curvature on the
original compact family. Any remaining failure occurs in a compact set, so
the excess over the critical fraction has a positive minimum there.
-/

noncomputable section

namespace Copositive.Paper10.SaddleContour
open Filter Topology Real Set

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] {C : SaddleContour ι}
  {F dF ddF : ι → ℂ → ℂ} {x a u : ι → ℝ}

theorem Stationary.local_strict (h : C.Stationary F dF ddF x a) :
    ∃ r : ℝ, 0 < r ∧ ∀ i θ, θ ≠ 0 → |θ| < r → (C.phase F x i (C.step i θ)).re < 0 := by
  obtain ⟨l, _, hl, ha⟩ := SaddleFamily.positive_bounds h.curvature h.positive
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp (h.angular_expansion _ (half_pos hl))
  refine ⟨r, hr, ?_⟩
  intro i θ hθ hd
  have he := (Complex.re_le_norm _).trans (hnear (by simpa [Real.dist_eq] using hd : dist θ 0 < r) i)
  rw [Complex.sub_re, Complex.ofReal_re] at he
  have hlt := mul_lt_mul_of_pos_right ((half_lt_self hl).trans_le (ha i).1) (sq_pos_of_ne_zero hθ)
  linarith only [he, hlt]

/-- Compare the phase only for `x ≤ u`. Compactness and stationarity produce a common
positive collar, even if the angular gap shrinks as the angle goes to zero. -/
theorem Stationary.collar (h : C.Stationary F dF ddF x a) (hu : Continuous u)
    (hstrict : ∀ i, x i ≤ u i → ∀ θ, θ ≠ 0 → |θ| ≤ π → (C.phase F x i (C.step i θ)).re < 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ i, x i ≤ u i + ρ → ∀ θ, θ ≠ 0 → |θ| ≤ π →
      (C.phase F x i (C.step i θ)).re < 0 := by
  obtain ⟨r, hr, hnear⟩ := h.local_strict
  let bad : Set (ι × ℝ) := (univ ×ˢ Icc (-π) π) ∩
    {p | r ≤ |p.2| ∧ 0 ≤ (C.phase F x p.1 (C.step p.1 p.2)).re}
  have hbad : IsCompact bad := (isCompact_univ.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const continuous_snd.abs).inter
      (isClosed_le continuous_const (Complex.continuous_re.comp h.continuous_phase)))
  have hfail (i : ι) (θ : ℝ) (hne : θ ≠ 0) (hπ : |θ| ≤ π)
      (hf : 0 ≤ (C.phase F x i (C.step i θ)).re) : (i, θ) ∈ bad :=
    ⟨⟨mem_univ _, abs_le.mp hπ⟩, le_of_not_gt (fun hs => hf.not_gt (hnear i θ hne hs)), hf⟩
  by_cases hex : bad.Nonempty
  · obtain ⟨⟨j, y⟩, hy, hmin⟩ := hbad.exists_isMinOn hex
      (((h.weight.sub hu).comp continuous_fst).continuousOn)
    have hpos : 0 < x j - u j := sub_pos.mpr (lt_of_not_ge fun hle =>
      hy.2.2.not_gt (hstrict j hle y (abs_pos.mp (hr.trans_le hy.2.1)) (abs_le.mpr hy.1.2)))
    refine ⟨(x j - u j) / 2, half_pos hpos, ?_⟩
    intro i hi θ hne hπ
    apply lt_of_not_ge
    intro hf
    have hle : x j - u j ≤ x i - u i := hmin (hfail i θ hne hπ hf)
    linarith only [hpos, hi, hle]
  · exact ⟨1, one_pos, fun i _ θ hne hπ =>
      lt_of_not_ge fun hf => hex ⟨(i, θ), hfail i θ hne hπ hf⟩⟩

end Copositive.Paper10.SaddleContour
