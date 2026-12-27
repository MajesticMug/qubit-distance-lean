import Copositive.Paper10.SelectionCover
import Copositive.Paper10.MultiplierExterior
import Copositive.Paper10.Selection

/-!
# From one compact saddle family to the full set of polynomial profiles

For a given target density we use one entire factor and one normalization.
Each unshifted weight in the local interval has its own saddle, shared by
all the suffixes and monomials. Every exterior weight uses the same
critical contour. Both exponential rates are chosen before the density.
-/

noncomputable section

namespace Copositive.Paper10.Selection

open Filter Real Set Multiplier

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
  {C : SaddleContour ι} {F dF ddF E : ι → ℂ → ℂ} {x a r D : ι → ℝ} {b ρ K : ℝ}

theorem profiles_of_saddle (hs : C.LogSaddle F dF ddF x a) (hg : C.Generating F E)
    (hb : tailThreshold < b) (hbρ : b + ρ < 1/2) (hρ : 0 < ρ) (hK : 0 < K)
    (h : Cover C F E x r D b ρ K) : MonomialProfiles := by
  obtain ⟨σ, hσ, hex⟩ := h.exterior_rate hs hρ
  obtain ⟨c, B, hc, hB, hscale⟩ := Rate.uniform_scale hg hs.curvature hs.positive h.r_pos
    h.D_pos h.phase h.minimum hK h.close
  obtain ⟨l, _, hl, hroot⟩ := SaddleFamily.positive_bounds C.ht.sqrt (fun z => sqrt_pos.mpr (C.pos z))
  apply monomial_profiles hb hbρ hρ hσ hc
  intro u hu d _
  obtain ⟨p, hp, hu', hcov⟩ := h.cover u hu
  have htail := hex p hp
  rw [hu'] at htail
  let W := Rate.weight (r p) (D p)
  have hW : 0 < W := Rate.weight_pos (h.r_pos p) (h.D_pos p)
  let H (m : ℕ) := normalized (6*m) m (E p) (1/2) W

  have hidx (m i : ℕ) (hm : 0 < m) (ht : (i : ℝ) / ↑(6*m) ≤ u + ρ) :
      ∃ z, x z = i / (↑(6*m) : ℝ) ∧ (↑(6*m) : ℝ) * x z = i ∧
        E z = E p ∧ r z = r p ∧ D z = D p := by
    obtain ⟨z, hx, he⟩ := hcov _ ⟨by positivity, ht⟩
    exact ⟨z, hx, by rw [hx, mul_div_cancel₀ _ (by positivity)], he⟩
  have : Nonempty ι := ⟨p⟩
  choose! z hz using hidx
  let A (m i : ℕ) := C.scale F a m i (z m i) / W^m
  let s (m i : ℕ) := √(C.t (z m i))
  refine ⟨min l 1, lt_min hl one_pos, min_le_right _ _, H, A, s, ?_, ?_, ?_, ?_⟩
  · exact Eventually.of_forall fun m =>
      normalized_identity rfl (hg.entire p) (by norm_num) (by norm_num) W
  · refine ⟨B, hB, 2, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with m hm
    intro i hi t ht
    obtain ⟨hx, he, _, hr, hD⟩ := hz m i hm ht
    have scale := hscale B le_rfl (z m i) (6*m) m i rfl hm hi he
    dsimp only at scale
    have hsample := h.positive (z m i)
    have hreflected := h.negative (z m i)
    rw [hx, hr, hD, hu'] at scale
    rw [hx, hr, hu'] at hsample
    rw [hx] at hreflected
    have hle : s m i ≤ 1 := by simpa [s] using sqrt_le_sqrt (hg.lt_one (z m i)).le
    exact ⟨scale.1.le, (min_le_left l 1).trans (hroot _).1, hle, hsample, hreflected,
      scale.2.1, fun _ => scale.2.2⟩
  · intro j ε hε
    filter_upwards [hs.uniform_monomial hg j hε, eventually_gt_atTop 0] with m hmon hm
    intro i k _ hk ht v hv
    obtain ⟨hx, he, hE, _, _⟩ := hz m i hm ht
    have happrox := hmon (6*m) rfl (z m i) i k hk he v hv (1/2) (by norm_num) (by norm_num) W hW
    dsimp only at happrox
    rw [hx, hE] at happrox
    exact happrox
  · exact hg.exterior p (by norm_num) (by norm_num) hW htail

end Copositive.Paper10.Selection
