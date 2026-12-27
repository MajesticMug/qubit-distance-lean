import Copositive.Paper10.SaddlePhase

/-!
# Stationary phase in the logarithmic coordinate

The two mean value estimates below work on a shrinking complex disk.
Only joint continuity of the second derivative at the axis is needed.
-/

noncomputable section

namespace Copositive.Paper10.SaddleFamily
open Filter Topology Real Set

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]

theorem uniform_at_axis {E : Type*} [TopologicalSpace E] [Zero E] {P : ι → E → Prop}
    (h : ∀ i, ∀ᶠ p : ι × E in 𝓝 (i, 0), P p.1 p.2) :
    ∀ᶠ z : E in 𝓝 0, ∀ i, P i z := by
  let s : Set (ι × E) := {p | P p.1 p.2}
  have hin : (univ : Set ι) ×ˢ ({0} : Set E) ⊆ interior s := by
    rintro ⟨i, z⟩ ⟨_, hz⟩
    obtain rfl : z = 0 := hz
    exact mem_interior_iff_mem_nhds.mpr (h i)
  obtain ⟨_, v, _, hv, hu, hzero, hsub⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton isOpen_interior hin
  filter_upwards [hv.mem_nhds (hzero (mem_singleton _))] with z hz i
  exact (show (i, z) ∈ s from interior_subset (hsub ⟨hu (mem_univ _), hz⟩))

theorem uniform_close_at_axis {E : Type*} [TopologicalSpace E] [Zero E] {f : ι → E → ℂ}
    (hf : ∀ i, ContinuousAt (fun p : ι × E => f p.1 p.2) (i, 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : E in 𝓝 0, ∀ i, ‖f i z - f i 0‖ ≤ ε := by
  apply uniform_at_axis
  intro i
  have hz : ContinuousAt (fun p : ι × E => f p.1 0) (i, 0) :=
    (hf i).comp (x := (i, 0)) (f := fun p : ι × E => (p.1, (0 : E)))
      (continuousAt_fst.prodMk continuousAt_const)
  exact ((hf i).sub hz).norm.eventually (ge_mem_nhds (by simpa using hε))

theorem positive_bounds {a : ι → ℝ} (ha : Continuous a) (hp : ∀ i, 0 < a i) :
    ∃ l u : ℝ, 0 < l ∧ ∀ i, l ≤ a i ∧ a i ≤ u := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨1, 1, one_pos, fun i => isEmptyElim i⟩
  | inr _ =>
    obtain ⟨i, _, hi⟩ := isCompact_univ.exists_isMinOn univ_nonempty ha.continuousOn
    obtain ⟨j, _, hj⟩ := isCompact_univ.exists_isMaxOn univ_nonempty ha.continuousOn
    exact ⟨a i, a j, hp i, fun k => ⟨hi (mem_univ k), hj (mem_univ k)⟩⟩

/-- Uniform Taylor estimate at stationary points of a smooth family of complex functions. -/
theorem stationary_taylor {f df ddf : ι → ℂ → ℂ} {a : ι → ℝ}
    (hzero : ∀ i, f i 0 = 0) (hstat : ∀ i, df i 0 = 0)
    (hcurv : ∀ i, ddf i 0 = (a i : ℂ) * 2)
    (hd : ∀ᶠ z : ℂ in 𝓝 0, ∀ i, HasDerivAt (f i) (df i z) z ∧ HasDerivAt (df i) (ddf i z) z)
    (hc : ∀ i, ContinuousAt (fun p : ι × ℂ => ddf p.1 p.2) (i, 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℂ in 𝓝 0, ∀ i, ‖f i w - a i * w ^ 2‖ ≤ ε * ‖w‖ ^ 2 := by
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp
    (hd.and (uniform_close_at_axis (f := ddf) hc hε))
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with w hw i
  let s := Metric.closedBall (0 : ℂ) ‖w‖
  have h0 : (0 : ℂ) ∈ s := Metric.mem_closedBall_self (norm_nonneg _)
  have hw' : w ∈ s := by simp [s]
  have hsub : ∀ z ∈ s, dist z 0 < r := fun z hz =>
    (Metric.mem_closedBall.mp hz).trans_lt (by simpa using hw)
  let g := fun z : ℂ => f i z - a i * z ^ 2
  let dg := fun z : ℂ => df i z - (a i : ℂ) * 2 * z
  have hdg : ∀ z ∈ s, HasDerivWithinAt g (dg z) s z := by
    intro z hz
    have hpow : HasDerivAt (fun z : ℂ => (a i : ℂ) * z ^ 2) ((a i : ℂ) * 2 * z) z := by
      simpa [mul_assoc] using (hasDerivAt_pow 2 z).const_mul (a i : ℂ)
    exact (((hnear (hsub z hz)).1 i).1.sub hpow).hasDerivWithinAt
  have hddg : ∀ z ∈ s, HasDerivWithinAt dg (ddf i z - ddf i 0) s z := by
    intro z hz
    have hlin : HasDerivAt (fun z : ℂ => (a i : ℂ) * 2 * z) (ddf i 0) z := by
      simpa [hcurv] using (hasDerivAt_id' z).const_mul ((a i : ℂ) * 2)
    exact (((hnear (hsub z hz)).1 i).2.sub hlin).hasDerivWithinAt
  have hbound : ∀ z ∈ s, ‖dg z‖ ≤ ε * ‖w‖ := by
    intro z hz
    have he := (convex_closedBall _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun z => ddf i z - ddf i 0) hddg (fun y hy => (hnear (hsub y hy)).2 i) h0 hz
    have hd0 : dg 0 = 0 := by simp [dg, hstat]
    rw [hd0, sub_zero, sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_left (by simpa [s] using hz) hε.le)
  have he := (convex_closedBall _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hdg hbound h0 hw'
  simpa [g, hzero, pow_two, mul_assoc] using he

/-- Compactness turns strict off-axis inequalities for the real part into a common gap. -/
theorem exterior_gap {f : ι → ℝ → ℂ}
    (hc : ContinuousOn (fun p : ι × ℝ => f p.1 p.2) (univ ×ˢ Icc (-π) π))
    (hg : ∀ i θ, θ ≠ 0 → |θ| ≤ π → (f i θ).re < 0) (r : ℝ) (hr : 0 < r) :
    ∃ η : ℝ, 0 < η ∧ ∀ i θ, r ≤ |θ| → |θ| ≤ π → ‖Complex.exp (f i θ)‖ ≤ exp (-η) := by
  let s : Set (ι × ℝ) := (univ ×ˢ Icc (-π) π) ∩ {p | r ≤ |p.2|}
  have hs : IsCompact s := (isCompact_univ.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const continuous_snd.abs)
  have hmem : ∀ i θ, r ≤ |θ| → |θ| ≤ π → (i, θ) ∈ s :=
    fun i _ h₁ h₂ => ⟨⟨mem_univ i, abs_le.mp h₂⟩, h₁⟩
  by_cases hne : s.Nonempty
  · obtain ⟨⟨i, θ⟩, hθ, hmax⟩ := hs.exists_isMaxOn hne
      (Complex.continuous_re.comp_continuousOn (hc.mono inter_subset_left))
    have hlt := hg i θ (abs_pos.mp (hr.trans_le hθ.2)) (abs_le.mpr hθ.1.2)
    refine ⟨-(f i θ).re, neg_pos.mpr hlt, ?_⟩
    intro j y hlo hhi
    rw [Complex.norm_exp, neg_neg, Real.exp_le_exp]
    exact hmax (hmem j y hlo hhi)
  · exact ⟨1, one_pos, fun i θ hlo hhi => (hne ⟨(i, θ), hmem i θ hlo hhi⟩).elim⟩

end Copositive.Paper10.SaddleFamily
