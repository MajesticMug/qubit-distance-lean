import Copositive.Paper10.ContourExterior

/-!
# Propagation of the quantitative angular estimate

Any positive value would lie in a bounded positive superlevel set. Its
frontier is controlled by continuity and the sign estimates. Applying the
maximum modulus principle to exp(-i f) on this set needs neither smooth
boundary nor connectedness of the exterior.
-/

noncomputable section

namespace Copositive.Paper10.Contour

open Complex Filter Topology Bornology
open scoped ComplexConjugate

variable {q : ℝ → ℝ} {p : ℂ → ℂ} {s : ℂ}

/-- The reciprocal coordinate at infinity removes all singularities there. -/
private def reciprocal (p : ℂ → ℂ) (z : ℂ) : ℂ :=
  (z - 3) / (3 * (z - 1)) +
    z * (z - 9) * (z + 3) ^ 2 / (114 * (z - 1) ^ 3) *
      p ((((z + 3) ^ 3 / (z - 1) ^ 2) - 223/10) / 38) - (margin : ℂ) * z

private theorem corrected_eq (p : ℂ → ℂ) {t : ℂ} (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    corrected p t = reciprocal p t⁻¹ := by
  have h : 1 - t ≠ 0 := sub_ne_zero.mpr h₁.symm
  have h₁' : t⁻¹ - 1 = (1 - t) / t := by field_simp
  have h₃ : t⁻¹ + 3 = (1 + 3*t) / t := by field_simp
  have he : (t⁻¹ + 3) ^ 3 / (t⁻¹ - 1) ^ 2 = residueV t := by
    rw [h₃, h₁', residueV]
    field_simp
  unfold reciprocal corrected X u
  rw [he, h₃, h₁']
  field_simp

theorem corrected_limit (hp : Differentiable ℂ p) :
    Tendsto (fun s : ℂ => corrected p (s ^ 2)) (cobounded ℂ) (𝓝 1) := by
  have hc : ContinuousAt (reciprocal p) 0 := by
    have := hp.continuous
    unfold reciprocal
    fun_prop (disch := norm_num)
  have hz : reciprocal p 0 = 1 := by norm_num [reciprocal]
  have ht : Tendsto (fun s : ℂ => (s ^ 2)⁻¹) (cobounded ℂ) (𝓝 0) := by
    simpa [inv_pow] using (tendsto_inv₀_cobounded (α := ℂ)).pow 2
  rw [← hz]
  apply (hc.tendsto.comp ht).congr'
  filter_upwards [eventually_ne_cobounded (0 : ℂ), eventually_ne_cobounded (1 : ℂ),
    eventually_ne_cobounded (-1 : ℂ)] with z h₀ h₁ h₂
  exact (corrected_eq p (pow_ne_zero _ h₀) (sq_ne_one_iff.mpr ⟨h₁, h₂⟩)).symm

private theorem im_nonpos {E : Set ℂ} {f : ℂ → ℂ} (hE : IsClosed E)
    (hd : ∀ z ∈ E, DifferentiableAt ℂ f z) (hl : Tendsto f (cobounded ℂ) (𝓝 1))
    (hb : ∀ z ∈ E, 0 < (f z).im → z ∈ interior E) (hs : s ∈ E) : (f s).im ≤ 0 := by
  by_contra! hpos
  obtain ⟨c, hc, hs'⟩ := exists_between hpos
  let U := {z ∈ E | c < (f z).im}
  let g := fun z => exp (-I * f z)
  have hg (z : ℂ) : ‖g z‖ = Real.exp (f z).im := by simp [g, norm_exp]
  have hu : IsBounded U := by
    rw [isBounded_def]
    have ht : Tendsto (fun z => (f z).im) (cobounded ℂ) (𝓝 0) :=
      continuous_im.continuousAt.tendsto.comp hl
    filter_upwards [ht.eventually (gt_mem_nhds hc)] with z hz
    exact fun h => hz.not_ge h.2.le
  have hsub : closure U ⊆ E := hE.closure_subset_iff.mpr (fun _ hz => hz.1)
  have hd' : ∀ z ∈ E, DifferentiableAt ℂ g z :=
    fun z hz => ((hd z hz).const_mul (-I)).cexp
  have hu' : DiffContOnCl ℂ g U :=
    ⟨fun z hz => (hd' z hz.1).differentiableWithinAt,
      fun z hz => (hd' z (hsub hz)).continuousAt.continuousWithinAt⟩
  have hf : ∀ z ∈ frontier U, ‖g z‖ ≤ Real.exp c := by
    intro z hz
    rw [hg, Real.exp_le_exp]
    by_contra! hgt
    have he := hsub hz.1
    have hi := hb z he (hc.trans hgt)
    have ht := continuous_im.continuousAt.comp (hd z he).continuousAt
    apply hz.2
    rw [mem_interior_iff_mem_nhds] at hi ⊢
    exact inter_mem hi (ht.eventually (lt_mem_nhds hgt))
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le hu hu' hf
    (subset_closure (show s ∈ U from ⟨hs, hs'⟩))
  rw [hg, Real.exp_le_exp] at h
  exact hs'.not_ge h

/-- The same constant works throughout the first-quadrant exterior. -/
theorem AngularBounds.angular (h : AngularBounds q p) (hc : Continuous q)
    (hd : Differentiable ℂ p) (hr : ∀ z, conj (p z) = p (conj z)) (hs : s ∈ exterior q) :
    (X p (s ^ 2)).im ≤ -(margin * (s ^ 2).im / ‖s ^ 2‖ ^ 2) := by
  have hf : ∀ z ∈ exterior q, DifferentiableAt ℂ (fun z => corrected p (z ^ 2)) z := by
    intro z hz
    obtain ⟨h₀, h₁⟩ := h.avoid_poles hz
    exact (corrected_differentiable hd h₀ h₁).comp z (f := fun w : ℂ => w ^ 2) (by fun_prop)
  have he := im_nonpos (h.closed_exterior hc) hf (corrected_limit hd)
    (fun _ hz => h.interior_of_pos hc hr hz) hs
  rw [corrected_im] at he
  linarith

end Copositive.Paper10.Contour
