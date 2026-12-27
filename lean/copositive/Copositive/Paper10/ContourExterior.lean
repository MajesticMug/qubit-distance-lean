import Copositive.Paper10.ContourBoundary
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Analytic and topological data for the maximum principle

The exterior is cut out by the two radial inequalities in the closed first
quadrant. In that quadrant τ is an involution with no pole, and reflects
the upper half-plane into the lower one.
-/

noncomputable section

namespace Copositive.Paper10.Contour

open Complex Filter Topology Bornology
open scoped ComplexConjugate

def exterior (q : ℝ → ℝ) : Set ℂ := {s | 0 ≤ s.re ∧ 0 ≤ s.im ∧
  radius q (angleW s) ≤ ‖s‖ ∧ radius q (angleW (tau s)) ≤ ‖tau s‖}

variable {q : ℝ → ℝ} {p : ℂ → ℂ} {s : ℂ}

theorem tau_cont (hs : 0 ≤ s.re) : ContinuousAt tau s := by
  unfold tau
  have := tau_den_ne hs
  fun_prop

theorem PolarBounds.radius_cont (h : PolarBounds q) (hc : Continuous q) (hs : s ≠ 0) :
    ContinuousAt (fun z => radius q (angleW z)) s := by
  have ha : ContinuousAt angleW s := by
    have := norm_ne_zero_iff.mpr hs
    unfold angleW
    fun_prop
  have hd : 3 - 3 * q (angleW s) ≠ 0 := by linarith [(h.q_bounds (angleW_mem s)).2]
  exact (hc.continuousAt.comp ha).div (continuousAt_const.sub
    (continuousAt_const.mul (hc.continuousAt.comp ha))) hd

private theorem PolarBounds.closed_radial {l : Filter ℂ} [l.NeBot] {f : ℂ → ℂ} {z : ℂ}
    (h : PolarBounds q) (hc : Continuous q) (hf : Tendsto f l (𝓝 z))
    (hle : ∀ᶠ x in l, radius q (angleW (f x)) ≤ ‖f x‖) : radius q (angleW z) ≤ ‖z‖ := by
  have hr : 14/100 ≤ ‖z‖ := ge_of_tendsto hf.norm
    (hle.mono (fun x hx => (h.range _ (angleW_mem _)).1.le.trans hx))
  have hz : z ≠ 0 := norm_pos_iff.mp (by linarith)
  exact le_of_tendsto_of_tendsto ((h.radius_cont hc hz).tendsto.comp hf) hf.norm hle

theorem PolarBounds.closed_exterior (h : PolarBounds q) (hc : Continuous q) :
    IsClosed (exterior q) := by
  apply isClosed_of_closure_subset
  intro z hz
  have := mem_closure_iff_nhdsWithin_neBot.mp hz
  have he : ∀ᶠ x in 𝓝[exterior q] z, x ∈ exterior q := self_mem_nhdsWithin
  have hid : Tendsto id (𝓝[exterior q] z) (𝓝 z) := nhdsWithin_le_nhds
  have hr := ge_of_tendsto (continuous_re.continuousAt.tendsto.comp hid)
    (he.mono (fun _ hx => hx.1))
  exact ⟨hr, ge_of_tendsto (continuous_im.continuousAt.tendsto.comp hid)
      (he.mono (fun _ hx => hx.2.1)),
    h.closed_radial hc hid (he.mono (fun _ hx => hx.2.2.1)),
    h.closed_radial hc ((tau_cont hr).tendsto.comp hid) (he.mono (fun _ hx => hx.2.2.2))⟩

theorem PolarBounds.avoid_poles (h : PolarBounds q) (hs : s ∈ exterior q) :
    s ^ 2 ≠ 0 ∧ s ^ 2 ≠ 1 := by
  have ha := (h.range _ (angleW_mem s)).1.trans_le hs.2.2.1
  have hb := (h.range _ (angleW_mem (tau s))).1.trans_le hs.2.2.2
  refine ⟨pow_ne_zero _ (norm_pos_iff.mp (by linarith)), sq_ne_one_iff.mpr ⟨?_, ?_⟩⟩
  · intro he
    norm_num [he, tau] at hb
  · intro he
    have := hs.1
    norm_num [he] at this

theorem X_differentiable (hp : Differentiable ℂ p) {t : ℂ} (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    DifferentiableAt ℂ (X p) t := by
  have h : 1 - t ≠ 0 := sub_ne_zero.mpr h₁.symm
  unfold X u residueV
  fun_prop (disch := simp [h, h₀])

theorem corrected_differentiable (hp : Differentiable ℂ p) {t : ℂ} (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    DifferentiableAt ℂ (corrected p) t :=
  (X_differentiable hp h₀ h₁).sub (differentiableAt_const _ |>.mul (differentiableAt_id.inv h₀))

theorem X_conj (hr : ∀ z, conj (p z) = p (conj z)) (z : ℂ) :
    conj (X p z) = X p (conj z) := by
  simp [X, u, residueV, hr, map_ofNat]

theorem corrected_real (hr : ∀ z, conj (p z) = p (conj z)) {t : ℂ} (ht : t.im = 0) :
    (corrected p t).im = 0 := by
  rw [← conj_eq_iff_im]
  simp [corrected, X_conj hr, conj_eq_iff_im.mpr ht]

/-- Both axes give zero. The two curved boundaries use the quantitative
estimates from the original and translated curves, respectively. -/
theorem AngularBounds.interior_of_pos (h : AngularBounds q p) (hc : Continuous q)
    (hr : ∀ z, conj (p z) = p (conj z)) (hs : s ∈ exterior q)
    (hp : 0 < (corrected p (s ^ 2)).im) : s ∈ interior (exterior q) := by
  have h₁ : 0 < s.re := hs.1.lt_of_ne fun he =>
    hp.ne' (corrected_real hr (by simp [pow_two, ← he]))
  have h₂ : 0 < s.im := hs.2.1.lt_of_ne fun he =>
    hp.ne' (corrected_real hr (by simp [pow_two, ← he]))
  have h₃ := hs.2.2.1.lt_of_ne fun he => hp.not_ge (h.original he.symm hs.1 hs.2.1)
  have h₄ := hs.2.2.2.lt_of_ne fun he => by
    have hi : 0 ≤ (tau (tau s)).im := by rw [tau_involutive (tau_den_ne hs.1)]; exact hs.2.1
    have hn := h.translated_boundary he.symm hi
    rw [tau_involutive (tau_den_ne hs.1)] at hn
    exact hp.not_ge hn
  have hs' : s ≠ 0 := by intro he; simp [he] at h₁
  have ht : tau s ≠ 0 := norm_pos_iff.mp (by linarith [(h.range _ (angleW_mem (tau s))).1])
  have hτ := tau_cont hs.1
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds h₁),
    continuous_im.continuousAt.eventually (lt_mem_nhds h₂),
    (h.radius_cont hc hs').eventually_lt continuous_norm.continuousAt h₃,
    ((h.radius_cont hc ht).comp hτ).eventually_lt hτ.norm h₄] with z hz₁ hz₂ hz₃ hz₄
  exact ⟨le_of_lt hz₁, le_of_lt hz₂, hz₃.le, hz₄.le⟩

end Copositive.Paper10.Contour
