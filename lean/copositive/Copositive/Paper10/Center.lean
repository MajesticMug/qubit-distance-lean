import Copositive.Paper10.Critical
import Copositive.Paper10.ContourComparison
import Copositive.Paper10.Inverse

/-!
# Critical radii and choice of the deformation

It suffices to use the closed graph of the critical radii. For a radius
between the two endpoints we solve the affine equation for the deformation.
No derivative of the inverse with respect to the parameter is required.
-/

noncomputable section

namespace Copositive.Paper10.Contour

open Set
open scoped ComplexConjugate Real

/-- The finite sign problem together with the differentiable functions it describes. -/
structure Data (q : ℝ → ℝ) (P p : ℂ → ℂ) : Prop where
  angular : AngularBounds q p
  negative : NegativeG q p
  curve : Continuous q
  smooth : Continuous (deriv q)
  slope : ∀ w ∈ Icc (0 : ℝ) 1, 0 < deriv q w
  entire : Differentiable ℂ p
  real : ∀ z, conj (p z) = p (conj z)
  primitive : ∀ z, HasDerivAt P (p z) z
  symmetry : ∀ z, conj (P z) = P (conj z)
  endpoint : realX p (ell^2) = delta

variable {P p : ℂ → ℂ} {q : ℝ → ℝ} {s l r : ℝ}

def fraction (s : ℝ) : ℝ := 3*s/(1+3*s)

theorem fraction_sq (hs : 0 ≤ s) : Rate.density (s^2) = fraction s := by
  simp [Rate.density, fraction, Real.sqrt_sq hs]

theorem fraction_mono (hs : 0 ≤ s) (hsr : s ≤ r) : fraction s ≤ fraction r := by
  have hr := hs.trans hsr
  rw [fraction, fraction, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem fraction_ell : fraction ell = delta := by norm_num [fraction, ell, delta]

theorem fraction_top : tailThreshold < fraction saddleRoot := by
  have hs : 1546/10000 < saddleRoot := by
    unfold saddleRoot
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg (3 : ℝ)]
  exact lt_of_lt_of_le (by norm_num [fraction, tailThreshold]) (fraction_mono (by norm_num) hs.le)

theorem root_interval : ell < saddleRoot ∧ saddleRoot < kappa := by
  constructor <;> linarith [ell_bounds.2, kappa_bounds.1, saddleRoot_bounds.1, saddleRoot_bounds.2]

theorem root_mem (hs : s ∈ Icc ell saddleRoot) : s^2 ∈ Icc (ell^2) (kappa^2) := by
  constructor <;> nlinarith [hs.1, hs.2, ell_bounds.1, root_interval.2]

theorem realX_base_ge (hs : s ∈ Icc ell saddleRoot) :
    fraction s ≤ realX (fun _ => 0) (s^2) := by
  have h₀ : 0 < s := by linarith [ell_bounds.1, hs.1]
  have h₁ : s^2 < 1 := (root_mem hs).2.trans_lt radius_range.2.2
  rw [realX_base, fraction, div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith [hs.2, saddleRoot_eq]

theorem realX_base_root (p : ℂ → ℂ) :
    realX (scaled p 0) (saddleRoot^2) = fraction saddleRoot := by
  have h₀ : 0 < saddleRoot := by linarith [saddleRoot_bounds.1]
  have h₁ : saddleRoot^2 < 1 := by nlinarith [saddleRoot_bounds.2]
  rw [realX_affine, zero_mul, sub_zero, one_mul, add_zero, realX_base, fraction]
  rw [div_eq_div_iff (by linarith) (by positivity)]
  nlinarith [saddleRoot_eq]

theorem Data.choose_center (h : Data q P p) (hs : s ∈ Icc ell saddleRoot) :
    ∃ l ∈ Icc (0 : ℝ) 1, realX (scaled p l) (s^2) = fraction s := by
  have hanti : StrictAntiOn (realX p) (Icc (ell^2) (kappa^2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro t ht
      exact (realX_differentiable h.entire (Icc_subset_Ioo radius_range.1 radius_range.2.2 ht)).continuousAt.continuousWithinAt
    exact fun t ht => (h.angular.real_deriv h.curve h.entire h.real (interior_subset ht)).2
  have H := hanti.antitoneOn (left_mem_Icc.mpr radius_range.2.1.le) (root_mem hs) (root_mem hs).1
  rw [h.endpoint, ← fraction_ell] at H
  have hc : Continuous (fun l => realX (scaled p l) (s^2)) := by
    simp_rw [realX_affine]
    fun_prop
  apply intermediate_value_Icc' zero_le_one hc.continuousOn
  simp only [realX_affine, sub_self, zero_mul, zero_add, one_mul, sub_zero, add_zero]
  exact ⟨H.trans (fraction_mono (by linarith [ell_bounds.1]) hs.1), realX_base_ge hs⟩

theorem fraction_covers {u : ℝ} (hu : u ∈ Icc delta (fraction saddleRoot)) :
    ∃ s ∈ Icc ell saddleRoot, fraction s = u := by
  have hc : ContinuousOn fraction (Icc ell saddleRoot) := by
    intro s hs
    have : 0 < s := by linarith [ell_bounds.1, hs.1]
    apply ContinuousAt.continuousWithinAt
    unfold fraction
    fun_prop (disch := positivity)
  rw [← fraction_ell] at hu
  exact intermediate_value_Icc root_interval.1.le hc hu

end Copositive.Paper10.Contour
