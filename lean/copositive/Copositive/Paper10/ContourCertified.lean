import Copositive.Paper10.Certificate
import Copositive.Paper10.ContourFamilyBounds

/-!
# Contour estimates for the explicit qubit deformation

These statements use the checked integer lists, including the rational
normalization of the derivative. No numerical sign premise remains.
The derivative is with respect to the original positive real variable t.
-/

namespace Copositive.Paper10.Contour
open Set

theorem certified_upper_endpoint : realX certifiedP (kappa ^ 2) = 0 := by
  have hl : 0 < ell := by linarith [ell_bounds.1]
  have hu : ell < 1 := by linarith [ell_bounds.2]
  exact real_transformed_zero certifiedP hl hu (certifiedData.endpoint.trans fraction_ell.symm)

theorem certified_angular_bound (s : ℂ) (hs : s ∈ exterior certifiedQ) :
    (X certifiedP (s ^ 2)).im ≤ -((1/10^31) * (s ^ 2).im / ‖s ^ 2‖ ^ 2) :=
  certifiedAngular.angular certifiedData.curve certifiedData.entire certifiedData.real hs

theorem certified_real_deriv :
    ∀ t ∈ Icc (ell^2) (kappa^2),
      deriv (realX certifiedP) t ≤ -((1/10^31) / t^2) ∧ deriv (realX certifiedP) t < 0 :=
  fun _ ht => certifiedAngular.real_deriv certifiedData.curve certifiedData.entire certifiedData.real ht

theorem certified_weight_zero (θ : ℝ) (hb : saddleRoot ^ 2 ≤ radius certifiedQ (polarW θ) ^ 2) :
    logW certifiedPrimitive 0 (ray (radius certifiedQ (polarW θ) ^ 2) θ) <
      logW certifiedPrimitive 0 ((saddleRoot : ℂ) ^ 2) :=
  certifiedPolar.weight_zero_strict certifiedPrimitive hb

theorem certified_weight_one : ∀ θ : ℝ, θ ≠ 0 → |θ| ≤ Real.pi →
    logW certifiedPrimitive 1 (ray (radius certifiedQ (polarW θ) ^ 2) θ) <
    logW certifiedPrimitive 1 ((ell : ℂ)^2) :=
  fun _ hn hb => certifiedPolar.weight_strict certifiedData.slope certifiedPrimitive_deriv
    certifiedData.symmetry certifiedNegativeG hn hb

theorem certified_potential_strict : ∀ l ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ, θ ≠ 0 → |θ| ≤ Real.pi →
    ∀ t ∈ Icc (radius certifiedQ (polarW θ) ^ 2) (kappa ^ 2),
      (potential certifiedPrimitive l (ray t θ)).re < (potential certifiedPrimitive l t).re :=
  fun _ hl _ hn hh _ ht => certifiedAngular.potential_strict certifiedData.curve
    certifiedData.slope certifiedData.entire certifiedData.real certifiedData.primitive
    certifiedData.symmetry hl hn hh ht.1 ht.2

theorem certified_family {ι : Type*} [TopologicalSpace ι] {t : ι → ℝ}
    (ht : Continuous t) (hp : ∀ i, 0 < t i) :
    ∃ C : SaddleContour ι, C.t = t ∧ C.b = (fun θ => radius certifiedQ (polarW θ) ^ 2) ∧
      ∀ i θ, |C.radius i θ - t i| ≤ θ ^ 2 / 4 ∧ |C.radialVelocity i θ| ≤ |θ| :=
  ⟨certifiedPolar.family certifiedData.curve certifiedData.smooth certifiedData.slope ht hp,
    rfl, rfl, fun i θ =>
    ⟨certifiedPolar.family_displacement certifiedData.curve certifiedData.smooth certifiedData.slope ht hp i θ,
      certifiedPolar.family_velocity certifiedData.curve certifiedData.smooth certifiedData.slope ht hp
        (fun w hw => (certified_slope w hw).2) i θ⟩⟩

end Copositive.Paper10.Contour
