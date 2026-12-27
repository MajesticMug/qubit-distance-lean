import Copositive.Paper10.CertificateChecks
import Copositive.Paper10.CertificateMeaning
import Copositive.Paper10.ContourCircle
import Copositive.Paper10.ContourCurve

/-! The checked arithmetic applied to the actual saddle function. -/

noncomputable section

namespace Copositive.Paper10.Contour

open Complex ComplexConjugate Fourier

/-- The derivative of the deformation polynomial. -/
def certifiedP (t : ℂ) := (multiplier.val 0 : ℂ) * horner t derivative

theorem certifiedP_differentiable : Differentiable ℂ certifiedP :=
  (differentiable_const _).mul (horner_differentiable derivative)

theorem certifiedP_conj (t : ℂ) : conj (certifiedP t) = certifiedP (conj t) := by
  rw [certifiedP, map_mul, conj_ofReal, certifiedP, horner_conj]

theorem normalization_ne : normalizer ≠ 0 := by
  have h := normalization.range (z := 1) norm_one normalized_check
  have hp : 0 < normalization.val (1 : ℂ).re := by simpa using h.1
  have hn := ofReal_ne_zero.mpr hp.ne'
  rw [normalization_val, neg_ne_zero] at hn
  exact hn

theorem certified_endpoint : X certifiedP ((ell : ℂ)^2) = delta := by
  change realBase rayPoint + Pair.factorAt rayPoint * certifiedP (u rayPoint) = delta
  rw [certifiedP, multiplier_val, mul_left_comm, ← normalizer, div_mul_cancel₀ _ normalization_ne]
  ring

theorem certificate_radius (z : ℂ) :
    Fourier.radius.val z.re = radius certifiedQ ((1 - z.re) / 2) := by
  have h := radius_val ((1 - z.re) / 2)
  rwa [show 1 - 2 * ((1 - z.re) / 2) = z.re by ring] at h

theorem certificate_point (z : ℂ) :
    Pair.point.val z = z * (radius certifiedQ ((1 - z.re) / 2) : ℂ)^2 := by
  rw [← certificate_radius]
  simp only [Pair.point, Pair.val, Expr.mul_val, Expr.cosine_val, ofReal_mul]
  calc
    _ = ((z.re : ℂ) + z.im * I) * (Fourier.radius.val z.re : ℂ)^2 := by ring
    _ = _ := by rw [re_add_im]

theorem certificate_pair (z : ℂ) (hz : ‖z‖ = 1) :
    X certifiedP (z * (radius certifiedQ ((1 - z.re) / 2) : ℂ)^2) = Pair.saddle.val z := by
  have hlen : derivative.length = 2^7 := by decide +kernel
  rw [← certificate_point, Pair.saddle, Pair.add_val, Pair.base_val _ hz,
    Pair.mul_val _ _ hz, Pair.factor_val _ hz, Pair.mul_val _ _ hz, Pair.scalar_val,
    Pair.balanced_val _ _ _ hlen hz, Pair.coord_val _ hz, multiplier_val, X, certifiedP, multiplier_val]
  rfl

theorem certifiedX (z : ℂ) (hz : ‖z‖ = 1) :
    let w := (1 - z.re) / 2
    ∃ x y : ℝ, X certifiedP (z * (radius certifiedQ w : ℂ)^2) = (x : ℂ) + I * z.im * y ∧
      29/100 < x ∧ x < 41/100 ∧ -(1/1000) < y ∧ y < -(1/10^26) ∧
      -(1/1000) < 2 * ((certifiedQ w - x) * deriv certifiedQ w / (certifiedQ w * (1 - certifiedQ w)) + y) ∧
      2 * ((certifiedQ w - x) * deriv certifiedQ w / (certifiedQ w * (1 - certifiedQ w)) + y) < -(1/10^26) := by
  let w := (1 - z.re) / 2
  have hx := Pair.saddle.re.range hz real_check
  have hy := Pair.saddle.im.range hz imaginary_check
  have hg := Pair.angular.range hz angular_check
  have hq : certifiedQ w = q.val z.re := by
    rw [certifiedQ, show 1 - 2*w = z.re by unfold w; ring]
  have hd : deriv certifiedQ w = contour.slope.val z.re := by
    rw [(certified_deriv w).deriv, show 1 - 2*w = z.re by unfold w; ring]
  refine ⟨Pair.saddle.re.val z.re, Pair.saddle.im.val z.re, certificate_pair z hz, ?_⟩
  rw [hq, hd]
  simp only [Pair.angular, Expr.two_val, Expr.add_val, Expr.div_val, Expr.mul_val, Expr.sub_val,
    Expr.one_val] at hg
  norm_num at hx hy hg ⊢
  exact ⟨hx.1, hx.2, hy.1, hy.2, hg⟩

theorem certifiedAngular : AngularBounds certifiedQ certifiedP := by
  apply AngularBounds.of_circle certifiedPolar
  intro z hz
  obtain ⟨x, y, h, hx, -, hy, hy', -⟩ := certifiedX z hz
  exact ⟨x, y, h, hx, hy, hy'⟩

theorem certifiedNegativeG : NegativeG certifiedQ certifiedP := by
  intro z hz
  obtain ⟨x, y, h, -, -, -, -, -, hg⟩ := certifiedX z hz
  exact ⟨x, y, h, hg.trans (by norm_num)⟩

end Copositive.Paper10.Contour
