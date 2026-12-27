import Copositive.Paper10.ContourAngular
import Copositive.Paper10.ContourCurve

/-!
# Endpoint and circular comparisons in the common logarithmic weight
-/

noncomputable section

namespace Copositive.Paper10.Contour

open Complex Set
open scoped Real ComplexConjugate

variable {q : ℝ → ℝ} {P p : ℂ → ℂ} {r θ l : ℝ}

private theorem dist_pos {s : ℂ} (hu : ‖s‖ < 1) : 0 < ‖1 - s ^ 2‖ := by
  rw [norm_pos_iff, sub_ne_zero]
  intro he
  have hn := congrArg norm he
  rw [norm_one, norm_pow] at hn
  nlinarith [norm_nonneg s]

theorem logW_zero (P : ℂ → ℂ) {s : ℂ} (hl : 0 < ‖s‖) (hu : ‖s‖ < 1) :
    logW P 0 (s ^ 2) = Real.log (zeroWeight s) := by
  have hd := dist_pos hu
  rw [zeroWeight, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  rw [logW, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  simp only [potential, ofReal_zero, zero_mul, zero_sub, neg_re, two_mul, add_re,
    log_re, Real.log_pow]
  norm_num
  ring

theorem PolarBounds.weight_zero_strict (h : PolarBounds q) (P : ℂ → ℂ)
    (hb : saddleRoot ^ 2 ≤ radius q (polarW θ) ^ 2) :
    logW P 0 (ray (radius q (polarW θ) ^ 2) θ) < logW P 0 ((saddleRoot : ℂ) ^ 2) := by
  let s := ray (radius q (polarW θ)) (θ/2)
  have hr := (h.polar_range θ).1
  have he : ‖s‖ = radius q (polarW θ) := ray_norm hr.le _
  have hl : 0 < ‖s‖ := by rwa [he]
  have hu : ‖s‖ < 1 := by rw [he]; linarith [(h.range _ (polarW_mem θ)).2]
  have h₀ : 0 < ‖(saddleRoot : ℂ)‖ ∧ ‖(saddleRoot : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_of_nonneg (by linarith [saddleRoot_bounds.1])]
    constructor <;> linarith [saddleRoot_bounds.1, saddleRoot_bounds.2]
  have hc : ‖s‖ = radius q (angleW s) := by unfold s; rw [angleW_ray hr, ray_norm hr.le]
  have hs : saddleRoot ≤ ‖s‖ := by nlinarith
  have hp : 0 < zeroWeight s := by
    have hd := dist_pos hu
    unfold zeroWeight
    positivity
  rw [← ray_square, logW_zero P hl hu, logW_zero P h₀.1 h₀.2]
  exact Real.log_lt_log hp (h.zeroWeight_lt hc hs)

theorem AngularBounds.weight_ray_strict (h : AngularBounds q p) (hc : Continuous q)
    (hq : ∀ w ∈ Icc (0 : ℝ) 1, 0 < deriv q w)
    (hd : Differentiable ℂ p) (hr : ∀ z, conj (p z) = p (conj z))
    (hP : ∀ z, HasDerivAt P (p z) z) (hPr : ∀ z, conj (P z) = P (conj z))
    (hl : l ∈ Icc (0 : ℝ) 1) (hn : θ ≠ 0) (hθ : |θ| ≤ π)
    (hb : radius q (polarW θ) ^ 2 ≤ r) (hu : r ≤ kappa^2) :
    logW P l (ray r θ) < logW P l r := by
  have ht : 0 ≤ r := (sq_nonneg _).trans hb
  rw [logW, logW, ray_norm ht, norm_real, Real.norm_of_nonneg ht]
  linarith only [h.potential_strict hc hq hd hr hP hPr hl hn hθ hb hu]

end Copositive.Paper10.Contour
