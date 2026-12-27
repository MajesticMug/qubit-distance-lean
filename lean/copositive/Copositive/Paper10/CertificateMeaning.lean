import Copositive.Paper10.CertificateDeformation
import Copositive.Paper10.CertificatePolar

/-! Balanced evaluation agrees with the ordinary polynomial, and the normalization
at R is independent of the point of the circle used by the model. -/

noncomputable section

namespace Copositive.Paper10.Fourier

open Complex ComplexConjugate

def horner (t : ℂ) : List ℤ → ℂ
  | [] => 0
  | a :: cs => a / (10 ^ 36 : ℂ) + t * horner t cs

theorem horner_append (t : ℂ) (as bs : List ℤ) :
    horner t (as ++ bs) = horner t as + t ^ as.length * horner t bs := by
  induction as with
  | nil => simp [horner]
  | cons a as ih =>
    simp only [List.cons_append, List.length_cons, horner, ih, pow_succ]
    ring

theorem horner_conj (t : ℂ) (cs : List ℤ) :
    horner (conj t) cs = conj (horner t cs) := by
  induction cs with
  | nil => simp [horner]
  | cons a cs ih => simp [horner, ih, map_ofNat]

theorem horner_differentiable (cs : List ℤ) :
    Differentiable ℂ (fun t => horner t cs) := by
  induction cs with
  | nil => exact differentiable_const _
  | cons a cs ih => exact (differentiable_const _).add (differentiable_id.mul ih)

theorem realHorner_val (t : Expr) (c : ℝ) (cs : List ℤ) :
    ((realHorner t cs).val c : ℂ) = horner (t.val c) cs := by
  induction cs with
  | nil => simp [horner, realHorner]
  | cons a cs ih =>
    simp only [realHorner, Expr.add_val, Expr.mul_val, ofReal_add, ofReal_mul, ih, horner]
    norm_num [scaleCoeff]

namespace Pair

variable (t : Pair) {z : ℂ}

theorem squareIter_val (n : ℕ) (hz : ‖z‖ = 1) : (squareIter t n).val z = t.val z ^ (2^n) := by
  induction n with
  | zero => simp [squareIter]
  | succ n ih =>
    rw [squareIter, mul_val _ _ hz, ih, pow_succ, pow_mul, pow_two]

theorem balanced_val (n : ℕ) (cs : List ℤ) (hn : cs.length = 2^n) (hz : ‖z‖ = 1) :
    (balanced t n cs).val z = horner (t.val z) cs := by
  induction n generalizing cs with
  | zero =>
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hn)
    norm_num [balanced, horner, scaleCoeff]
  | succ n ih =>
    rw [pow_succ] at hn
    have hl : (cs.take (2^n)).length = 2^n := by rw [List.length_take]; omega
    have hr : (cs.drop (2^n)).length = 2^n := by rw [List.length_drop]; omega
    rw [balanced, add_val, mul_val _ _ hz, squareIter_val _ _ hz, ih _ hl, ih _ hr]
    have h := horner_append (t.val z) (cs.take (2^n)) (cs.drop (2^n))
    rw [List.take_append_drop, hl] at h
    exact h.symm

theorem coord_val (hz : ‖z‖ = 1) : (coord t).val z = Contour.u (t.val z) := by
  simp only [coord, mul_val _ _ hz, div_val _ _ hz, sub_val, add_val, scalar_val, one_val,
    three_val, Expr.number_val, Contour.u, residueV]
  push_cast
  rw [show ∀ x y : ℂ, x * y * y = x * y^2 by intros; ring]
  ring

theorem base_val (hz : ‖z‖ = 1) : (base t).val z = (1 - 3*t.val z) / (3 * (1 - t.val z)) := by
  simp only [base, mul_val _ _ hz, div_val _ _ hz, sub_val, scalar_val, one_val,
    three_val, Expr.number_val]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

def factorAt (x : ℂ) := (1 - 9*x) * (1 + 3*x)^2 / (114 * x * (1-x)^3)

theorem factor_val (hz : ‖z‖ = 1) : (factor t).val z = factorAt (t.val z) := by
  simp only [factor, mul_val _ _ hz, div_val _ _ hz, sub_val, add_val, scalar_val, one_val,
    three_val, nine_val, Expr.number_val, factorAt]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  ring

end Pair

def rayPoint := (Contour.ell : ℂ)^2
def realBase (t : ℂ) := (1 - 3*t) / (3*(1-t))

theorem endpoint_val (c : ℝ) : ((endpoint.val c) : ℂ) = rayPoint := by
  simp [endpoint, rayPoint, pow_two]

theorem endpointU_val (c : ℝ) : (endpointU.val c : ℂ) = Contour.u rayPoint := by
  simp only [endpointU, Expr.mul_val, Expr.div_val, Expr.add_val, Expr.sub_val, Expr.number_val,
    Expr.one_val, Expr.three_val, Contour.u, residueV]
  push_cast
  rw [endpoint_val, show ∀ x y : ℂ, x*y*y = x*y^2 by intros; ring]
  ring

theorem endpointBase_val (c : ℝ) : (endpointBase.val c : ℂ) = realBase rayPoint := by
  simp only [endpointBase, Expr.mul_val, Expr.div_val, Expr.sub_val, Expr.number_val,
    Expr.one_val, Expr.three_val, realBase]
  push_cast
  rw [endpoint_val]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem endpointFactor_val (c : ℝ) : (endpointFactor.val c : ℂ) = Pair.factorAt rayPoint := by
  simp only [endpointFactor, Expr.mul_val, Expr.div_val, Expr.add_val, Expr.sub_val,
    Expr.one_val, Expr.three_val, Expr.nine_val, Expr.number_val, Pair.factorAt]
  push_cast
  rw [endpoint_val]
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  ring

def normalizer := Pair.factorAt rayPoint * horner (Contour.u rayPoint) derivative

theorem normalization_val (c : ℝ) : (normalization.val c : ℂ) = -normalizer := by
  rw [normalization, Expr.neg_val, Expr.mul_val, ofReal_neg, ofReal_mul, endpointFactor_val,
    realHorner_val, endpointU_val, normalizer]

theorem multiplier_val (c : ℝ) :
    (multiplier.val c : ℂ) = ((delta : ℂ) - realBase rayPoint) / normalizer := by
  rw [multiplier, Expr.div_val, Expr.sub_val, δ_val, ofReal_div, ofReal_sub, endpointBase_val,
    normalization_val, div_neg, ← neg_div, neg_sub]

end Copositive.Paper10.Fourier
