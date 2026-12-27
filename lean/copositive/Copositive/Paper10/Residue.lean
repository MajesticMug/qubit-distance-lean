import Copositive.Paper10.ResidueIntegral
import Copositive.Paper10.Transforms
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exact shadow identity for the modified coefficient family

`residueH_identity` allows an arbitrary entire function of the invariant,
including the exponential used to move the saddle. Its proof does not
truncate a Laurent expansion.
-/

noncomputable section

namespace Copositive.Paper10

open Complex Residue

def residueLayer (m : ℕ) (E : ℂ → ℂ) (r : ℝ) (k : ℕ) : ℝ :=
  ((2 * Real.pi * I)⁻¹ * ∮ t in C(0, r), kernel m E t * atom k t).re

def residueH (m : ℕ) (E : ℂ → ℂ) (r : ℝ) (x : Word (6 * m)) : ℝ :=
  residueLayer m E r (wt x)

theorem residueLayer_even (m : ℕ) (E : ℂ → ℂ) (r : ℝ) {k : ℕ} (hk : Even k) :
    residueLayer m E r k = 0 := by
  simp [residueLayer, atom, Nat.even_iff.mp hk, circleIntegral]

theorem residueLayer_odd (m : ℕ) (E : ℂ → ℂ) (r : ℝ) (j : ℕ) :
    residueLayer m E r (2 * j + 1) =
      ((2 * Real.pi * I)⁻¹ * ∮ t in C(0, r),
        (1 + 3 * t) ^ 2 / (t * (1 - t) ^ 2) ^ (m + 1) * E (residueV t) * t ^ j).re := by
  simp only [residueLayer, kernel, atom, if_pos (show (2 * j + 1) % 2 = 1 by omega),
    show (2 * j + 1) / 2 = j by omega]

namespace Residue

variable {m : ℕ} {E : ℂ → ℂ} {r : ℝ}

private theorem integral_odd (hE : Differentiable ℂ E) (hr : 0 < r) (hr1 : r < 1)
    (x : Word (6 * m)) (hx : Odd (wt x)) :
    (∮ t in C(0, r), kernel m E t * atom (wt x) t) =
      ∑ y : Word (6 * m), ((2 * chi x y / 2 ^ (6 * m) : ℝ) : ℂ) *
        ∮ t in C(0, r), kernel m E t * atom (wt y) t := by
  let f (y : Word (6 * m)) (t : ℂ) :=
    ((2 * chi x y / 2 ^ (6 * m) : ℝ) : ℂ) * (kernel m E t * atom (wt y) t)
  have hf : ∀ y ∈ Finset.univ, CircleIntegrable (f y) 0 r := fun y _ =>
    (integrable m (wt y) hE hr hr1).const_smul (a := ((2 * chi x y / 2 ^ (6 * m) : ℝ) : ℂ))
  have h : (fun t => kernel m E t * test x t) =
      fun t => kernel m E t * atom (wt x) t - ∑ y, f y t := by
    funext t
    rw [test, mul_sub, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    exact mul_left_comm _ _ _
  have hz := integral_zero hE hr hr1 x hx
  rw [h, circleIntegral.integral_sub (integrable m (wt x) hE hr hr1)
      (CircleIntegrable.fun_sum Finset.univ hf), circleIntegral.integral_fun_sum hf] at hz
  simpa only [f, circleIntegral.integral_const_mul] using sub_eq_zero.mp hz

private theorem layer_odd (hE : Differentiable ℂ E) (hr : 0 < r) (hr1 : r < 1)
    (x : Word (6 * m)) (hx : Odd (wt x)) :
    residueH m E r x = 2 * U (residueH m E r) x := by
  unfold U residueH residueLayer
  rw [integral_odd hE hr hr1 x hx, Finset.mul_sum, Complex.re_sum, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_left_comm, Complex.re_ofReal_mul]
  ring

private theorem parity (m : ℕ) (E : ℂ → ℂ) (r : ℝ) :
    T (residueH m E r) = -residueH m E r := by
  funext x
  rw [T, Pi.neg_apply]
  rcases Nat.even_or_odd (wt x) with he | ho
  · rw [residueH, residueLayer_even m E r he, mul_zero, neg_zero]
  · rw [ho.neg_one_pow, neg_one_mul]

end Residue

theorem residueH_identity (m : ℕ) (E : ℂ → ℂ) (hE : Differentiable ℂ E)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    U (residueH m E r) + J (residueH m E r) = residueH m E r := by
  funext x
  have he : Even (6 * m) := Nat.even_iff.mpr (by omega)
  have hneg : U (-residueH m E r) x = -U (residueH m E r) x := by
    simp [U, Finset.sum_neg_distrib, neg_div]
  rw [Pi.add_apply, J_eq, Residue.parity, he.neg_one_pow, one_mul, T, hneg]
  rcases Nat.even_or_odd (wt x) with hx | hx
  · rw [hx.neg_one_pow, one_mul, add_neg_cancel, residueH, residueLayer_even m E r hx]
  · rw [hx.neg_one_pow, neg_one_mul, neg_neg, ← two_mul, Residue.layer_odd hE hr hr1 x hx]

/-- The exponential deformation uses `P` at `(v - 22.3)/38`. -/
def residueExp (m : ℕ) (a : ℝ) (P : ℂ → ℂ) (v : ℂ) : ℂ :=
  exp (m * (a : ℂ) * P ((v - 223 / 10) / 38))

theorem residueExp_identity (m : ℕ) (a : ℝ) (P : ℂ → ℂ) (hP : Differentiable ℂ P)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    U (residueH m (residueExp m a P) r) + J (residueH m (residueExp m a P) r) =
      residueH m (residueExp m a P) r := by
  apply residueH_identity m _ _ r hr hr1
  unfold residueExp
  fun_prop

end Copositive.Paper10
