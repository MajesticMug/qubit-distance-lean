import Copositive.Paper10.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The two reflections on words

Tensor the one-site identities, including the minus sign in the braid relation.
This avoids assuming any permutation symmetry of the code.
-/

noncomputable section

namespace Copositive.Paper10

variable {n : ℕ}

theorem chi_symm (x y : Word n) : chi x y = chi y x := by
  unfold chi
  apply Finset.prod_congr rfl
  intro i _
  simp only [sign, eq_comm (a := y i) (b := x i), or_left_comm]

private def intSign (i j : Fin 4) : ℤ := if i = 0 ∨ j = 0 ∨ i = j then 1 else -1

private theorem cast_intSign (i j : Fin 4) : (intSign i j : ℝ) = sign i j := by
  unfold intSign sign
  split <;> simp

private theorem sign_orthogonal (i j : Fin 4) :
    ∑ k, sign i k * sign k j = if i = j then (4 : ℝ) else 0 := by
  have h : ∀ i j : Fin 4, ∑ k, intSign i k * intSign k j = if i = j then 4 else 0 := by
    simp only [Fin.sum_univ_four]
    decide +kernel
  simpa [cast_intSign] using congrArg (Int.cast : ℤ → ℝ) (h i j)

theorem chi_orthogonal (x y : Word n) :
    ∑ z, chi x z * chi z y = if x = y then (4 : ℝ)^n else 0 := by
  have h := Finset.prod_congr (s₁ := Finset.univ) rfl (fun k _ => sign_orthogonal (x k) (y k))
  rw [Fintype.prod_sum] at h
  simp only [Finset.prod_mul_distrib] at h
  unfold chi
  rw [h]
  by_cases hxy : x = y
  · subst y
    simp
  rw [if_neg hxy]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hxy
  exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

private theorem double_transform (a f : Word n → ℝ) (x : Word n) :
    U (fun z => a z * U f z) x =
      (∑ y, (∑ z, chi x z * a z * chi z y) * f y) / 4^n := by
  have h4 : (4 : ℝ)^n = 2^n * 2^n := by rw [← mul_pow]; norm_num
  unfold U
  simp only [← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div, Finset.sum_mul, h4, div_mul_eq_div_div]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem U_U (f : Word n → ℝ) : U (U f) = f := by
  funext x
  have h := double_transform (fun _ => 1) f x
  simp only [one_mul, mul_one, chi_orthogonal, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] at h
  rw [h]
  field_simp

private def parity (i : Fin 4) : ℝ := if i ≠ 0 then -1 else 1

private theorem local_shadow (i j : Fin 4) :
    ∑ k, sign i k * parity k * sign k j = (-2 : ℝ) * parity i * sign i j * parity j := by
  let p (k : Fin 4) : ℤ := if k ≠ 0 then -1 else 1
  have h : ∀ i j : Fin 4, ∑ k, intSign i k * p k * intSign k j =
      -2 * p i * intSign i j * p j := by
    simp only [Fin.sum_univ_four]
    decide +kernel
  simpa [cast_intSign, p, parity] using congrArg (Int.cast : ℤ → ℝ) (h i j)

theorem shadow_kernel (x y : Word n) :
    ∑ z, chi x z * (-1 : ℝ)^wt z * chi z y =
      (-2 : ℝ)^n * (-1 : ℝ)^wt x * chi x y * (-1 : ℝ)^wt y := by
  have hp (z : Word n) : ∏ k, parity (z k) = (-1 : ℝ)^wt z := by
    unfold parity
    rw [← Finset.prod_filter, Finset.prod_const, wt]
  have h := Finset.prod_congr (s₁ := Finset.univ) rfl (fun k _ => local_shadow (x k) (y k))
  rw [Fintype.prod_sum] at h
  simpa only [chi, Finset.prod_mul_distrib, hp, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] using h

theorem J_eq (f : Word n → ℝ) (x : Word n) : J f x = (-1 : ℝ)^n * T (U (T f)) x := by
  unfold J T
  rw [double_transform]
  simp only [shadow_kernel, U, ← mul_div_assoc, Finset.mul_sum]
  have h4 : (4 : ℝ)^n = 2^n * 2^n := by rw [← mul_pow]; norm_num
  rw [h4, div_mul_eq_div_div, Finset.sum_div (f := fun i => (-2 : ℝ)^n * (-1 : ℝ)^wt x * chi x i * (-1 : ℝ)^wt i * f i)]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  rw [show (-2 : ℝ) = -1 * 2 by norm_num, mul_pow]
  field_simp

theorem U_pair (f g : Word n → ℝ) :
    ∑ x, U f x * g x = ∑ x, f x * U g x := by
  simp only [U, div_mul_eq_mul_div, ← mul_div_assoc, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [chi_symm]
  ring

theorem J_pair (f g : Word n → ℝ) :
    ∑ x, J f x * g x = ∑ x, f x * J g x := by
  unfold J
  rw [U_pair, ← U_pair f (T (U g))]
  apply Finset.sum_congr rfl
  intro x _
  unfold T
  ring

end Copositive.Paper10
