import Copositive.Paper10.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Exact qubit codes and the two Pauli identities

An encoder has orthonormal columns and detects an error when the compression
of that error is scalar. No additivity or nondegeneracy is required.

To handle the ordinary and shadow transforms we calculate the four-index
kernels on one site over the integers, then take products. The extra sign on
the nonidentity letters exchanges the input indices in the kernel and
replaces the output label by its product with XZ, up to phase. When this
kernel acts on a projector the exchange is a transpose, which is crucial
for shadow positivity.
-/

noncomputable section

namespace Copositive.Paper10

open Matrix

/-- The computational basis of the physical qubits. -/
abbrev Bits (n : ℕ) := Fin n → Fin 2

/-- Representatives I, X, Z, XZ of the Pauli operators modulo phase.
The last representative is -iY. Multiplying an error by a phase preserves
scalar compression and the squared magnitudes used in both enumerators. -/
def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, 0; 0, -1], !![0, -1; 1, 0]]

variable {n : ℕ}

/-- Tensor product of the indicated one-qubit errors, in the computational basis. -/
def W (x : Word n) : Matrix (Bits n) (Bits n) ℂ :=
  Matrix.of fun a b => ∏ k, (pauli (x k) (a k) (b k) : ℂ)

/-- An L-dimensional complex subspace of n qubits with distance at least d. -/
def IsCode (n L d : ℕ) : Prop :=
  ∃ V : Matrix (Bits n) (Fin L) ℂ, Vᴴ * V = 1 ∧
    ∀ x : Word n, wt x < d → ∃ c : ℂ, Vᴴ * W x * V = c • (1 : Matrix (Fin L) (Fin L) ℂ)

theorem W_zero : W (0 : Word n) = 1 := by
  have h : ∀ i j : Fin 2, pauli 0 i j = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  apply Matrix.ext
  intro a b
  rw [W, Matrix.of_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst b
    simp [h]
  · rw [if_neg hab]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hab
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [h, hk])

namespace Pauli

private def s (i j : Fin 4) : ℤ := if i = 0 ∨ j = 0 ∨ i = j then 1 else -1
private def t (j : Fin 4) : ℤ := if j ≠ 0 then -1 else 1

/-- Both local identities hold for each of the four labels and sixteen index tuples. -/
private theorem local_identities : ∀ (i : Fin 4) (a b c d : Fin 2),
    (∑ j, s i j * pauli j a b * pauli j c d) = 2 * pauli i a c * pauli i b d ∧
    (∑ j, s i j * t j * pauli j a b * pauli j c d) =
      2 * pauli i.rev a d * pauli i.rev b c := by
  simp only [Fin.sum_univ_four]
  decide +kernel

private theorem cast_s (i j : Fin 4) : (s i j : ℂ) = sign i j := by
  unfold s sign
  split <;> simp

private theorem local_ordinary (i : Fin 4) (a b c d : Fin 2) :
    (∑ j, (sign i j : ℂ) * pauli j a b * star (pauli j c d : ℂ)) =
      2 * (pauli i a c : ℂ) * star (pauli i b d : ℂ) := by
  simpa [cast_s] using congrArg (Int.cast : ℤ → ℂ) (local_identities i a b c d).1

private theorem local_shadow (i : Fin 4) (a b c d : Fin 2) :
    (∑ j, (sign i j : ℂ) * (if j ≠ 0 then -1 else 1) * pauli j a b * star (pauli j c d : ℂ)) =
      2 * (pauli i.rev a d : ℂ) * star (pauli i.rev b c : ℂ) := by
  have ht (j : Fin 4) : (t j : ℂ) = (if j ≠ 0 then -1 else 1) := by
    unfold t
    split <;> simp
  simpa [cast_s, ht] using congrArg (Int.cast : ℤ → ℂ) (local_identities i a b c d).2

theorem ordinary_kernel (x : Word n) (a b c d : Bits n) :
    (∑ y, (chi x y : ℂ) * W y a b * star (W y c d)) =
      2 ^ n * W x a c * star (W x b d) := by
  have h := Finset.prod_congr (s₁ := Finset.univ) rfl
    (fun k _ => local_ordinary (x k) (a k) (b k) (c k) (d k))
  rw [Fintype.prod_sum] at h
  simpa only [chi, Complex.ofReal_prod, W, Matrix.of_apply, star_prod, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

private theorem parity (y : Word n) :
    ∏ k, (if y k ≠ 0 then (-1 : ℂ) else 1) = (-1 : ℂ) ^ wt y := by
  rw [← Finset.prod_filter, Finset.prod_const, wt]

theorem shadow_kernel (x : Word n) (a b c d : Bits n) :
    (∑ y, (chi x y : ℂ) * (-1) ^ wt y * W y a b * star (W y c d)) =
      2 ^ n * W (Fin.rev ∘ x) a d * star (W (Fin.rev ∘ x) b c) := by
  have h := Finset.prod_congr (s₁ := Finset.univ) rfl
    (fun k _ => local_shadow (x k) (a k) (b k) (c k) (d k))
  rw [Fintype.prod_sum] at h
  simpa only [chi, Complex.ofReal_prod, W, Matrix.of_apply, Function.comp_apply, star_prod,
    Finset.prod_mul_distrib, parity, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

end Pauli

end Copositive.Paper10
