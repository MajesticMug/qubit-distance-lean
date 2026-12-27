import Copositive.Paper10.CodeTransform
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-!
# From exact code detection to shadow constraints

We normalize the squared trace by L² and the squared Hilbert-Schmidt norm
by L. Cauchy-Schwarz compares the two for every compression. A scalar
compression gives equality, including when its scalar is nonzero.
-/

noncomputable section

namespace Copositive.Paper10

open Matrix Pauli

variable {n L d : ℕ}

private theorem sum_sq_bound (f : Fin L → ℝ) :
    (∑ i, f i) ^ 2 ≤ (L : ℝ) * ∑ i, (f i) ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => 1) f

private theorem trace_bound (C : Matrix (Fin L) (Fin L) ℂ) :
    Complex.normSq (trace C) ≤ L * mass C := by
  calc
    _ ≤ L * ∑ i, Complex.normSq (C i i) := by
      simp only [Complex.normSq_apply, trace, diag_apply, Complex.re_sum, Complex.im_sum,
        ← sq, Finset.sum_add_distrib, mul_add]
      exact add_le_add (sum_sq_bound _) (sum_sq_bound _)
    _ ≤ L * mass C := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro i _
      exact Finset.single_le_sum (f := fun j => Complex.normSq (C i j))
        (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)

private theorem trace_scalar (c : ℂ) :
    Complex.normSq (trace (c • (1 : Matrix (Fin L) (Fin L) ℂ))) =
      L * mass (c • (1 : Matrix (Fin L) (Fin L) ℂ)) := by
  simp [mass, Matrix.one_apply, smul_eq_mul, apply_ite]
  ring

private theorem U_div (f : Word n → ℝ) (r : ℝ) (x : Word n) :
    U (fun y => f y / r) x = U f x / r := by
  simp only [U, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  exact mul_right_comm _ _ _

/-- Every exact qubit code supplies per-word enumerators obeying the
MacWilliams identity, the shadow inequalities, and equality below distance. -/
theorem code_enumerators (hL : 2 ≤ L) (h : IsCode n L d) :
    ∃ a b : Word n → ℝ, a 0 = 1 ∧ (∀ x, 0 ≤ a x) ∧ (∀ x, a x ≤ b x) ∧
      (∀ x, wt x < d → b x = a x) ∧ (∀ x, b x = (L : ℝ) * U a x) ∧
      (∀ x, 0 ≤ U (T a) x) := by
  obtain ⟨V, hV, detect⟩ := h
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  refine ⟨fun x => numerator V x / (L : ℝ) ^ 2,
    fun x => mass (Vᴴ * W x * V) / L, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [numerator, W_zero, Matrix.mul_one, hV, trace_one, Fintype.card_fin,
      Complex.normSq_natCast, ← sq]
    exact div_self (by positivity)
  · intro x
    exact div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)
  · intro x
    rw [div_le_div_iff₀ (by positivity) hL', numerator, sq, ← mul_assoc, mul_comm (mass _)]
    exact mul_le_mul_of_nonneg_right (trace_bound _) hL'.le
  · intro x hx
    obtain ⟨c, hc⟩ := detect x hx
    dsimp only [numerator]
    rw [hc, trace_scalar, sq]
    field_simp
  · intro x
    rw [U_div, ordinary_transform]
    field_simp
  · intro x
    have ht : T (fun y => numerator V y / (L : ℝ) ^ 2) =
        (fun y => T (numerator V) y / (L : ℝ) ^ 2) := by
      funext y
      exact (mul_div_assoc _ _ _).symm
    rw [ht, U_div, shadow_transform]
    exact div_nonneg (mass_nonneg _) (sq_nonneg _)

end Copositive.Paper10
