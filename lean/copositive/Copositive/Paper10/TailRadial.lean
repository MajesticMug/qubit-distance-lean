import Copositive.Paper10.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Weight layers and the radial generating function

The polynomial version identifies the layer sums of each character,
including the layer size at the trivial character. The real version
will be used to transform products of one-site probability measures.
-/

noncomputable section

namespace Copositive.Paper10

open Finset Polynomial

variable {n : ℕ}

def layerSize (n : ℕ) (x : Word n) : ℝ := (3 : ℝ) ^ wt x * n.choose (wt x)

namespace Tail

def layer (n i : ℕ) := univ.filter fun x : Word n => wt x = i

def Radial (f : Word n → ℝ) : Prop := ∀ x y, wt x = wt y → f x = f y

theorem weight_bound (x : Word n) : wt x ≤ n := by
  unfold wt
  exact le_trans (card_filter_le _ _) (by simp)

theorem zero_count (x : Word n) :
    #{k | ¬x k ≠ 0} = n - wt x := by
  have h := card_filter_add_card_filter_not (s := univ) (fun k => x k ≠ 0)
  simp only [card_univ, Fintype.card_fin] at h
  unfold wt
  omega

variable {R : Type*} [CommRing R]

private theorem by_letter (x : Word n) (a b : R) :
    ∏ k, (if x k ≠ 0 then b else a) = b ^ wt x * a ^ (n - wt x) := by
  rw [prod_ite, prod_const, prod_const, zero_count, wt]

private theorem letter_sum (φ : ℝ →+* R) (a b : R) (i : Fin 4) :
    ∑ j, φ (sign i j) * (if j ≠ 0 then b else a) = if i ≠ 0 then a - b else a + 3 * b := by
  have hx : φ (-1) = -1 := by simp
  have hy : φ 1 = 1 := by simp
  fin_cases i <;> simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, sign]
    <;> simp (config := { decide := true }) only [ite_true, ite_false, hx, hy]
    <;> ring

theorem character_sum (φ : ℝ →+* R) (x : Word n) (a b : R) :
    ∑ y, φ (chi x y) * (b ^ wt y * a ^ (n - wt y)) =
      (a - b) ^ wt x * (a + 3 * b) ^ (n - wt x) := by
  have h := prod_congr (s₁ := univ) rfl (fun k _ => letter_sum φ a b (x k))
  rw [Fintype.prod_sum, by_letter] at h
  simpa only [prod_mul_distrib, ← map_prod, by_letter, chi] using h

theorem chi_zero (x : Word n) : chi 0 x = 1 := by
  simp [chi, sign]

theorem wt_zero : wt (0 : Word n) = 0 := by simp [wt]

theorem layer_sum (x : Word n) (i : ℕ) :
    ∑ y ∈ layer n i, chi x y =
      ((1 - X) ^ wt x * (1 + 3 * X) ^ (n - wt x) : ℝ[X]).coeff i := by
  rw [← character_sum C, Polynomial.finsetSum_coeff, layer, sum_filter]
  apply sum_congr rfl
  intro y _
  simp [coeff_C_mul, coeff_X_pow, eq_comm (a := i), mul_ite]

theorem layer_card {i : ℕ} (hi : i ≤ n) :
    ((layer n i).card : ℝ) = 3 ^ i * n.choose i := by
  have h := layer_sum (0 : Word n) i
  simp only [chi_zero, sum_const, nsmul_eq_mul, mul_one, wt_zero, pow_zero, one_mul,
    Nat.sub_zero] at h
  rw [h, add_comm, add_pow, Polynomial.finsetSum_coeff]
  have hc (j : ℕ) : (((3 * X) ^ j * 1 ^ (n - j) * (n.choose j : ℝ[X])) : ℝ[X]).coeff i =
      if j = i then (3 : ℝ)^j * n.choose j else 0 := by
    rw [show ((3 * X) ^ j * 1 ^ (n - j) * (n.choose j : ℝ[X])) =
        C ((3 : ℝ)^j * n.choose j) * X^j by
          simp only [mul_pow, map_mul, map_pow, map_natCast, map_ofNat, one_pow]
          ring, coeff_C_mul]
    simp [coeff_X_pow, eq_comm (a := i), mul_ite]
  simp_rw [hc]
  rw [sum_ite_eq', if_pos (mem_range.mpr (by omega))]

theorem layerSize_eq (x : Word n) :
    layerSize n x = ((layer n (wt x)).card : ℝ) := (layer_card (weight_bound x)).symm

theorem layer_nonempty {i : ℕ} (hi : i ≤ n) : (layer n i).Nonempty := by
  have hp := Nat.choose_pos hi
  have : (0 : ℝ) < (layer n i).card := by rw [layer_card hi]; positivity
  exact card_pos.mp (by exact_mod_cast this)

theorem sum_by_layer (f : Word n → ℝ) :
    ∑ i ∈ range (n + 1), ∑ y ∈ layer n i, f y = ∑ y, f y :=
  sum_fiberwise_of_maps_to (g := wt) (fun x _ => mem_range.mpr (Nat.lt_succ_of_le (weight_bound x))) f

theorem radial_layer {f : Word n → ℝ} (hr : Radial f) (x : Word n) :
    ∑ y ∈ layer n (wt x), f y = layerSize n x * f x := by
  rw [layerSize_eq, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl (fun y hy => hr y x (mem_filter.mp hy).2)

theorem Radial.U {f : Word n → ℝ} (hr : Radial f) : Radial (U f) := by
  intro x y hxy
  unfold Copositive.Paper10.U
  rw [← sum_by_layer, ← sum_by_layer (fun z => chi y z * f z)]
  congr 1
  apply sum_congr rfl
  intro i hi
  obtain ⟨a, ha⟩ := layer_nonempty (Nat.le_of_lt_succ (mem_range.mp hi))
  have h (t : Word n) : ∑ z ∈ layer n i, chi t z * f z = (∑ z ∈ layer n i, chi t z) * f a := by
    rw [sum_mul]
    exact sum_congr rfl (fun z hz => congrArg (chi t z * ·)
      (hr z a ((mem_filter.mp hz).2.trans (mem_filter.mp ha).2.symm)))
  rw [h, h, layer_sum, layer_sum, hxy]

theorem layer_le_sum {f : Word n → ℝ} (hr : Radial f) (hf : ∀ x, 0 ≤ f x) (x : Word n) :
    layerSize n x * f x ≤ ∑ y, f y := by
  rw [← radial_layer hr]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hf y)

end Tail

theorem layerSize_pos (n : ℕ) (x : Word n) : 0 < layerSize n x := by
  unfold layerSize
  have := Nat.choose_pos (Tail.weight_bound x)
  positivity

end Copositive.Paper10
