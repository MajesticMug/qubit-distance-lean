import Copositive.Paper10.TailSeed
import Mathlib.Tactic.LinearCombination

/-!
# Product probabilities for the high-weight layers

A product probability with mean weight i places at least 1/(n+1) of
its mass at i. Products with mean at least 3n/4 have small transforms,
dominated by the self-dual product with density one half. The latter
has exponentially little mass on all these layers.
-/

noncomputable section

namespace Copositive.Paper10.Tail

open Finset

variable {n i : ℕ} {s : ℝ}

def product (s : ℝ) (x : Word n) : ℝ := (s / 3) ^ wt x * (1 - s) ^ (n - wt x)

theorem product_nonneg (hl : 0 ≤ s) (hu : s ≤ 1) (x : Word n) : 0 ≤ product s x := by
  unfold product
  exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hu) _)

theorem U_product (s : ℝ) (x : Word n) : U (product s) x = (1 - 4 * s / 3) ^ wt x / 2 ^ n := by
  have h := character_sum (RingHom.id ℝ) x (1 - s) (s / 3)
  rw [show 1 - s + 3 * (s / 3) = 1 by ring, show 1 - s - s / 3 = 1 - 4 * s / 3 by ring,
    one_pow, mul_one] at h
  exact congrArg (· / 2 ^ n) h

theorem J_product (s : ℝ) : J (product s : Word n → ℝ) = product (3 / 2 - s) := by
  have h : T (U (product s : Word n → ℝ)) = U (product (3 / 2 - s)) := by
    funext x
    rw [T, U_product, U_product, ← mul_div_assoc, ← mul_pow]
    congr 2
    ring
  rw [J, h, U_U]

theorem product_layer_le (hl : 0 ≤ s) (hu : s ≤ 1) (x : Word n) :
    layerSize n x * product s x ≤ 1 := by
  have hr : Radial (product s : Word n → ℝ) := fun x y h => by simp only [product, h]
  refine (layer_le_sum hr (product_nonneg hl hu) x).trans ?_
  have h := (U_at_zero (product s : Word n → ℝ)).symm.trans (U_product s _)
  rw [wt_zero, pow_zero] at h
  field_simp at h
  exact h.le

theorem U_half (x : Word n) : U (product (1/2)) x = product (1/2) x := by
  rw [U_product, product, show 1 - 4 * (1/2:ℝ) / 3 = 1 / 3 by norm_num]
  have h : (2 : ℝ)^n = 2^wt x * 2^(n - wt x) := by
    rw [← pow_add, Nat.add_sub_of_le (weight_bound x)]
  rw [h, show 1 - (1 / 2:ℝ) = 1 / 2 by norm_num]
  simp only [div_pow, one_pow]
  field_simp

theorem U_product_bound (hl : 3 / 4 ≤ s) (hu : s ≤ 1) (x : Word n) :
    |U (product s) x| ≤ product (1/2) x := by
  rw [← U_half, U_product, U_product, abs_div, abs_pow, abs_of_pos (by positivity : 0 < (2 : ℝ)^n)]
  refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ _) (by positivity)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def mass (n : ℕ) (s : ℝ) (j : ℕ) : ℝ :=
  s ^ j * (1 - s) ^ (n - j) * n.choose j

private theorem mass_difference {j : ℕ} (hj : j < n) (s : ℝ) :
    ((j : ℝ) + 1) * (mass n s (j + 1) - mass n s j) =
      s ^ j * (1 - s) ^ (n - (j + 1)) * n.choose j * (n * s - j - 1 + s) := by
  have h : (n.choose (j + 1) : ℝ) * (j + 1 : ℝ) = n.choose j * (n - (j : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hj.le] using
      congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n j)
  unfold mass
  rw [pow_succ, show n - j = n - (j + 1) + 1 by omega, pow_succ]
  linear_combination (s^j * (1 - s)^(n - (j + 1)) * s) * h

private theorem mode (hl : 0 ≤ s) (hu : s ≤ 1) (he : n * s = i) (hi : i ≤ n)
    (j : ℕ) (hj : j ≤ n) : mass n s j ≤ mass n s i := by
  have h (k : ℕ) : 0 ≤ s ^ k * (1 - s) ^ (n - (k + 1)) * n.choose k :=
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hu) _)) (by positivity)
  rcases le_total j i with hji | hij
  · clear hj
    induction hji using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k hk ih =>
      refine le_trans ?_ ih
      have hki : (k : ℝ) + 1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt hk)
      apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (k : ℝ) + 1)
      rw [mass_difference (hk.trans_le hi)]
      exact mul_nonneg (h k) (by linarith)
  · induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      refine le_trans ?_ (ih (by omega))
      have hki : (i : ℝ) ≤ k := by exact_mod_cast hk
      apply sub_nonpos.mp
      apply nonpos_of_mul_nonpos_right _ (by positivity : 0 < (k : ℝ) + 1)
      rw [mass_difference (show k < n by omega)]
      exact mul_nonpos_of_nonneg_of_nonpos (h k) (by linarith)

theorem product_layer_mode (hl : 0 ≤ s) (hu : s ≤ 1) (x : Word n) (he : n * s = wt x) :
    1 ≤ (n + 1 : ℝ) * (layerSize n x * product s x) := by
  have hx : mass n s (wt x) = layerSize n x * product s x := by
    unfold mass layerSize product
    rw [div_pow]
    field_simp
  calc
    1 = ∑ j ∈ range (n + 1), mass n s j := by
      unfold mass
      rw [← add_pow, add_sub_cancel, one_pow]
    _ ≤ ∑ _j ∈ range (n + 1), mass n s (wt x) :=
      sum_le_sum fun j hj => mode hl hu he (weight_bound x) j (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one, hx]

theorem half_tail (x : Word n) (hx : 3 * n ≤ 4 * (wt x : ℝ)) :
    layerSize n x * product (1/2) x ≤ decay ^ n := by
  have hratio : (3 / 2 : ℝ)^n * (1 / 2)^wt x ≤ decay ^ n := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by unfold decay; positivity)
    have hnat : 3 * n ≤ 4 * wt x := by exact_mod_cast hx
    rw [mul_pow, ← pow_mul (1 / 2 : ℝ), Nat.mul_comm (wt x), ← pow_mul (3 / 2 : ℝ),
      Nat.mul_comm n, pow_mul (3 / 2 : ℝ)]
    refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hnat) (by positivity)) ?_
    rw [pow_mul (1 / 2 : ℝ), ← mul_pow, ← pow_mul decay, Nat.mul_comm n, pow_mul decay]
    exact pow_le_pow_left₀ (by positivity) (by norm_num [decay]) _
  have he : product (1/2) x = ((3 / 2 : ℝ)^n * (1 / 2)^wt x) * product (2/3) x := by
    have h : (3 / 2 : ℝ)^n = (3 / 2)^wt x * (3 / 2)^(n - wt x) := by
      rw [← pow_add, Nat.add_sub_of_le (weight_bound x)]
    rw [h, product, product]
    calc
      _ = ((3 / 2 : ℝ) * (1 / 2) * (2 / 3 / 3)) ^ wt x * ((3 / 2 : ℝ) * (1 - 2 / 3)) ^ (n - wt x) := by norm_num
      _ = _ := by simp only [mul_pow]; ring
  rw [he, mul_left_comm]
  exact (mul_le_of_le_one_right (by positivity) (product_layer_le (by norm_num) (by norm_num) x)).trans hratio

end Copositive.Paper10.Tail
