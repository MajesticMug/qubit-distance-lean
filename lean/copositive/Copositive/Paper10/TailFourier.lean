import Copositive.Paper10.TailRadial
import Copositive.Paper10.TailWindow
import Copositive.Paper10.Transforms

/-!
# Fourier positivity and the one-coordinate replacement operator

The replacement sum includes the old letter. This adds n times the
identity to Hamming adjacency and gives eigenvalue 4(n − wt).
-/

noncomputable section

namespace Copositive.Paper10.Tail

open Finset

variable {n : ℕ}

theorem U_add (f g : Word n → ℝ) (x : Word n) :
    U (fun y => f y + g y) x = U f x + U g x := by
  simp only [U, mul_add, sum_add_distrib, add_div]

theorem U_sub (f g : Word n → ℝ) (x : Word n) :
    U (fun y => f y - g y) x = U f x - U g x := by
  simp only [U, mul_sub, sum_sub_distrib, sub_div]

theorem U_scale (c : ℝ) (f : Word n → ℝ) (x : Word n) :
    U (fun y => c * f y) x = c * U f x := by
  simp only [U, mul_left_comm _ c, ← mul_sum, mul_div_assoc]

theorem U_at_zero (f : Word n → ℝ) : U f 0 = (∑ y, f y) / 2 ^ n := by simp [U, chi_zero]

theorem sum_U (f : Word n → ℝ) : ∑ y, U f y = 2 ^ n * f 0 := by
  have h := U_at_zero (U f)
  rw [U_U] at h
  rw [h]
  field_simp

private def s (i j : Fin 4) : ℤ := if i = 0 ∨ j = 0 ∨ i = j then 1 else -1

private theorem character_product (x y : Word n) :
    ∃ z : Word n, ∀ t, chi z t = chi x t * chi y t := by
  have h : ∀ i j : Fin 4, ∃ k : Fin 4, ∀ t, s k t = s i t * s j t := by decide
  have hs (i j : Fin 4) : (s i j : ℝ) = sign i j := by simp [s, sign]
  choose u hu using h
  refine ⟨fun k => u (x k) (y k), fun t => ?_⟩
  unfold chi
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro k _
  rw [← hs, hu, Int.cast_mul, hs, hs]

theorem U_mul_nonneg {f g : Word n → ℝ} (hf : ∀ x, 0 ≤ U f x) (hg : ∀ x, 0 ≤ U g x)
    (x : Word n) : 0 ≤ U (fun y => f y * g y) x := by
  let h (y : Word n) := chi x y * f y
  have hh (z : Word n) : 0 ≤ U h z := by
    obtain ⟨w, hw⟩ := character_product z x
    simpa only [U, hw, mul_assoc, h] using hf w
  have hp := sum_nonneg (s := univ) (fun z _ => mul_nonneg (hh z) (hg z))
  rw [U_pair, U_U] at hp
  exact div_nonneg (by simpa only [h, mul_assoc] using hp) (by positivity)

def replaceSum (f : Word n → ℝ) (x : Word n) : ℝ :=
  ∑ k, ∑ i, f (Function.update x k i)

private theorem chi_replace (x y : Word n) (k : Fin n) :
    ∑ i, chi (Function.update x k i) y = if y k ≠ 0 then 0 else 4 * chi x y := by
  let rest := ∏ l ∈ univ.erase k, sign (x l) (y l)
  have h (i : Fin 4) : chi (Function.update x k i) y = rest * sign i (y k) := by
    unfold chi
    rw [← prod_erase_mul _ _ (mem_univ k), Function.update_self]
    congr 1
    apply prod_congr rfl
    intro l hl
    rw [Function.update_of_ne (mem_erase.mp hl).1]
  simp_rw [h]
  rw [← mul_sum]
  have hs (j : Fin 4) : ∑ i, sign i j = if j ≠ 0 then 0 else 4 := by
    fin_cases j <;> simp (config := { decide := true }) only [Fin.sum_univ_four, sign, ite_true, ite_false] <;> norm_num
  rw [hs]
  by_cases hy : y k ≠ 0
  · simp [hy]
  have he : chi x y = rest * sign (x k) (y k) := (prod_erase_mul _ _ (mem_univ k)).symm
  simp [he, sign, not_ne_iff.mp hy, mul_comm]

theorem replaceSum_U (f : Word n → ℝ) (x : Word n) :
    replaceSum (U f) x = U (fun y => (4 * (n - (wt y : ℝ))) * f y) x := by
  have hs (y : Word n) : ∑ k, ∑ i, chi (Function.update x k i) y =
      4 * (n - (wt y : ℝ)) * chi x y := by
    simp_rw [chi_replace]
    rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, zero_count,
      Nat.cast_sub (weight_bound y)]
    ring
  unfold replaceSum U
  simp only [← sum_div]
  congr 1
  simp_rw [show ∀ k, (∑ i, ∑ y, chi (Function.update x k i) y * f y) =
      ∑ y, ∑ i, chi (Function.update x k i) y * f y from fun _ => sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [← sum_mul, hs]
  ring

theorem replaceSum_eq (f : Word n → ℝ) (x : Word n) :
    replaceSum f x = U (fun y => (4 * (n - (wt y : ℝ))) * U f y) x := by
  rw [← replaceSum_U, U_U]

private theorem wt_update (x : Word n) (k : Fin n) (i : Fin 4) :
    wt (Function.update x k i) =
      (wt x - (if x k ≠ 0 then 1 else 0)) + (if i ≠ 0 then 1 else 0) := by
  have h (y : Word n) : wt y =
      (∑ l ∈ univ.erase k, if y l ≠ 0 then 1 else 0) + (if y k ≠ 0 then 1 else 0) := by
    rw [sum_erase_add _ (fun l => if y l ≠ 0 then 1 else 0) (mem_univ k), sum_boole, wt,
      Nat.cast_id]
  rw [h, h x, Function.update_self, Nat.add_sub_cancel]
  congr 1
  apply sum_congr rfl
  intro l hl
  rw [Function.update_of_ne (mem_erase.mp hl).1]

theorem replaceSum_radial (f : ℕ → ℝ) (x : Word n) :
    replaceSum (fun y => f (wt y)) x = radialAdj n f (wt x) + n * f (wt x) := by
  have h (k : Fin n) : ∑ i, f (wt (Function.update x k i)) =
      if x k ≠ 0 then f (wt x - 1) + 3 * f (wt x) else f (wt x) + 3 * f (wt x + 1) := by
    simp_rw [wt_update]
    by_cases hk : x k ≠ 0
    · have hp : 0 < wt x := card_pos.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
      simp (config := { decide := true }) only [Fin.sum_univ_four, if_pos hk, ite_true, ite_false,
        add_zero, Nat.sub_add_cancel hp]
      ring
    · simp (config := { decide := true }) only [Fin.sum_univ_four, hk, ite_true, ite_false, add_zero,
        Nat.sub_zero]
      ring
  unfold replaceSum
  simp_rw [h]
  rw [sum_ite, sum_const, sum_const, zero_count, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_sub (weight_bound x), radialAdj]
  unfold wt
  ring

end Copositive.Paper10.Tail
