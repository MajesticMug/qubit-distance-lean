import Copositive.Paper10.TailFourier

/-!
# A probability measure with a small nonnegative transform

Start from the tapered frequency window. Its transform has nonnegative
Fourier coefficients even after multiplication by .31665 n − wt.
Squaring and normalizing gives a probability with the same property.
An exact integer-power comparison controls its total Fourier mass.
-/

noncomputable section

namespace Copositive.Paper10.Tail

open Finset

variable {n : ℕ}

def decay : ℝ := 9999 / 10000

def drop (x : Word n) : ℝ := 31665 / 100000 * n - wt x

structure Seed (a : Word n → ℝ) : Prop where
  radial : Radial a
  nonneg : ∀ x, 0 ≤ a x
  mass : ∑ y, a y = 1
  fourier : ∀ x, 0 ≤ U a x
  tilted : ∀ x, 0 ≤ U (fun y => drop y * a y) x
  small : ∑ y, U a y ≤ decay ^ n

private def A : ℝ := 2 * decay * (811 / 1000)

private def B : ℝ := 63 / 811

set_option exponentiation.threshold 1200 in
private theorem volume_gap : 1 ≤ A ^ 1000 * B ^ 189 := by norm_num [A, B, decay]

private theorem inside_weight {i : ℕ} (hi : 1000 * i ≤ 189 * n) :
    1 ≤ A ^ n * B ^ i := by
  have ha : 0 ≤ A := by norm_num [A, decay]
  have hb : 0 ≤ B := by norm_num [B]
  apply le_of_pow_le_pow_left₀ (n := 1000) (by decide) (by positivity)
  rw [one_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n, Nat.mul_comm i]
  have h : 1 ≤ (A ^ 1000 * B ^ 189) ^ n := one_le_pow₀ volume_gap
  rw [mul_pow, ← pow_mul, ← pow_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb (by norm_num [B]) hi)
    (by positivity))

theorem ball_volume (n : ℕ) :
    ((univ.filter fun x : Word n => 1000 * wt x ≤ 189 * n).card : ℝ) ≤ 2 ^ n * decay ^ n := by
  let ball := univ.filter fun x : Word n => 1000 * wt x ≤ 189 * n
  have ha : 0 ≤ A := by norm_num [A, decay]
  have hb : 0 ≤ B := by norm_num [B]
  have h := character_sum (RingHom.id ℝ) (0 : Word n) 1 B
  simp only [chi_zero, map_one, one_mul, one_pow, mul_one, wt_zero, pow_zero, Nat.sub_zero] at h
  calc
    (ball.card : ℝ) = ∑ _x ∈ ball, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ ball, A ^ n * B ^ wt x := sum_le_sum (fun _ hx => inside_weight (mem_filter.mp hx).2)
    _ ≤ ∑ x : Word n, A ^ n * B ^ wt x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ = 2 ^ n * decay ^ n := by
      rw [← mul_sum, h, ← mul_pow, ← mul_pow, show A * (1 + 3 * B) = 2 * decay by norm_num [A, B, decay]]

private def window (x : Word n) : ℝ := coeff n (wt x)

private def energy (n : ℕ) := ∑ x : Word n, window x ^ 2

private theorem energy_pos (hn : 409600000 ≤ n) : 0 < energy n := by
  have hi : start n + 1 ≤ n := by unfold start; omega
  obtain ⟨x, hx⟩ := layer_nonempty hi
  refine sum_pos' (fun _ _ => sq_nonneg _) ⟨x, mem_univ _, ?_⟩
  rw [window, (mem_filter.mp hx).2]
  exact pow_pos (coeff_first_pos _) _

private theorem origin_bound (hn : 409600000 ≤ n) :
    (∑ x : Word n, window x) ^ 2 ≤ (2 ^ n * decay ^ n) * energy n := by
  let ball := univ.filter fun x : Word n => 1000 * wt x ≤ 189 * n
  have hs : ∑ x ∈ ball, window x = ∑ x : Word n, window x :=
    sum_filter_of_ne (fun _ _ hx => (coeff_support hn hx).2)
  have h := sum_mul_sq_le_sq_mul_sq ball (fun _ => (1 : ℝ)) window
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hs] at h
  refine h.trans (mul_le_mul (ball_volume n) ?_ (sum_nonneg fun _ _ => sq_nonneg _) ?_)
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  · unfold decay
    positivity

private theorem drop_window (hn : 409600000 ≤ n) (x : Word n) :
    0 ≤ U (fun y => drop y * U window y) x := by
  have he : (fun y : Word n => drop y * U window y) =
      (fun y => 1 / 4 * ((4 * (n - (wt y : ℝ))) * U window y -
        (27334 / 10000 * n) * U window y)) := by
    funext y
    unfold drop
    ring
  rw [he, U_scale, U_sub, ← replaceSum_eq, U_scale, U_U]
  unfold window
  rw [replaceSum_radial]
  linarith only [subeigenvector hn (weight_bound x)]

/-- Existence at the original length, including both Fourier inequalities. -/
theorem seed_exists (hn : 409600000 ≤ n) : ∃ a : Word n → ℝ, Seed a := by
  let R : Word n → ℝ := U window
  have hr : Radial R := Radial.U (f := window) (fun x y h => by simp only [window, h])
  have hf (y : Word n) : 0 ≤ U R y := by rw [show R = U window from rfl, U_U]; exact coeff_nonneg _ _
  have he := energy_pos hn
  have hE : ∑ y, R y * R y = energy n := by
    unfold R
    rw [U_pair, U_U]
    simp only [energy, sq]
  let a (y : Word n) := (1 / energy n) * (R y * R y)
  refine ⟨a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    simp only [a, hr x y h]
  · intro x
    exact mul_nonneg (by positivity) (mul_self_nonneg _)
  · unfold a
    rw [← mul_sum, hE]
    field_simp
  · intro x
    unfold a
    rw [U_scale]
    exact mul_nonneg (by positivity) (U_mul_nonneg hf hf _)
  · intro x
    have h : (fun y => drop y * a y) = (fun y => (1 / energy n) * ((drop y * R y) * R y)) := by
      funext y
      unfold a
      ring
    rw [h, U_scale]
    exact mul_nonneg (by positivity) (U_mul_nonneg (drop_window hn) hf _)
  · rw [sum_U]
    unfold a R
    rw [U_at_zero]
    field_simp
    linarith only [origin_bound hn]

theorem Seed.mean {a : Word n → ℝ} (ha : Seed a) :
    ∑ y, (wt y : ℝ) * a y ≤ 31665 / 100000 * n := by
  have h := ha.tilted 0
  rw [U_at_zero, le_div_iff₀ (by positivity)] at h
  simp only [drop, sub_mul, sum_sub_distrib, ← mul_sum, ha.mass] at h
  linarith

end Copositive.Paper10.Tail
