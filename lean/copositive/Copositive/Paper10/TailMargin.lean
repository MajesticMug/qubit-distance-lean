import Copositive.Paper10.TailHigh
import Copositive.Paper10.TailSmooth

/-!
# A common negative margin on the tail

The tilted seed handles the middle weights. A sum of product
probabilities supplies the negative term above three quarters. Its
Fourier cost is paid with the self-dual product. The same function
works for both regions and has nonnegative Fourier transform globally.
-/

noncomputable section

namespace Copositive.Paper10.Tail

open Finset

variable {n : ℕ} {a b p : Word n → ℝ}

structure Margin (f : Word n → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  upper : ∀ x, layerSize n x * (U f x + f x) ≤ (n : ℝ)^10
  tail : ∀ x, tailThreshold * n ≤ wt x → layerSize n x * (U f x + f x) ≤ -1

theorem Smooth.middle_bound (hn : 100000 ≤ (n : ℝ)) (hb : Smooth a b) (x : Word n)
    (hl : tailThreshold * n ≤ wt x) (hu : 4 * (wt x : ℝ) ≤ 3 * n) :
    1 ≤ (n : ℝ)^3 * (layerSize n x * b x) := by
  refine (hb.middle x hl hu).trans ?_
  have h : 100000 * (n : ℝ)^2 ≤ (n : ℝ)^3 := by
    linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg (n : ℝ))]
  exact mul_le_mul_of_nonneg_right h (mul_nonneg (layerSize_pos n x).le (hb.nonneg x))

theorem High.layer_bound (hn : 100000 ≤ (n : ℝ)) (hp : High p) (x : Word n)
    (hu : 3 * n ≤ 4 * (wt x : ℝ)) :
    3 ≤ (n : ℝ)^2 * (layerSize n x * p x) := by
  have h : 3 * (n + 1 : ℝ) ≤ (n : ℝ)^2 := by nlinarith
  linarith only [hp.lower x hu, mul_le_mul_of_nonneg_right h
    (mul_nonneg (layerSize_pos n x).le (hp.nonneg x))]

private def tilt (a b : Word n → ℝ) (x : Word n) : ℝ := 20000 * (drop x * a x) + (a x - b x)

private theorem tilt_positive (ha : Seed a) (hb : Smooth a b) (x : Word n) :
    0 ≤ U (tilt a b) x := by
  unfold tilt
  rw [U_add, U_scale, U_sub]
  exact add_nonneg (mul_nonneg (by norm_num) (ha.tilted _)) (sub_nonneg.mpr (hb.dominated _))

private theorem tilt_pointwise (hn : 100000 ≤ (n : ℝ)) (ha : Seed a) (hb : Smooth a b)
    (x : Word n) : tilt a b x ≤ (n : ℝ)^2 * a x := by
  have hx : 20000 * drop x + 1 ≤ (n : ℝ)^2 := by
    unfold drop
    nlinarith [Nat.cast_nonneg (α := ℝ) (wt x)]
  unfold tilt
  linarith only [hb.nonneg x, mul_le_mul_of_nonneg_right hx (ha.nonneg x)]

private theorem tilt_bound (hn : 100000 ≤ (n : ℝ)) (ha : Seed a) (hb : Smooth a b)
    (x : Word n) : layerSize n x * tilt a b x ≤ (n : ℝ)^2 := by
  have h := tilt_pointwise hn ha hb x
  refine (mul_le_mul_of_nonneg_left h (layerSize_pos n x).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (sq_nonneg _)
    ((layer_le_sum ha.radial ha.nonneg x).trans ha.mass.le)

private theorem tilt_tail (hn : 100000 ≤ (n : ℝ)) (ha : Seed a) (b : Word n → ℝ)
    (x : Word n) (hx : tailThreshold * n ≤ wt x) : tilt a b x ≤ -b x := by
  have h : 20000 * drop x + 1 ≤ 0 := by
    unfold drop
    unfold tailThreshold at hx
    linarith
  unfold tilt
  linarith only [mul_nonpos_of_nonpos_of_nonneg h (ha.nonneg x)]

private theorem transformed_tilt_bound (hn : 100000 ≤ (n : ℝ)) (ha : Seed a) (hb : Smooth a b)
    (x : Word n) : layerSize n x * U (tilt a b) x ≤ (n : ℝ)^2 * decay^n := by
  have hr : Radial (tilt a b) := by
    intro x y h
    simp only [tilt, drop, h, ha.radial x y h, hb.radial x y h]
  refine (layer_le_sum hr.U (tilt_positive ha hb) x).trans ?_
  have ht := tilt_pointwise hn ha hb 0
  rw [sum_U]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  rw [mul_left_comm, ← sum_U]
  exact mul_le_mul_of_nonneg_left ha.small (sq_nonneg _)

private def correction (p : Word n → ℝ) (x : Word n) : ℝ :=
  (n + 1 : ℝ) * product (1/2) x - p x

private theorem correction_transform (hp : High p) (x : Word n) :
    0 ≤ U (correction p) x ∧ U (correction p) x ≤ 2 * (n + 1 : ℝ) * product (1/2) x := by
  unfold correction
  rw [U_sub, U_scale, U_half]
  obtain ⟨hl, hu⟩ := abs_le.mp (hp.transform x)
  constructor <;> linarith

private def combined (a b p : Word n → ℝ) (x : Word n) : ℝ :=
  (n : ℝ)^7 * tilt a b x + (n : ℝ)^2 * correction p x

private theorem common_bound (hn : 100000 ≤ (n : ℝ)) (hd : (n : ℝ)^9 * decay^n ≤ 1)
    (ha : Seed a) (hb : Smooth a b) (hp : High p) (x : Word n) :
    layerSize n x * (combined a b p x + U (combined a b p) x) ≤
      (n : ℝ)^7 * (layerSize n x * tilt a b x) + 1 +
      3 * n^2 * (n + 1 : ℝ) * (layerSize n x * product (1/2) x) -
      n^2 * (layerSize n x * p x) := by
  have ht : (n : ℝ)^7 * (layerSize n x * U (tilt a b) x) ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left (transformed_tilt_bound hn ha hb x)
      (show 0 ≤ (n : ℝ)^7 by positivity), hd]
  have hc := mul_le_mul_of_nonneg_left (correction_transform hp x).2
    (show 0 ≤ (n : ℝ)^2 * layerSize n x from mul_nonneg (sq_nonneg _) (layerSize_pos n x).le)
  unfold combined
  rw [U_add, U_scale, U_scale]
  unfold correction at *
  linarith only [ht, hc]

private theorem payment_bound (hn : 100000 ≤ (n : ℝ)) :
    3 * (n : ℝ)^2 * (n + 1) + 2 ≤ (n : ℝ)^4 := by
  have h1 : 1 ≤ (n : ℝ) := by linarith
  have h2 : (n : ℝ)^2 ≤ (n : ℝ)^3 := pow_le_pow_right₀ h1 (by decide)
  have h3 : 1 ≤ (n : ℝ)^3 := one_le_pow₀ h1
  linarith only [h2, h3, mul_le_mul_of_nonneg_right hn (show 0 ≤ (n : ℝ)^3 by positivity)]

private theorem half_bound (x : Word n) :
    3 * (n : ℝ)^2 * (n + 1) * (layerSize n x * product (1/2) x) ≤ 3 * n^2 * (n + 1 : ℝ) :=
  mul_le_of_le_one_right (by positivity) (product_layer_le (by norm_num) (by norm_num) x)

private theorem high_payment (hn : 100000 ≤ (n : ℝ)) (hd : (n : ℝ)^9 * decay^n ≤ 1)
    (x : Word n) (hx : 3 * n ≤ 4 * (wt x : ℝ)) :
    3 * (n : ℝ)^2 * (n + 1) * (layerSize n x * product (1/2) x) ≤ 1 := by
  have h1 : 1 ≤ (n : ℝ) := by linarith
  have h : 3 * (n : ℝ)^2 * (n + 1) ≤ (n : ℝ)^9 := by
    linarith only [payment_bound hn, show (n : ℝ)^4 ≤ (n : ℝ)^9 from pow_le_pow_right₀ h1 (by decide)]
  refine le_trans ?_ hd
  exact mul_le_mul h (half_tail x hx) (mul_nonneg (layerSize_pos n x).le
    (product_nonneg (by norm_num) (by norm_num) _)) (by positivity)

theorem margin_exists (hn : 100000 ≤ (n : ℝ)) (hd : (n : ℝ)^9 * decay^n ≤ 1)
    (ha : Seed a) (hb : Smooth a b) (hp : High p) : ∃ f : Word n → ℝ, Margin f := by
  have h1 : 1 ≤ (n : ℝ) := by linarith
  have hp0 (x : Word n) : 0 ≤ (n : ℝ)^2 * (layerSize n x * p x) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (layerSize_pos n x).le (hp.nonneg x))
  refine ⟨U (combined a b p), ?_, ?_, ?_⟩
  · intro x
    unfold combined
    rw [U_add, U_scale, U_scale]
    exact add_nonneg (mul_nonneg (by positivity) (tilt_positive ha hb x))
      (mul_nonneg (by positivity) (correction_transform hp x).1)
  · intro x
    rw [U_U]
    refine (common_bound hn hd ha hb hp x).trans ?_
    have h4 : (n : ℝ)^4 ≤ (n : ℝ)^9 := pow_le_pow_right₀ h1 (by decide)
    have h9 : 100000 * (n : ℝ)^9 ≤ (n : ℝ)^10 := by
      linarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ (n : ℝ)^9 by positivity)]
    have ht := mul_le_mul_of_nonneg_left (tilt_bound hn ha hb x) (show 0 ≤ (n : ℝ)^7 by positivity)
    linarith only [h4, h9, ht, hp0 x, half_bound x, payment_bound hn, show 0 ≤ (n : ℝ)^9 by positivity]
  · intro x hx
    rw [U_U]
    refine (common_bound hn hd ha hb hp x).trans ?_
    have hv : 0 ≤ (n : ℝ)^7 * layerSize n x := mul_nonneg (by positivity) (layerSize_pos n x).le
    have ht := mul_le_mul_of_nonneg_left (tilt_tail hn ha b x hx) hv
    rcases le_total (4 * (wt x : ℝ)) (3 * n) with hm | hh
    · have hs := mul_le_mul_of_nonneg_left (hb.middle_bound hn x hx hm)
        (show 0 ≤ (n : ℝ)^4 by positivity)
      linarith only [ht, hs, hp0 x, half_bound x, payment_bound hn]
    · linarith only [ht, high_payment hn hd x hh, hp.layer_bound hn x hh, mul_nonneg hv (hb.nonneg x)]

end Copositive.Paper10.Tail
