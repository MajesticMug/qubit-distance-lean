import Copositive.Paper10.TailMargin

/-!
# Simultaneous positive lower bounds for both multipliers

Take h = b + p and f = h + Ub − T(Ub). The parity correction is
nonnegative and cancels the uncontrolled Jb term in Uf + Jh. This
works for the same smoothed seed and upper products as the margin test.
-/

noncomputable section

namespace Copositive.Paper10.Tail

open Finset

variable {n : ℕ} {a b p : Word n → ℝ}

structure Fill (f h : Word n → ℝ) : Prop where
  first : ∀ x, 0 ≤ f x
  second : ∀ x, 0 ≤ h x
  upper : ∀ x, layerSize n x * (U f x + J h x + f x) ≤ 3 * n + 8
  tail : ∀ x, tailThreshold * n ≤ wt x →
    1 ≤ (n : ℝ)^3 * (layerSize n x * f x) ∧ 1 ≤ (n : ℝ)^3 * (layerSize n x * h x)

theorem J_add (f g : Word n → ℝ) (x : Word n) :
    J (fun y => f y + g y) x = J f x + J g x := by
  have h : T (U (fun y => f y + g y)) = (fun y => T (U f) y + T (U g) y) := by
    funext y
    rw [T, U_add, T, T, mul_add]
  rw [J, h, U_add, J, J]

theorem J_scale (c : ℝ) (f : Word n → ℝ) (x : Word n) :
    J (fun y => c * f y) x = c * J f x := by
  have h : T (U (fun y => c * f y)) = (fun y => c * T (U f) y) := by
    funext y
    rw [T, U_scale, T, mul_left_comm]
  rw [J, h, U_scale, J]

private def first (b p : Word n → ℝ) (x : Word n) : ℝ :=
  (b x + p x) + (U b x - T (U b) x)

private theorem first_bounds (hb : Smooth a b) (p : Word n → ℝ) (x : Word n) :
    b x + p x ≤ first b p x ∧ first b p x ≤ b x + p x + 2 * U b x := by
  have h : |T (U b) x| = U b x := by simp [T, abs_mul, abs_pow, abs_of_nonneg (hb.fourier x)]
  obtain ⟨hl, hu⟩ := abs_le.mp h.le
  unfold first
  constructor <;> linarith

private theorem cancellation (b p : Word n → ℝ) (x : Word n) :
    U (first b p) x + J (fun y => b y + p y) x = U b x + U p x + b x + J p x := by
  unfold first
  rw [U_add, U_add, U_sub, U_U, J_add, J]
  ring

private theorem upper_bound (ha : Seed a) (hb : Smooth a b) (hp : High p) (x : Word n) :
    layerSize n x * (U (first b p) x + J (fun y => b y + p y) x + first b p x) ≤ 3 * n + 8 := by
  have hb' := (layer_le_sum hb.radial hb.nonneg x).trans hb.mass.le
  have hu : layerSize n x * U b x ≤ 1 := by
    refine (layer_le_sum hb.radial.U hb.fourier x).trans ?_
    refine (sum_le_sum (fun y _ => hb.dominated y)).trans (ha.small.trans ?_)
    exact pow_le_one₀ (by norm_num [decay]) (by norm_num [decay])
  have hp' : layerSize n x * U p x ≤ n + 1 := by
    refine (mul_le_mul_of_nonneg_left (abs_le.mp (hp.transform x)).2 (layerSize_pos n x).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (product_layer_le (by norm_num) (by norm_num) x)
  have hf := mul_le_mul_of_nonneg_left (first_bounds hb p x).2 (layerSize_pos n x).le
  rw [cancellation]
  linarith only [hb', hu, hp', hp.upper x, hp.shadow x, hf]

theorem fill_exists (hn : 100000 ≤ (n : ℝ)) (ha : Seed a) (hb : Smooth a b) (hp : High p) :
    ∃ f h : Word n → ℝ, Fill f h := by
  have hpos (x : Word n) := add_nonneg (hb.nonneg x) (hp.nonneg x)
  refine ⟨first b p, fun x => b x + p x, fun x => (hpos x).trans (first_bounds hb p x).1,
    hpos, upper_bound ha hb hp, ?_⟩
  intro x hx
  have hm : 1 ≤ (n : ℝ)^3 * (layerSize n x * (b x + p x)) := by
    rcases le_total (4 * (wt x : ℝ)) (3 * n) with hl | hu
    · refine (hb.middle_bound hn x hx hl).trans ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (hp.nonneg x)) (layerSize_pos n x).le) (by positivity)
    · have h : (n : ℝ)^2 ≤ (n : ℝ)^3 := pow_le_pow_right₀ (by linarith) (by decide)
      refine (show (1 : ℝ) ≤ 3 by norm_num).trans ((hp.layer_bound hn x hu).trans ?_)
      exact mul_le_mul h (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hb.nonneg x))
        (layerSize_pos n x).le) (mul_nonneg (layerSize_pos n x).le (hp.nonneg x)) (by positivity)
  exact ⟨hm.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (first_bounds hb p x).1 (layerSize_pos n x).le) (by positivity)), hm⟩

end Copositive.Paper10.Tail
