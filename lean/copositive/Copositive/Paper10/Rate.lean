import Copositive.Paper10.RateBinomial
import Copositive.Paper10.LocalProfiles
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Weighted scalar saddle estimates

The exponential part of the normalized scalar integral has an exact
factorization after multiplying by the unshifted layer volume. The two real
minimum comparisons are used separately, first at the critical radius to
get the lower bound and then at the moving radius to get the upper bound.
-/

noncomputable section

namespace Copositive.Paper10.Rate

open Real Local

variable {m n i : ℕ} {t r D E W x u K κ : ℝ}

/-- Here t is the modulus of the generating-function variable, before
taking its square root. D is the modulus of its generating factor. -/
def density (t : ℝ) := 3 * √t / (1 + 3 * √t)

def weight (t D : ℝ) := D * (1 + 3 * √t)^6 / t

/-- W denotes the normalizer at the critical radius. -/
def core (m i : ℕ) (t D W : ℝ) := (D / t / W)^m * (√t)^i

def phase (x t D : ℝ) := log D - (1 - 3*x) * log t

theorem density_pos (ht : 0 < t) : 0 < density t := by unfold density; positivity

theorem density_lt_one (t : ℝ) : density t < 1 := by
  unfold density
  rw [div_lt_one (by positivity : 0 < 1 + 3 * √t)]
  linarith

theorem core_pos (m i : ℕ) (ht : 0 < t) (hD : 0 < D) (hW : 0 < W) :
    0 < core m i t D W := by unfold core; positivity

theorem weight_pos (ht : 0 < t) (hD : 0 < D) : 0 < weight t D := by unfold weight; positivity

private lemma mass_identity (hi : i ≤ n) (t : ℝ) :
    mass n i (density t) * (1 + 3 * √t)^n = volume n i * (√t)^i := by
  let a := 1 + 3 * √t
  have ha : 0 < a := by unfold a; positivity
  have hd : density t * a = 3 * √t := div_mul_cancel₀ _ ha.ne'
  have hd' : (1 - density t) * a = 1 := by
    rw [sub_mul, hd, one_mul]
    unfold a
    ring
  calc
    _ = (n.choose i : ℝ) * (density t)^i * (1 - density t)^(n-i) * (a^i * a^(n-i)) := by
      rw [← pow_add, Nat.add_sub_of_le hi]
      rfl
    _ = (n.choose i : ℝ) * (density t * a)^i * ((1 - density t) * a)^(n-i) := by
      rw [mul_pow, mul_pow]
      ring
    _ = _ := by rw [hd, hd', one_pow, mul_pow, volume]; ring

theorem factorization (hlen : n = 6*m) (hi : i ≤ n) (t D W : ℝ) :
    volume n i * core m i t D W = mass n i (density t) * (weight t D / W)^m := by
  have hw : weight t D / W = (D / t / W) * (1 + 3 * √t)^6 := by
    simp only [weight, div_eq_mul_inv]
    ring
  rw [hw, mul_pow, ← pow_mul, ← hlen]
  rw [mul_left_comm (mass n i (density t)), mass_identity hi]
  unfold core
  ring

theorem core_exp (hlen : n = 6*m) (he : (n : ℝ) * x = i)
    (ht : 0 < t) (hD : 0 < D) (hW : 0 < W) :
    core m i t D W = exp (m * (phase x t D - log W)) := by
  rw [← exp_log (core_pos m i ht hD hW)]
  apply congrArg exp
  rw [core, log_mul (by positivity) (by positivity), log_pow, log_pow, log_sqrt ht.le,
    log_div (by positivity) hW.ne', log_div hD.ne' ht.ne', ← he, hlen, phase]
  push_cast
  ring

theorem core_upper (hlen : n = 6*m) (hi : i ≤ n) (he : (n : ℝ) * x = i)
    (ht : 0 < t) (hr : 0 < r) (hD : 0 < D) (hE : 0 < E)
    (hmin : phase x t D ≤ phase x r E) :
    volume n i * core m i t D (weight r E) ≤ 1 := by
  have hW := weight_pos hr hE
  have h : core m i t D (weight r E) ≤ core m i r E (weight r E) := by
    rw [core_exp hlen he ht hD hW, core_exp hlen he hr hE hW, exp_le_exp]
    exact mul_le_mul_of_nonneg_left (sub_le_sub hmin le_rfl) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left h (by unfold volume; positivity : 0 ≤ volume n i)).trans ?_
  rw [factorization hlen hi, div_self hW.ne', one_pow, mul_one]
  exact mass_le_one hi (density_pos hr).le (density_lt_one _).le

private lemma penalty {p : ℝ} (hκ : 0 < κ) (hv : κ ≤ p * (1-p))
    (hclose : |x-p| ≤ K * |x-u|) :
    (x-p)^2 / (p * (1-p)) ≤ K^2 / κ * (x-u)^2 := by
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hclose 2
  rw [sq_abs, mul_pow, sq_abs] at hsq
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_left (sq_nonneg _) hκ hv).trans
    (div_le_div_of_nonneg_right hsq hκ.le)

/-- Any common Lipschitz constant K and variance lower bound κ give
the same quadratic rate constant throughout the parameter family. -/
theorem core_lower (hlen : n = 6*m) (hi : i ≤ n) (he : (n : ℝ) * x = i)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (ht : 0 < t) (hW : 0 < W) (hmin : W ≤ weight t D)
    (hκ : 0 < κ) (hv : κ ≤ density t * (1 - density t))
    (hclose : |x - density t| ≤ K * |x-u|) :
    exp (n * (-(K^2 / κ * (x-u)^2))) ≤ (n + 1 : ℝ) * (volume n i * core m i t D W) := by
  have hp := density_pos ht
  have hp' := density_lt_one t
  have h := mode_lower hi hx hx' he hp hp'
  rw [factorization hlen hi]
  have hw := one_le_pow₀ ((one_le_div hW).mpr hmin) (n := m)
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (mass_nonneg n i hp.le hp'.le) hw) (by positivity)))
  rw [exp_le_exp, mul_neg, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (penalty hκ hv hclose) (Nat.cast_nonneg _)

/-- A single upper bound keeps both the angular weight gap and the
separation from the binomial mode. -/
theorem core_tail (hlen : n = 6*m) (hi : i ≤ n) (he : (n : ℝ) * x = i)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (ht : 0 < t) (hD : 0 < D) (hW : 0 < W) :
    volume n i * core m i t D W ≤
      exp (n * (log (weight t D / W) / 6 - (x - density t)^2)) := by
  rw [factorization hlen hi]
  have hpow : (weight t D / W)^m = exp (m * log (weight t D / W)) := by
    rw [exp_nat_mul, exp_log (div_pos (weight_pos ht hD) hW)]
  rw [hpow]
  refine (mul_le_mul_of_nonneg_right (gaussian_upper hi hx hx' he (density_pos ht)
    (density_lt_one _)) (exp_pos _).le).trans_eq ?_
  rw [← exp_add, hlen]
  push_cast
  congr 1
  ring

end Copositive.Paper10.Rate
