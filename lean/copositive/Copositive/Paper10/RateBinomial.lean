import Copositive.Paper10.TailProducts
import Mathlib.Analysis.Complex.Exponential

/-!
# Uniform binomial mass bounds without endpoint logarithms

Compare a mass at q to the mass at an interior reference p by applying
1 + z ≤ exp z to each factor. The same inequality gives a lower bound by
comparison with the mode and an upper bound using the midpoint as reference.
-/

noncomputable section

namespace Copositive.Paper10.Rate

open Real

variable {n i : ℕ} {p q x : ℝ}

def mass (n i : ℕ) (p : ℝ) := (n.choose i : ℝ) * p^i * (1-p)^(n-i)

theorem mass_nonneg (n i : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) : 0 ≤ mass n i p :=
  mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hp') _)

private lemma as_product (w : Word n) (p : ℝ) :
    mass n (wt w) p = layerSize n w * Tail.product p w := by
  unfold mass layerSize Tail.product
  rw [div_pow]
  field_simp

theorem mass_le_one (hi : i ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1) : mass n i p ≤ 1 := by
  obtain ⟨w, hw⟩ := Tail.layer_nonempty hi
  rw [← (Finset.mem_filter.mp hw).2, as_product]
  exact Tail.product_layer_le hp hp' w

theorem mode (hi : i ≤ n) (hx : 0 ≤ x) (hx' : x ≤ 1) (he : n * x = i) :
    1 ≤ (n + 1 : ℝ) * mass n i x := by
  obtain ⟨w, hw⟩ := Tail.layer_nonempty hi
  rw [← (Finset.mem_filter.mp hw).2, as_product]
  exact Tail.product_layer_mode hx hx' w (he.trans (congrArg Nat.cast (Finset.mem_filter.mp hw).2.symm))

private lemma power_le (i : ℕ) (hp : 0 < p) (hq : 0 ≤ q) :
    q ^ i ≤ p ^ i * exp (i * ((q-p)/p)) := by
  have hratio : q/p ≤ exp ((q-p)/p) := by
    refine le_trans ?_ (add_one_le_exp _)
    rw [sub_div, div_self hp.ne', sub_add_cancel]
  rw [exp_nat_mul, ← mul_pow, mul_comm p]
  exact pow_le_pow_left₀ hq ((div_le_iff₀ hp).mp hratio) _

/-- q can be either endpoint. Only the reference probability p must be interior. -/
theorem compare (hi : i ≤ n) (he : n * x = i)
    (hp : 0 < p) (hp' : p < 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    mass n i q ≤ mass n i p * exp (n * ((x-p) * (q-p) / (p * (1-p)))) := by
  have hp1 : 0 < 1-p := sub_pos.mpr hp'
  have hq1 : 0 ≤ 1-q := sub_nonneg.mpr hq'
  have h := mul_le_mul (power_le i hp hq) (power_le (n-i) hp1 hq1)
    (pow_nonneg hq1 _) (by positivity)
  have hr : (i : ℝ) * ((q-p)/p) + ↑(n-i) * (((1-q)-(1-p))/(1-p)) =
      n * ((x-p) * (q-p) / (p * (1-p))) := by
    rw [Nat.cast_sub hi, ← he]
    field_simp
    ring
  unfold mass
  rw [← hr, exp_add]
  rw [mul_assoc (n.choose i : ℝ)]
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (n.choose i))).trans_eq ?_
  ring

theorem mode_lower (hi : i ≤ n) (hx : 0 ≤ x) (hx' : x ≤ 1) (he : n * x = i)
    (hp : 0 < p) (hp' : p < 1) :
    exp (-(n * ((x-p)^2 / (p * (1-p))))) ≤ (n + 1 : ℝ) * mass n i p := by
  rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _), mul_assoc, sq]
  exact (mode hi hx hx' he).trans
    (mul_le_mul_of_nonneg_left (compare hi he hp hp' hx hx') (by positivity))

/-- The midpoint tilt gives a quadratic penalty valid at i=0 and i=n as well. -/
theorem gaussian_upper (hi : i ≤ n) (hx : 0 ≤ x) (hx' : x ≤ 1) (he : n * x = i)
    (hp : 0 < p) (hp' : p < 1) :
    mass n i p ≤ exp (-(n * (x-p)^2)) := by
  let q := (x+p)/2
  have hq : 0 < q := by unfold q; linarith
  have hq' : q < 1 := by unfold q; linarith
  have htilt : (x-q) * (p-q) / (q * (1-q)) ≤ -((x-p)^2) := by
    rw [div_le_iff₀ (mul_pos hq (sub_pos.mpr hq'))]
    have hs : (x-q) * (p-q) = -((x-p)^2)/4 := by unfold q; ring
    rw [hs]
    have hv : q * (1-q) ≤ 1/4 := by nlinarith [sq_nonneg (q - 1/2)]
    linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg (x-p))]
  refine (compare hi he hq hq' hp.le hp'.le).trans ?_
  refine (mul_le_of_le_one_left (exp_pos _).le (mass_le_one hi hq.le hq'.le)).trans ?_
  rw [exp_le_exp, ← mul_neg]
  exact mul_le_mul_of_nonneg_left htilt (Nat.cast_nonneg _)

theorem remote_upper {ε : ℝ} (hi : i ≤ n) (hx : 0 ≤ x) (hx' : x ≤ 1) (he : n * x = i)
    (hp : 0 < p) (hp' : p < 1) (hε : 0 ≤ ε) (hsep : ε ≤ |x-p|) :
    mass n i p ≤ exp (n * (-(ε^2))) := by
  refine (gaussian_upper hi hx hx' he hp hp').trans ?_
  rw [exp_le_exp, mul_neg, neg_le_neg_iff, ← sq_abs (x-p)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε hsep 2) (Nat.cast_nonneg _)

end Copositive.Paper10.Rate
