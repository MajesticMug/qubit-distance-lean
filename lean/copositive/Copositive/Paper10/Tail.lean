import Copositive.Paper10.TailFill
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The far-tail test at original block length

For every n ≥ 409600000 the two multipliers are nonnegative, every
adverse weighted entry is bounded by n^16, and every desired weighted
entry is at least one from relative weight .3168 onwards. The same pair
works for every dimension L ≥ 2.
-/

noncomputable section

namespace Copositive.Paper10

open Filter Real

namespace Tail

variable {n : ℕ}

/-- The volume loss beats the required power of n already at the window cutoff.
Use 32 blocks of length ⌊n/32⌋ and apply Bernoulli's inequality on each. -/
theorem decay_bound (hn : 409600000 ≤ n) : (n : ℝ)^9 * decay^n ≤ 1 := by
  have hn' : 409600000 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  have hm : (n : ℝ) ≤ 32 * ((n / 32 : ℕ) : ℝ) + 32 := by
    exact_mod_cast (show n ≤ 32 * (n / 32) + 32 by omega)
  have h : (n : ℝ) / 320000 ≤ (1 + 1 / 9999 : ℝ)^(n / 32) := by
    refine le_trans ?_ (one_add_mul_le_pow (by norm_num) _)
    linarith
  have hN : (320000 : ℝ)^32 ≤ (n : ℝ)^23 := by
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hn' _)
  have hd : 0 < decay := by norm_num [decay]
  rw [← le_div_iff₀ (pow_pos hd _), one_div, ← inv_pow, show decay⁻¹ = 1 + 1 / 9999 by norm_num [decay]]
  calc
    (n : ℝ)^9 ≤ ((n : ℝ) / 320000)^32 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left hN (by positivity)).trans (by ring_nf; exact le_rfl)
    _ ≤ ((1 + 1 / 9999 : ℝ)^(n / 32))^32 := pow_le_pow_left₀ (by positivity) h _
    _ ≤ _ := by
      rw [← pow_mul, Nat.mul_comm]
      exact pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le _ _)

structure Test (f h : Word n → ℝ) : Prop where
  first : ∀ x, 0 ≤ f x
  second : ∀ x, 0 ≤ h x
  upper : ∀ x, layerSize n x * (U f x + J h x + f x) ≤ (n : ℝ)^16
  tail : ∀ x, tailThreshold * n ≤ wt x →
    1 ≤ layerSize n x * f x ∧ 1 ≤ layerSize n x * h x ∧ layerSize n x * (U f x + J h x + f x) ≤ -1

private theorem combine (hn : 100000 ≤ (n : ℝ)) {r f h : Word n → ℝ} (hr : Margin r)
    (hf : Fill f h) :
    Test (fun y => (n : ℝ)^3 * ((n : ℝ)^2 * r y + f y)) (fun y => (n : ℝ)^3 * h y) := by
  have h1 : 1 ≤ (n : ℝ) := by linarith
  have h3 : 1 ≤ (n : ℝ)^3 := one_le_pow₀ h1
  have hcost : 3 * (n : ℝ) + 8 ≤ (n : ℝ)^2 - 1 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun x => mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (sq_nonneg _) (hr.nonneg x)) (hf.first x))
  · exact fun x => mul_nonneg (by positivity) (hf.second x)
  · intro x
    rw [U_scale, U_add, U_scale, J_scale]
    have h5 : (n : ℝ)^5 ≤ (n : ℝ)^15 := pow_le_pow_right₀ h1 (by decide)
    have h16 : 2 * (n : ℝ)^15 ≤ (n : ℝ)^16 := by
      linarith only [mul_le_mul_of_nonneg_right (show 2 ≤ (n : ℝ) by linarith)
        (show 0 ≤ (n : ℝ)^15 by positivity)]
    have ht := mul_le_mul_of_nonneg_left (hr.upper x) (show 0 ≤ (n : ℝ)^5 by positivity)
    have hc := mul_le_mul_of_nonneg_left ((hf.upper x).trans hcost) (show 0 ≤ (n : ℝ)^3 by positivity)
    linarith only [ht, hc, h5, h16, h3]
  · intro x hx
    obtain ⟨hfx, hhx⟩ := hf.tail x hx
    refine ⟨?_, by linarith only [hhx], ?_⟩
    · have hv := mul_nonneg (layerSize_pos n x).le (hr.nonneg x)
      linarith only [hfx, mul_nonneg (show 0 ≤ (n : ℝ)^5 by positivity) hv]
    rw [U_scale, U_add, U_scale, J_scale]
    have ht := mul_le_mul_of_nonneg_left (hr.tail x hx) (show 0 ≤ (n : ℝ)^5 by positivity)
    have hc := mul_le_mul_of_nonneg_left ((hf.upper x).trans hcost) (show 0 ≤ (n : ℝ)^3 by positivity)
    linarith only [ht, hc, h3]

theorem test_exists (hn : 409600000 ≤ n) : ∃ f h : Word n → ℝ, Test f h := by
  have hn' : 100000 ≤ (n : ℝ) := by exact_mod_cast (show 100000 ≤ n by omega)
  obtain ⟨a, ha⟩ := seed_exists hn
  obtain ⟨b, hb⟩ := smooth_exists (by omega) ha
  obtain ⟨p, hp⟩ := high_exists (n := n) (by omega)
  obtain ⟨r, hr⟩ := margin_exists hn' (decay_bound hn) ha hb hp
  obtain ⟨f, h, hf⟩ := fill_exists hn' ha hb hp
  exact ⟨_, _, combine hn' hr hf⟩

variable {f h : Word n → ℝ} {L : ℕ}

theorem Test.cost (ht : Test f h) (hL : 2 ≤ L) (x : Word n) :
    layerSize n x * (U f x + J h x + f x / L) ≤ layerSize n x * (U f x + J h x + f x) := by
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_self (ht.first x) h1)) (layerSize_pos n x).le

theorem Test.hasTest (ht : Test f h) (hn : 0 < n) (hL : 2 ≤ L) : HasTest n L tailThreshold := by
  refine ⟨f, h, ht.first, ht.second, ?_⟩
  intro x hx
  have hneg := (ht.cost hL x).trans (ht.tail x ((le_div_iff₀ (by positivity)).mp hx)).2.2
  exact neg_of_mul_neg_right (lt_of_le_of_lt hneg (by norm_num)) (layerSize_pos n x).le

theorem Test.profile (ht : Test f h) (hn : 0 < n) (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η)
    (he : (n : ℝ)^16 ≤ exp (n * η)) : TailProfile (layerSize n) L η (f, h) := by
  have he' : exp ((n : ℝ) * (-η)) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr hη.le))
  intro x j
  have hx (hw : tailThreshold ≤ (wt x : ℝ) / n) := ht.tail x ((le_div_iff₀ (by positivity)).mp hw)
  have hp := neg_nonpos.mpr (exp_pos (n * η)).le
  have hf := mul_nonneg (layerSize_pos n x).le (ht.first x)
  have hh := mul_nonneg (layerSize_pos n x).le (ht.second x)
  cases j with
  | first => exact ⟨hp.trans hf, fun _ => hf, fun hw => he'.trans (hx hw).1⟩
  | second => exact ⟨hp.trans hh, fun _ => hh, fun hw => he'.trans (hx hw).2.1⟩
  | margin =>
    rw [mul_neg] at he'
    simp only [weightedEntry, mul_neg]
    exact ⟨neg_le_neg ((ht.cost hL x).trans ((ht.upper x).trans he)),
      fun hne => (hne rfl).elim, fun hw => he'.trans (le_neg.mpr ((ht.cost hL x).trans (hx hw).2.2))⟩

end Tail

/-- A single pair works at each length for all logical dimensions. -/
theorem tailProfiles : TailProfiles layerSize := by
  intro η hη
  have h := tendsto_pow_const_div_const_pow_of_one_lt 16 (one_lt_exp_iff.mpr hη)
  filter_upwards [eventually_ge_atTop 409600000, h.eventually_le_const (by norm_num : (0 : ℝ) < 1)]
    with n hn he
  have he' : (n : ℝ)^16 ≤ exp (n * η) := by
    rw [exp_nat_mul]
    simpa only [one_mul] using (div_le_iff₀ (pow_pos (exp_pos η) n)).mp he
  obtain ⟨f, g, ht⟩ := Tail.test_exists hn
  exact fun _ hL => ⟨(f, g), ht.profile (by omega) hL hη he'⟩

end Copositive.Paper10
