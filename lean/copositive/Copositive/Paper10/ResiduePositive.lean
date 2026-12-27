import Copositive.Paper10.Residue

/-!
# Positive test of short support

At constant multiplier the odd-layer coefficients obey a finite Pascal
recursion. Cauchy's formula gives the diagonal value one and zeros above it.
This proves positivity on the full odd support without asymptotics.
-/

noncomputable section

namespace Copositive.Paper10

open Complex Metric

namespace Residue

private def term (m p k : ℕ) (t : ℂ) : ℂ :=
  t ^ k / (t ^ (m + 1) * (1 - t) ^ p)

private def coeff (r : ℝ) (m p k : ℕ) : ℝ :=
  ((2 * Real.pi * I)⁻¹ * ∮ t in C(0, r), term m p k t).re

variable {r : ℝ} {m p k : ℕ}

private lemma off_one (hr1 : r < 1) {t : ℂ} (ht : t ∈ closedBall (0 : ℂ) r) : 1 - t ≠ 0 := by
  intro h
  rw [mem_closedBall_zero_iff, ← sub_eq_zero.mp h, norm_one] at ht
  exact hr1.not_ge ht

private lemma off_zero (hr : 0 < r) {t : ℂ} (ht : t ∈ sphere (0 : ℂ) r) : t ≠ 0 := by
  rw [mem_sphere_zero_iff_norm] at ht
  exact norm_pos_iff.mp (ht ▸ hr)

private lemma term_integrable (hr : 0 < r) (hr1 : r < 1) (m p k : ℕ) :
    CircleIntegrable (term m p k) 0 r := by
  apply ContinuousOn.circleIntegrable hr.le
  intro t ht
  have h0 := off_zero hr ht
  have h1 := off_one hr1 (sphere_subset_closedBall ht)
  apply ContinuousAt.continuousWithinAt
  unfold term
  exact ContinuousAt.div (by fun_prop) (by fun_prop)
    (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))

private lemma coeff_step (hr : 0 < r) (hr1 : r < 1) (m p k : ℕ) :
    coeff r m (p + 1) k = coeff r m (p + 1) (k + 1) + coeff r m p k := by
  have h : (∮ t in C(0, r), term m (p + 1) k t) =
      ∮ t in C(0, r), term m (p + 1) (k + 1) t + term m p k t := by
    apply circleIntegral.integral_congr hr.le
    intro t ht
    have h0 := off_zero hr ht
    have h1 := off_one hr1 (sphere_subset_closedBall ht)
    dsimp only [term]
    rw [pow_succ (1 - t), pow_succ t k]
    field_simp
    ring
  unfold coeff
  rw [h, circleIntegral.integral_add (term_integrable hr hr1 _ _ _) (term_integrable hr hr1 _ _ _),
    mul_add, Complex.add_re]

private lemma coeff_no_pole (hr : 0 < r) (hk : k < m) : coeff r m 0 k = 0 := by
  have h : (∮ t in C(0, r), term m 0 k t) = 0 := by
    refine Eq.trans (circleIntegral.integral_congr hr.le ?_)
      (circleIntegral.integral_sub_zpow_of_ne (n := (k : ℤ) - ↑(m + 1)) (by omega) 0 0 r)
    intro t ht
    dsimp only [term]
    rw [sub_zero, zpow_natCast_sub_natCast₀ (off_zero hr ht), pow_zero, mul_one]
  rw [coeff, h, mul_zero, zero_re]

private lemma coeff_top (hr : 0 < r) (hr1 : r < 1) (p : ℕ) (hk : m ≤ k) :
    coeff r m p k = if k = m then 1 else 0 := by
  let f (t : ℂ) := t ^ (k - m) / (1 - t) ^ p
  have hdiff : DifferentiableOn ℂ f (closedBall 0 r) := by
    intro t ht
    apply DifferentiableAt.differentiableWithinAt
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) (pow_ne_zero _ (off_one hr1 ht))
  have h : (∮ t in C(0, r), term m p k t) = ∮ t in C(0, r), (t - 0)⁻¹ • f t := by
    apply circleIntegral.integral_congr hr.le
    intro t ht
    have h0 := off_zero hr ht
    have h1 := off_one hr1 (sphere_subset_closedBall ht)
    dsimp only [term, f]
    rw [sub_zero, smul_eq_mul, pow_sub₀ _ h0 hk, pow_succ]
    field_simp
  have hc := (hdiff.mono closure_ball_subset_closedBall).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
    (mem_ball_self hr)
  rw [coeff, h, ← smul_eq_mul, hc]
  by_cases he : k = m
  · simp [f, he]
  · simp [f, he, Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hk (Ne.symm he))]

private theorem coeff_pos (hr : 0 < r) (hr1 : r < 1) (m p k : ℕ) (hp : 0 < p) (hk : k ≤ m) :
    0 < coeff r m p k := by
  by_cases he : k = m
  · rw [coeff_top hr hr1 p (by omega), if_pos he]
    exact zero_lt_one
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [coeff_step hr hr1]
  refine add_pos_of_pos_of_nonneg (coeff_pos hr hr1 m (l + 1) (k + 1) hp (by omega)) ?_
  by_cases hl : l = 0
  · rw [hl, coeff_no_pole hr (by omega)]
  · exact (coeff_pos hr hr1 m l k (by omega) hk).le
termination_by p + (m - k)
decreasing_by all_goals omega

private lemma coeff_vanish (hr : 0 < r) (hr1 : r < 1) (p : ℕ) (hk : m < k) :
    coeff r m p k = 0 := by
  rw [coeff_top hr hr1 p hk.le, if_neg hk.ne']

private lemma coeff_nonneg (hr : 0 < r) (hr1 : r < 1) (hp : 0 < p) (k : ℕ) :
    0 ≤ coeff r m p k := by
  rcases le_or_gt k m with hk | hk
  · exact (coeff_pos hr hr1 m p k hp hk).le
  · rw [coeff_vanish hr hr1 p hk]

private lemma expand_layer (hr : 0 < r) (hr1 : r < 1) (m j : ℕ) :
    residueLayer m (fun _ => 1) r (2 * j + 1) =
      coeff r m (2 * (m + 1)) j + 6 * coeff r m (2 * (m + 1)) (j + 1) +
        9 * coeff r m (2 * (m + 1)) (j + 2) := by
  let p := 2 * (m + 1)
  have hexp (t : ℂ) : (1 + 3 * t) ^ 2 / (t * (1 - t) ^ 2) ^ (m + 1) * 1 * t ^ j =
      term m p j t + 6 * term m p (j + 1) t + 9 * term m p (j + 2) t := by
    unfold term p
    rw [mul_pow t, ← pow_mul]
    ring
  have hj := term_integrable hr hr1 m p j
  have hj1 : CircleIntegrable (fun t => 6 * term m p (j + 1) t) 0 r :=
    (term_integrable hr hr1 m p (j + 1)).const_smul (a := (6 : ℂ))
  have hj2 : CircleIntegrable (fun t => 9 * term m p (j + 2) t) 0 r :=
    (term_integrable hr hr1 m p (j + 2)).const_smul (a := (9 : ℂ))
  rw [residueLayer_odd]
  simp_rw [hexp]
  rw [circleIntegral.integral_add (hj.fun_add hj1) hj2, circleIntegral.integral_add hj hj1,
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul]
  unfold coeff
  dsimp only [p]
  simp only [mul_add, add_re]
  rw [mul_left_comm _ (6 : ℂ), mul_left_comm _ (9 : ℂ)]
  norm_num [Complex.mul_re]

theorem constant_pos (hr : 0 < r) (hr1 : r < 1) {j : ℕ} (hj : j ≤ m) :
    0 < residueLayer m (fun _ => 1) r (2 * j + 1) := by
  rw [expand_layer hr hr1]
  have hp : 0 < 2 * (m + 1) := by omega
  have h := coeff_nonneg (m := m) hr hr1 hp
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (coeff_pos hr hr1 m _ j hp hj) (mul_nonneg (by norm_num) (h _)))
    (mul_nonneg (by norm_num) (h _))

theorem constant_vanish (hr : 0 < r) (hr1 : r < 1) (hk : 2 * m + 1 < k) :
    residueLayer m (fun _ => 1) r k = 0 := by
  rcases Nat.even_or_odd k with he | ⟨j, rfl⟩
  · exact residueLayer_even _ _ _ he
  · rw [expand_layer hr hr1, coeff_vanish hr hr1 _ (by omega), coeff_vanish hr hr1 _ (by omega),
      coeff_vanish hr hr1 _ (by omega)]
    ring

theorem constant_nonneg (hr : 0 < r) (hr1 : r < 1) (m k : ℕ) :
    0 ≤ residueLayer m (fun _ => 1) r k := by
  by_cases hk : 2 * m + 1 < k
  · rw [constant_vanish hr hr1 hk]
  rcases Nat.even_or_odd k with he | ⟨j, rfl⟩
  · rw [residueLayer_even _ _ _ he]
  · exact (constant_pos hr hr1 (by omega)).le

end Residue

/-- An undeformed positive test supported on odd layers up to `2 m + 1`. -/
theorem exists_short_H (m : ℕ) : ∃ H : Word (6 * m) → ℝ,
    H = U H + J H ∧ (∀ x, 0 ≤ H x) ∧ (∀ x, wt x = 1 → 0 < H x) ∧
      (∀ x, 2 * m + 1 < wt x → H x = 0) := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  let E : ℂ → ℂ := fun _ => 1
  refine ⟨residueH m E (1 / 2),
    (residueH_identity m E (differentiable_const _) _ hr hr1).symm, ?_, ?_, ?_⟩
  · intro x
    rw [residueH]
    exact Residue.constant_nonneg hr hr1 m (wt x)
  · intro x hx
    rw [residueH, hx]
    exact Residue.constant_pos hr hr1 (j := 0) (Nat.zero_le m)
  · intro x hx
    rw [residueH]
    exact Residue.constant_vanish hr hr1 hx

end Copositive.Paper10
