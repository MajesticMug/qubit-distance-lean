import Copositive.Paper10.SelectionMonomials

/-!
# Uniform errors for the three polynomial test values

The accuracy requested of the analytic estimate may depend on the
coefficient sum of the chosen polynomial. Errors on the nonzero and zero
parities are both measured against the unshifted saddle amplitude.
-/

noncomputable section

namespace Copositive.Paper10.Selection

open Real Set Padding

variable {N r i b : ℕ} {A s t u d ρ ε V B : ℝ} {Q : Polynomial ℝ}

/-- One extra unit allows the same budget to control the constant monomial. -/
def budget (Q : Polynomial ℝ) : ℝ := 1 + ∑ j ∈ Q.support, |Q.coeff j|

theorem budget_ge (Q : Polynomial ℝ) : 1 ≤ budget Q :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem sum_bound (Q : Polynomial ℝ) (F : ℕ → ℝ) (hV : 0 ≤ V) (hB : 0 ≤ B)
    (hf : ∀ j ∈ Q.support, V * |F j| ≤ B) :
    V * |∑ j ∈ Q.support, Q.coeff j * F j| ≤ budget Q * B := by
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hV).trans ?_
  calc
    _ ≤ (∑ j ∈ Q.support, |Q.coeff j|) * B := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hf j hj) (abs_nonneg _)
    _ ≤ budget Q * B := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hB

theorem leading_zero (i b : ℕ) (t A s : ℝ) :
    leading i b 0 t A s = A * signal i b s := by
  rcases Nat.even_or_odd (i+b) with he | ho
  · have hz : (i+b) % 2 ≠ 1 := by rw [Nat.even_iff.mp he]; decide
    simp [leading, signal, he.neg_one_pow, hz]
  · simp only [leading, signal, if_pos (Nat.odd_iff.mp ho), ho.neg_one_pow,
      Nat.cast_zero, zero_mul, exp_zero]
    ring

private theorem sum_leading (Q : Polynomial ℝ) (i b : ℕ) (t A s : ℝ) :
    (∑ j ∈ Q.support, Q.coeff j * leading i b j t A s) =
      A * s ^ b * ((Q.eval (exp (sample t s)) -
        (-1 : ℝ) ^ (i+b) * Q.eval (exp (sample t (-s)))) / 2) := by
  simp only [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [leading, exp_nat_mul, exp_nat_mul]
  ring

private theorem parity_error (hA : 0 ≤ A) (hs : 0 ≤ s) (hs' : s ≤ 1)
    {a c : ℝ} (ha : |a - 1| ≤ ε) (hc : |c - 1| ≤ ε) :
    |A * s ^ b * ((a - (-1 : ℝ) ^ (i+b) * c) / 2) - A * signal i b s| ≤ A * ε := by
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  let q : ℝ := if (i+b) % 2 = 1 then 1 else 0
  have hq : |(a - (-1 : ℝ) ^ (i+b) * c) / 2 - q| ≤ ε := by
    rcases Nat.even_or_odd (i+b) with he | ho
    · simp only [q, he.neg_one_pow, Nat.even_iff.mp he, if_neg (by decide : (0 : ℕ) ≠ 1)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp only [q, ho.neg_one_pow, if_pos (Nat.odd_iff.mp ho)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he : signal i b s = s ^ b * q := by unfold signal q; split <;> simp
  rw [he, ← mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ A * s ^ b)]
  exact mul_le_mul (mul_le_of_le_one_right hA (pow_le_one₀ hs hs')) hq (abs_nonneg _) hA

variable {H : Word (N+r) → ℝ} {x : Word N} {y : Word r}

theorem first_error (hA : 0 ≤ A) (hs : 0 ≤ s) (hs' : s ≤ 1) (hε : 0 ≤ ε)
    (hQ : Fits Q u d ρ ε) (hp : sample t s ∈ Icc (-10) u) (hm : sample t (-s) ∈ Icc (1/2) 10)
    (h : ∀ j ∈ Q.support,
      |term H j (Fin.append x y) - leading (wt x) (wt y) j t A s| ≤ A * (ε / budget Q)) :
    |first Q H (Fin.append x y) - A * signal (wt x) (wt y) s| ≤ 2 * (A * ε) := by
  have hb : 0 < budget Q := zero_lt_one.trans_le (budget_ge _)
  have he := sum_bound Q (fun j => term H j (Fin.append x y) - leading (wt x) (wt y) j t A s)
    (V := 1) (B := A * (ε / budget Q)) zero_le_one (by positivity)
    (fun j hj => by simpa only [one_mul] using h j hj)
  simp only [one_mul, mul_sub, Finset.sum_sub_distrib, sum_leading] at he
  have hcoeff := parity_error (i := wt x) (b := wt y) hA hs hs'
    (hQ.left _ hp) (hQ.right _ hm)
  refine (abs_sub_le _ _ _).trans ((add_le_add he hcoeff).trans ?_)
  exact le_of_eq (by field_simp; ring)

theorem second_error (Q : Polynomial ℝ) (H : Word (N+r) → ℝ) (x : Word N) (y : Word r)
    (A s : ℝ) :
    |second Q H (Fin.append x y) - A * signal (wt x) (wt y) s| =
      |first Q H (Fin.append x y) - A * signal (wt x) (wt y) s| := by
  rw [second, Pi.neg_apply, T, wt_append]
  rcases Nat.even_or_odd (wt x + wt y) with he | ho
  · simp [signal, Nat.even_iff.mp he, he.neg_one_pow]
  · simp [ho.neg_one_pow]

theorem signal_le_one (i b : ℕ) (hs : 0 ≤ s) (hs' : s ≤ 1) : signal i b s ≤ 1 := by
  unfold signal
  split
  · exact pow_le_one₀ hs hs'
  · exact zero_le_one

theorem diagonal_error {a q H : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hq : |q - (-8)| ≤ ε) (h : |H - A * a| ≤ A * ε) :
    |q * H - (-8) * (A * a)| ≤ 10 * (A * ε) := by
  have hq' : |q| ≤ 9 := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp hq
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [show q * H - (-8) * (A * a) = q * (H - A * a) + (q - (-8)) * (A * a) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hA ha)]
  refine (add_le_add (mul_le_mul hq' h (abs_nonneg _) (by norm_num))
    (mul_le_mul hq (mul_le_of_le_one_right hA ha') (mul_nonneg hA ha) hε)).trans ?_
  exact le_of_eq (by ring)

end Copositive.Paper10.Selection
