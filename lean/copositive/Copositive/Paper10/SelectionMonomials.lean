import Copositive.Paper10.LocalProfiles
import Copositive.Paper10.MultiplierProduct
import Copositive.Paper10.SelectionPolynomial

/-!
# From exponential multipliers to a polynomial test

The j-th monomial acts on a word of weight i by exp(j i/n).
Only the ordinary conjugated multipliers need estimates. Their reflected
partners differ by a sign and the zeroth monomial recovers H.
-/

noncomputable section

namespace Copositive.Paper10.Selection

open Real Set Filter Padding Local Multiplier

variable {n N r : ℕ} {H : Word n → ℝ}

def term (H : Word n → ℝ) (j : ℕ) : Word n → ℝ := ordinary (exp (j / (n : ℝ))) H

/-- The predicted value of a single exponential multiplier on an appended word.
Both samples use the original center t = i/n, even for a nonempty suffix. -/
def leading (i b j : ℕ) (t A s : ℝ) : ℝ :=
  A * s ^ b * ((exp (j * sample t s) - (-1 : ℝ) ^ (i+b) * exp (j * sample t (-s))) / 2)

/-- Uniform estimates for finitely many monomials, including the constant one.
The amplitude and the saddle location are shared by all shifts and exponents.
The exponential tail rate is fixed before the choice of the polynomial. -/
def MonomialBounds (N r : ℕ) (H : Word (N+r) → ℝ) (u d ρ σ C s₀ P ε : ℝ)
    (S : Finset ℕ) : Prop :=
  T H = -H ∧ U H + J H = H ∧ ∀ x : Word N,
    let t := (wt x : ℝ) / ↑(N+r)
    let V := volume (N+r) (wt x)
    (t ≤ u + ρ → ∃ A s : ℝ, 0 ≤ A ∧ s₀ ≤ s ∧ s ≤ 1 ∧
      sample t s ∈ Icc (-10) u ∧ sample t (-s) ∈ Icc (1/2) 10 ∧
      V * A ≤ P ∧ (u + d ≤ t → exp (↑(N+r) * (-(C * (t - u)^2))) ≤ P * (V * A)) ∧
      ∀ y : Word r, ∀ j ∈ S,
        |term H j (Fin.append x y) - leading (wt x) (wt y) j t A s| ≤ A * ε) ∧
    (u + ρ < t → ∀ y : Word r, ∀ j ∈ S,
      V * |term H j (Fin.append x y)| ≤ P * exp (↑(N+r) * (-σ)))

/-- All rates and the geometry of the local intervals are independent of the
accuracy ε. The polynomial losses and the threshold length need not be. -/
def MonomialProfiles : Prop :=
  ∃ b ρ σ C : ℝ, tailThreshold < b ∧ b + ρ < 1/2 ∧ 0 < ρ ∧ 0 < σ ∧ 0 < C ∧
    ∀ u ∈ Icc delta b, ∀ d ∈ Ioo (0 : ℝ) ρ,
      ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ∀ S : Finset ℕ, 0 ∈ S →
        ∃ B : ℝ, 0 < B ∧ ∃ k : ℕ, ∀ᶠ N : ℕ in atTop,
          ∃ H : Word (N + extra N) → ℝ,
            MonomialBounds N (extra N) H u d ρ σ C s₀ (B * (↑(N + extra N) : ℝ)^k) ε S

def combine (Q : Polynomial ℝ) (F : ℕ → Word n → ℝ) (z : Word n) : ℝ :=
  ∑ j ∈ Q.support, Q.coeff j * F j z

def first (Q : Polynomial ℝ) (H : Word n → ℝ) : Word n → ℝ := combine Q (term H)

def second (Q : Polynomial ℝ) (H : Word n → ℝ) : Word n → ℝ := -T (first Q H)

theorem term_zero (H : Word n → ℝ) : term H 0 = H := by
  have h : diagonal 1 (U H) = U H := by funext z; simp [Multiplier.diagonal]
  simp only [term, ordinary, Nat.cast_zero, zero_div, exp_zero, h, U_U]

private theorem U_combine (Q : Polynomial ℝ) (F : ℕ → Word n → ℝ) :
    U (combine Q F) = combine Q (fun j => U (F j)) := by
  funext x
  simp only [U, combine, Finset.mul_sum, ← mul_div_assoc, ← Finset.sum_div]
  rw [Finset.sum_comm]
  apply congrArg (· / (2 : ℝ) ^ n)
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem T_combine (Q : Polynomial ℝ) (F : ℕ → Word n → ℝ) :
    T (combine Q F) = combine Q (fun j => T (F j)) := by
  funext x
  simp only [T, combine, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem J_combine (Q : Polynomial ℝ) (F : ℕ → Word n → ℝ) :
    J (combine Q F) = combine Q (fun j => J (F j)) := by
  rw [J, U_combine, T_combine, U_combine]
  rfl

theorem second_abs (Q : Polynomial ℝ) (H : Word n → ℝ) (z : Word n) :
    |second Q H z| = |first Q H z| := by
  simp [second, T, abs_mul]

/-- The same coefficients give the exact prescribed diagonal multiplier. -/
theorem dual_eval (hn : Even n) (ho : T H = -H) (hH : U H + J H = H)
    (Q : Polynomial ℝ) (z : Word n) :
    (U (first Q H) + J (second Q H)) z = Q.eval (exp (wt z / (n : ℝ))) * H z := by
  have he : second Q H = combine Q (fun j => shadow (exp (j / (n : ℝ))) H) := by
    rw [second, first, T_combine]
    funext x
    simp [term, combine, shadow, Finset.sum_neg_distrib]
  rw [he, first, U_combine, J_combine, Pi.add_apply, combine, combine, ← Finset.sum_add_distrib,
    Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_add, term, ← Pi.add_apply, Multiplier.dual hn H ho hH, Multiplier.diagonal, mul_assoc,
    ← exp_nat_mul, ← exp_nat_mul]
  rw [show (wt z : ℝ) * (j / (n : ℝ)) = j * (wt z / (n : ℝ)) by ring]

end Copositive.Paper10.Selection
