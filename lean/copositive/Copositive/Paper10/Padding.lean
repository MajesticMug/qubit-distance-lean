import Copositive.Paper10.Transforms
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Padding the dual test

The appended word belongs only to the test. Contract over its letters
to obtain functions on words of the original length. Tensor factorization
moves each reflection through this contraction, changing the extra weights.
-/

noncomputable section

namespace Copositive.Paper10.Padding

variable {N r : ℕ}

/-- The distance to the next strictly larger multiple of six. -/
def extra (N : ℕ) : ℕ := 6 - N % 6

theorem extra_bounds (N : ℕ) : 1 ≤ extra N ∧ extra N ≤ 6 := by
  unfold extra
  omega

theorem padded_length (N : ℕ) : N + extra N = 6 * (N / 6 + 1) := by
  unfold extra
  omega

theorem wt_append (x : Word N) (u : Word r) :
    wt (Fin.append x u) = wt x + wt u := by
  have h {n : ℕ} (y : Word n) : wt y = ∑ i, if y i ≠ 0 then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [wt]
  rw [h, h, h, Fin.sum_univ_add]
  simp

theorem chi_append (x y : Word N) (u v : Word r) :
    chi (Fin.append x u) (Fin.append y v) = chi x y * chi u v := by
  unfold chi
  rw [Fin.prod_univ_add]
  simp

def contract (w : Word r → ℝ) (f : Word (N + r) → ℝ) (x : Word N) : ℝ :=
  ∑ u, w u * f (Fin.append x u)

private theorem U_append (f : Word (N + r) → ℝ) (x : Word N) (u : Word r) :
    U f (Fin.append x u) =
      (∑ y, chi x y * U (fun v => f (Fin.append y v)) u) / 2 ^ N := by
  rw [U, ← (Fin.appendEquiv (α := Fin 4) N r).sum_comp, Fintype.sum_prod_type]
  have app (y : Word N) (v : Word r) : Fin.appendEquiv N r (y, v) = Fin.append y v := rfl
  simp only [app, chi_append, U, ← mul_div_assoc, Finset.mul_sum,
    ← Finset.sum_div, mul_assoc, pow_add, div_mul_eq_div_div, div_right_comm _ (2 ^ N : ℝ)]

theorem contract_U (w : Word r → ℝ) (f : Word (N + r) → ℝ) :
    contract w (U f) = U (contract (U w) f) := by
  funext x
  rw [U]
  simp only [contract, U_append, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]
  apply congrArg (· / (2 : ℝ) ^ N)
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.mul_sum, U_pair]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem contract_T (w : Word r → ℝ) (f : Word (N + r) → ℝ) :
    contract w (T f) = T (contract (T w) f) := by
  funext x
  simp only [contract, T, wt_append, pow_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem contract_J (w : Word r → ℝ) (f : Word (N + r) → ℝ) :
    contract w (J f) = J (contract (J w) f) := by
  rw [J, contract_U, contract_T, contract_U]
  rfl

/-- Exact padded dual identity for arbitrary functions, before any restriction to weights. -/
theorem dual_contract (w : Word r → ℝ) (f h : Word (N + r) → ℝ) :
    U (contract (U w) f) + J (contract (J w) h) = contract w (U f + J h) := by
  rw [← contract_U, ← contract_J]
  funext x
  simp only [Pi.add_apply, contract, mul_add, Finset.sum_add_distrib]

/-- Equation (2) with per-word pairings. -/
theorem pairing (z : Word N → ℝ) (w : Word r → ℝ) (f h : Word (N + r) → ℝ) (L : ℕ) :
    (∑ x, z x * (contract w (U f + J h) x + contract (U w) f x / L)) =
      (∑ x, (U z x + z x / L) * contract (U w) f x) +
      ∑ x, J z x * contract (J w) h x := by
  rw [← dual_contract]
  simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib, U_pair, J_pair,
    div_mul_eq_mul_div, ← mul_div_assoc]
  ring

/-! ## The three weights on the extra coordinates -/

private def productWeight (r : ℕ) (a : Fin 4 → ℝ) (u : Word r) : ℝ :=
  ∏ i, a (u i)

private def fourier (a : Fin 4 → ℝ) (j : Fin 4) : ℝ :=
  (∑ k, sign j k * a k) / 2

private def twist (a : Fin 4 → ℝ) (j : Fin 4) : ℝ :=
  (if j ≠ 0 then -1 else 1) * a j

private theorem U_product (r : ℕ) (a : Fin 4 → ℝ) :
    U (productWeight r a) = productWeight r (fourier a) := by
  funext u
  simp only [U, chi, productWeight, fourier, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [Fintype.prod_sum (κ := fun _ => Fin 4)]
  simp only [Finset.prod_mul_distrib]

private theorem T_product (r : ℕ) (a : Fin 4 → ℝ) :
    T (productWeight r a) = productWeight r (twist a) := by
  funext u
  simp only [T, wt, productWeight, twist, Finset.prod_mul_distrib, ← Finset.prod_filter,
    Finset.prod_const]

private theorem sum_product (r : ℕ) (a : Fin 4 → ℝ) :
    (∑ u, productWeight r a u) = (∑ i, a i) ^ r := by
  exact (Fintype.sum_pow a r).symm

private def base (i : Fin 4) : ℝ := if i = 0 then 9 / 20 else 11 / 60
private def reflected (i : Fin 4) : ℝ := if i = 0 then 1 / 2 else 2 / 15
private def shadow (i : Fin 4) : ℝ := if i = 0 then 1 / 20 else 19 / 60

/-- The nonzero mass 11/20 is distributed uniformly across the three nonzero letters. -/
def p (r : ℕ) : Word r → ℝ := productWeight r base

private theorem Up (r : ℕ) : U (p r) = productWeight r reflected := by
  have h : fourier base = reflected := by
    funext i
    fin_cases i <;> norm_num +decide [fourier, Fin.sum_univ_four, sign, base, reflected]
  rw [p, U_product, h]

private theorem Jp (r : ℕ) : J (p r) = productWeight r shadow := by
  have h : fourier (twist reflected) = shadow := by
    funext i
    fin_cases i <;> norm_num +decide [fourier, Fin.sum_univ_four, sign, twist, reflected, shadow]
  rw [J, Up, T_product, U_product, h]

theorem sum_p (r : ℕ) : ∑ u, p r u = 1 := by
  rw [p, sum_product]
  norm_num +decide [Fin.sum_univ_four, base]

theorem sum_Up (r : ℕ) : ∑ u, U (p r) u ≤ 1 := by
  rw [Up, sum_product]
  exact pow_le_one₀ (by norm_num +decide [Fin.sum_univ_four, reflected])
    (by norm_num +decide [Fin.sum_univ_four, reflected])

theorem sum_Jp (r : ℕ) : ∑ u, J (p r) u = 1 := by
  rw [Jp, sum_product]
  norm_num +decide [Fin.sum_univ_four, shadow]

private theorem product_lower (a : Fin 4 → ℝ) (h : ∀ i, 1 / 20 ≤ a i) (u : Word r) :
    (1 / 20 : ℝ) ^ r ≤ productWeight r a u := by
  rw [← Fin.prod_const]
  exact Finset.prod_le_prod (fun _ _ => by norm_num) (fun _ _ => h _)

theorem p_lower (u : Word r) : (1 / 20 : ℝ) ^ r ≤ p r u := by
  exact product_lower base (fun i => by unfold base; split <;> norm_num) u

theorem Up_lower (u : Word r) : (1 / 20 : ℝ) ^ r ≤ U (p r) u := by
  rw [Up]
  exact product_lower reflected (fun i => by unfold reflected; split <;> norm_num) u

theorem Jp_lower (u : Word r) : (1 / 20 : ℝ) ^ r ≤ J (p r) u := by
  rw [Jp]
  exact product_lower shadow (fun i => by unfold shadow; split <;> norm_num) u

theorem p_pos (u : Word r) : 0 < p r u := lt_of_lt_of_le (by positivity) (p_lower u)

theorem Up_pos (u : Word r) : 0 < U (p r) u := lt_of_lt_of_le (by positivity) (Up_lower u)

theorem Jp_pos (u : Word r) : 0 < J (p r) u := lt_of_lt_of_le (by positivity) (Jp_lower u)

theorem Up_le (hr : r ≤ 6) (u : Word r) : U (p r) u ≤ 4 * p r u := by
  calc
    U (p r) u ≤ ∏ k, (10 / 9) * base (u k) := by
      rw [Up]
      apply Finset.prod_le_prod
      · intro k _
        unfold reflected
        split <;> norm_num
      · intro k _
        unfold reflected base
        split <;> norm_num
    _ = (10 / 9) ^ r * p r u := by rw [Finset.prod_mul_distrib, Fin.prod_const]; rfl
    _ ≤ 4 * p r u := by
      apply mul_le_mul_of_nonneg_right _ (p_pos _).le
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10 / 9) hr).trans (by norm_num)

end Copositive.Paper10.Padding
