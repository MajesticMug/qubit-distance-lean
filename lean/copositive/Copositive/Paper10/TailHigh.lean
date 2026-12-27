import Copositive.Paper10.TailProducts

/-!
# A common family covering the high-weight layers

We include one product for each candidate weight. Densities below 3/4
are clipped to 3/4, so there are exactly n+1 terms. Transform domination
then compares the sum to (n+1) times the self-dual product.
-/

noncomputable section

namespace Copositive.Paper10.Tail

open Finset

variable {n : ℕ}

structure High (p : Word n → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  upper : ∀ x, layerSize n x * p x ≤ n + 1
  lower : ∀ x, 3 * n ≤ 4 * (wt x : ℝ) → 1 ≤ (n + 1 : ℝ) * (layerSize n x * p x)
  transform : ∀ x, |U p x| ≤ (n + 1 : ℝ) * product (1/2) x
  shadow : ∀ x, layerSize n x * J p x ≤ n + 1

private theorem U_sum (f : ℕ → Word n → ℝ) (x : Word n) :
    U (fun y => ∑ i ∈ range (n+1), f i y) x = ∑ i ∈ range (n+1), U (f i) x := by
  unfold U
  simp only [mul_sum, ← sum_div]
  rw [sum_comm]

private theorem J_sum (f : ℕ → Word n → ℝ) (x : Word n) :
    J (fun y => ∑ i ∈ range (n+1), f i y) x = ∑ i ∈ range (n+1), J (f i) x := by
  have h : T (U (fun y => ∑ i ∈ range (n+1), f i y)) =
      (fun y => ∑ i ∈ range (n+1), T (U (f i)) y) := by
    funext y
    simp only [T, U_sum, mul_sum]
  simp only [J, h, U_sum]

theorem high_exists (hn : 0 < n) : ∃ p : Word n → ℝ, High p := by
  let d (i : ℕ) : ℝ := max (3/4) (i / (n : ℝ))
  have hl (i : ℕ) : 3/4 ≤ d i := le_max_left _ _
  have h0 (i : ℕ) : 0 ≤ d i := le_trans (by norm_num) (hl i)
  have hu (i : ℕ) (hi : i ∈ range (n+1)) : d i ≤ 1 := by
    have : (i : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hi))
    exact max_le (by norm_num) ((div_le_iff₀ (by positivity)).mpr (by linarith))
  let f (i : ℕ) : Word n → ℝ := product (d i)
  have hnon (x : Word n) (i : ℕ) (hi : i ∈ range (n+1)) : 0 ≤ f i x :=
    product_nonneg (h0 _) (hu _ hi) _
  have hc : (∑ _i ∈ range (n+1), (1 : ℝ)) = n + 1 := by simp
  refine ⟨fun x => ∑ i ∈ range (n+1), f i x, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x => sum_nonneg (hnon x)
  · intro x
    rw [mul_sum]
    exact (sum_le_sum (fun i hi => product_layer_le (h0 i) (hu i hi) x)).trans hc.le
  · intro x hx
    have hi : wt x ∈ range (n + 1) := mem_range.mpr (Nat.lt_succ_of_le (weight_bound x))
    have he : (n : ℝ) * d (wt x) = wt x := by
      have h : 3/4 ≤ wt x / (n : ℝ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      unfold d
      rw [max_eq_right h, mul_div_cancel₀ _ (by positivity)]
    refine (product_layer_mode (h0 _) (hu _ hi) x he).trans ?_
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (single_le_sum (hnon x) hi) (layerSize_pos _ _).le) (by positivity)
  · intro x
    rw [U_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact (sum_le_sum (fun i hi => U_product_bound (hl i) (hu i hi) x)).trans (by simp)
  · intro x
    rw [J_sum, mul_sum]
    refine le_trans (sum_le_sum ?_) hc.le
    intro i hi
    unfold f
    rw [J_product]
    exact product_layer_le (by linarith [hu i hi]) (by linarith [hl i]) x

end Copositive.Paper10.Tail
