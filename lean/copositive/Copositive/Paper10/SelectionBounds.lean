import Copositive.Paper10.SelectionError

/-!
# Passing the estimates through one fixed polynomial

The two transformed rows have equal absolute values. Only the ordinary
monomials need saddle and tail estimates. On the negative window the shift
changes the argument of the polynomial by at most 6/n. We allow for this
at the selection stage by enlarging the middle interval on the right.
-/

noncomputable section

namespace Copositive.Paper10.Selection

open Real Set Padding Local

variable {n N r : ℕ} {u d ρ σ C s₀ P ε ξ A B K V : ℝ} {Q : Polynomial ℝ}

private theorem shifted_fraction (hr : r ≤ 6) (x : Word N) (y : Word r) :
    (wt x : ℝ) / ↑(N+r) ≤ (wt (Fin.append x y) : ℝ) / ↑(N+r) ∧
    (wt (Fin.append x y) : ℝ) / ↑(N+r) ≤ (wt x : ℝ) / ↑(N+r) + 6 / ↑(N+r) := by
  have hw : (wt y : ℝ) ≤ 6 := by exact_mod_cast (Tail.weight_bound y).trans hr
  rw [wt_append, Nat.cast_add (wt x), add_div]
  exact ⟨le_add_of_nonneg_right (by positivity), add_le_add_right
    (div_le_div_of_nonneg_right hw (by positivity)) _⟩

private theorem close_bound {a z : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : |z - A * a| ≤ A) : |z| ≤ 2 * A := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  have hp := mul_nonneg hA ha
  have hu := mul_le_of_le_one_right hA ha'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem three_bounds {H : Word n → ℝ} (hn : Even n) (ho : T H = -H) (hH : U H + J H = H)
    (hV : 0 ≤ V) (hK : 1 ≤ K) (z : Word n)
    (hq : |Q.eval (exp (wt z / (n : ℝ)))| ≤ K)
    (hf : V * |first Q H z| ≤ K * B) (hh : V * |H z| ≤ B) :
    V * |first Q H z| ≤ K * B ∧ V * |second Q H z| ≤ K * B ∧
      V * |(U (first Q H) + J (second Q H)) z| ≤ K * B := by
  rw [second_abs, dual_eval hn ho hH, abs_mul, mul_left_comm V]
  exact ⟨hf, hf, mul_le_mul hq hh (mul_nonneg hV (abs_nonneg _)) (zero_le_one.trans hK)⟩

/-- A single polynomial works for all layers and all shifts. The constant
K bounds its coefficient budget and its absolute value on the exponential
image of the unit interval. -/
theorem scalar_bounds {H : Word (N+r) → ℝ}
    (hn : Even (N+r)) (hr : r ≤ 6) (hξ : 6 / (↑(N+r) : ℝ) ≤ ξ)
    (hs₀ : 0 < s₀) (hP : 0 ≤ P) (hε : 0 < ε) (hε' : 2 * ε ≤ 1)
    (htol : 10 * ε ≤ eps s₀) (hQ : Fits Q u d (ρ + ξ) ε)
    (hK : budget Q ≤ K) (hval : ∀ t ∈ Icc (0 : ℝ) 1, |Q.eval (exp t)| ≤ K)
    (hm : MonomialBounds N r H u d ρ σ C s₀ P (ε / budget Q) (insert 0 Q.support)) :
    ScalarBounds N r (first Q H) (second Q H) u d ρ σ C s₀ (K * (2 * P)) := by
  obtain ⟨ho, hH, hall⟩ := hm
  have hK' := (budget_ge Q).trans hK
  have hb := div_le_self hε.le (budget_ge Q)
  have hval' (z : Word (N+r)) : |Q.eval (exp (wt z / ((N+r : ℕ) : ℝ)))| ≤ K := by
    exact hval _ ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Tail.weight_bound z)
      (by positivity)⟩
  intro x
  have hV : 0 ≤ volume (N+r) (wt x) := by unfold volume; positivity
  constructor
  · intro ht
    obtain ⟨A, s, hA, hs, hs', hp, hm, hupper, hlower, happ⟩ := (hall x).1 ht
    have hspos := hs₀.le.trans hs
    have hf (y : Word r) :
        |first Q H (Fin.append x y) - A * signal (wt x) (wt y) s| ≤ 2 * (A * ε) :=
      first_error hA hspos hs' hε.le hQ hp hm (fun j hj => happ y j (Finset.mem_insert_of_mem hj))
    have hbase (y : Word r) :
        |H (Fin.append x y) - A * signal (wt x) (wt y) s| ≤ A * ε := by
      have e := happ y 0 (Finset.mem_insert_self _ _)
      rw [term_zero, leading_zero] at e
      exact e.trans (mul_le_mul_of_nonneg_left hb hA)
    have htolerance : 2 * (A * ε) ≤ A * eps s₀ := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) hA
    refine ⟨?_, A, s, hA, hs, fun y => (hf y).trans htolerance, ?_, ?_⟩
    · intro y
      have hnear : 2 * (A * ε) ≤ A := by
        rw [mul_left_comm]
        exact mul_le_of_le_one_right hA hε'
      have hf' := close_bound hA (signal_nonneg _ _ hspos) (signal_le_one _ _ hspos hs')
        ((hf y).trans hnear)
      have hh' := close_bound hA (signal_nonneg _ _ hspos) (signal_le_one _ _ hspos hs')
        ((hbase y).trans (mul_le_of_le_one_right hA (by linarith)))
      have hsize (z : ℝ) (hz : |z| ≤ 2 * A) : volume (N+r) (wt x) * |z| ≤ 2 * P := by
        refine (mul_le_mul_of_nonneg_left hz hV).trans ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left hupper (by norm_num)
      exact three_bounds hn ho hH hV hK' _ (hval' _)
        ((hsize _ hf').trans (le_mul_of_one_le_left (by positivity) hK')) (hsize _ hh')
    · intro y
      rw [second_error]
      exact (hf y).trans htolerance
    · intro ht'
      have hscale : P ≤ K * (2 * P) :=
        (show P ≤ 2 * P by linarith).trans (le_mul_of_one_le_left (by positivity) hK')
      refine ⟨(hlower ht').trans (mul_le_mul_of_nonneg_right hscale (mul_nonneg hV hA)), ?_⟩
      intro y
      have hfrac := shifted_fraction hr x y
      have hmiddle := hQ.middle _ ⟨ht'.trans hfrac.1, hfrac.2.trans (by
        rw [← add_assoc]
        exact add_le_add ht hξ)⟩
      rw [dual_eval hn ho hH]
      refine (diagonal_error hA (signal_nonneg _ _ hspos) (signal_le_one _ _ hspos hs')
        hε.le (by linarith) hmiddle (hbase y)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left htol hA
  · intro ht y
    have hb := (hall x).2 ht y
    have hb₀ := hb 0 (Finset.mem_insert_self _ _)
    rw [term_zero] at hb₀
    let B := P * exp (↑(N+r) * (-σ))
    have hB : 0 ≤ B := mul_nonneg hP (exp_pos _).le
    have hsize : B ≤ 2 * B := by linarith
    have hf := sum_bound Q (fun j => term H j (Fin.append x y)) hV hB
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    have hcoeff := mul_le_mul hK hsize hB (zero_le_one.trans hK')
    rw [show K * (2 * P) * exp (↑(N+r) * (-σ)) = K * (2 * B) by unfold B; ring]
    exact three_bounds hn ho hH hV hK' _ (hval' _) (hf.trans hcoeff) (hb₀.trans hsize)

end Copositive.Paper10.Selection
