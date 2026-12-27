import Copositive.Paper10.SelectionBounds
import Copositive.Paper10.SelectionFamily

/-!
# Reduction of the local profiles to ordinary monomial estimates

Choose the middle interpolation interval a little wider than the saddle
window. All the suffix shifts lie in that interval once n is large.
The degree and coefficients can depend on the critical point and the
requested gap, while the exponential rates and curvature bound stay fixed.
-/

noncomputable section

namespace Copositive.Paper10.Selection

open Real Set Filter Padding Local

private theorem polynomial_bound (Q : Polynomial ℝ) :
    ∃ K : ℝ, budget Q ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1, |Q.eval (exp t)| ≤ K := by
  have hc : Continuous (fun t => Q.eval (exp t)) := Q.continuous.comp continuous_exp
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max (budget Q) B, le_max_left _ _, ?_⟩
  intro t ht
  exact (show |Q.eval (exp t)| ≤ B by simpa using hB t ht).trans (le_max_right _ _)

private theorem small_shift {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ N : ℕ in atTop, 6 / (↑(N + extra N) : ℝ) ≤ ξ := by
  have h : Tendsto (fun N : ℕ => (6 : ℝ) / N) atTop (nhds 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  filter_upwards [h.eventually (ge_mem_nhds hξ), eventually_gt_atTop 0] with N hN hn
  exact (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6)
    (by positivity : 0 < (N : ℝ)) (by exact_mod_cast Nat.le_add_right N (extra N))).trans hN

/-- Polynomial selection, finite summation and the transfer of all three
scalar constraints. The premise concerns individual ordinary conjugations. -/
theorem scalar_profiles (h : MonomialProfiles) : ScalarProfiles := by
  obtain ⟨b, ρ, σ, C, hb, hbρ, hρ, hσ, hC, htest⟩ := h
  refine ⟨b, ρ, σ, C, hb, hρ, hσ, hC, ?_⟩
  intro u hu d hd
  obtain ⟨s₀, hs₀, hs₁, hm⟩ := htest u hu d hd
  let ξ := (1 / 2 - (u + ρ)) / 2
  have hξ : 0 < ξ := by unfold ξ; linarith [hu.2]
  let ε := eps s₀ / 16
  have he := eps_pos hs₀
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : 2 * ε ≤ 1 := by unfold ε eps; linarith
  have htol : 10 * ε ≤ eps s₀ := by unfold ε; linarith
  have hu' : 0 ≤ u := (by norm_num [delta] : 0 ≤ delta).trans hu.1
  obtain ⟨Q, hQ⟩ := select hu' hd.1 (by linarith [hd.2] : d ≤ ρ + ξ)
    (by unfold ξ; linarith [hu.2]) hε
  obtain ⟨K, hK, hval⟩ := polynomial_bound Q
  have hq := zero_lt_one.trans_le (budget_ge Q)
  have hK' := hq.trans_le hK
  obtain ⟨B, hB, k, hmono⟩ := hm (ε / budget Q) (by positivity)
    (insert 0 Q.support) (Finset.mem_insert_self _ _)
  refine ⟨s₀, K * (2 * B), hs₀, hs₁, by positivity, k, ?_⟩
  filter_upwards [hmono, small_shift hξ] with N hmN hsmall
  obtain ⟨H, hH⟩ := hmN
  have hn : Even (N + extra N) := by rw [padded_length, Nat.even_iff]; omega
  refine ⟨first Q H, second Q H, ?_⟩
  rw [mul_assoc K, mul_assoc 2]
  exact scalar_bounds hn (extra_bounds N).2 hsmall hs₀ (by positivity) hε hε' htol hQ hK hval hH

theorem local_profiles (h : MonomialProfiles) : LocalProfiles layerSize :=
  of_scalar_profiles (scalar_profiles h)

end Copositive.Paper10.Selection
