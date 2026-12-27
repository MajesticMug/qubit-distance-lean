import Copositive.Paper10.Dual
import Copositive.Paper10.Padding
import Copositive.Paper10.ResiduePositive

/-!
# A direct distance bound from the undeformed odd-layer test

At the next strictly larger multiple of six, the constant multiplier gives
a nonnegative solution H of the reflection identity, supported up to 2m+1.
Contracting it gives a positive first multiplier at the zero word because
one appended letter can have weight one. This strict term rules out distance
above the support by the dual pairing.
-/

noncomputable section

namespace Copositive.Paper10

open Filter Padding

variable {N L d r m : ℕ}

private theorem weight_one_suffix (hr : 1 ≤ r) : ∃ u : Word r, wt u = 1 := by
  let k : Fin r := ⟨0, hr⟩
  let u : Word r := fun j => if j = k then 1 else 0
  have hfilter : Finset.univ.filter (fun j => u j ≠ 0) = {k} := by
    ext j
    simp [u]
  exact ⟨u, by rw [wt, hfilter, Finset.card_singleton]⟩

private theorem short_test (hr : 1 ≤ r) (hlen : N + r = 6 * m) (L : ℕ) :
    ∃ f h : Word N → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ h x) ∧ 0 < f 0 ∧
      ∀ x, 2 * m + 1 < wt x → U f x + J h x + f x / L = 0 := by
  have hex : ∃ H : Word (N + r) → ℝ,
      H = U H + J H ∧ (∀ x, 0 ≤ H x) ∧ (∀ x, wt x = 1 → 0 < H x) ∧
      (∀ x, 2 * m + 1 < wt x → H x = 0) := by
    rw [hlen]
    exact exists_short_H m
  obtain ⟨H, hdual, hnonneg, hpos, hvanish⟩ := hex
  refine ⟨contract (U (p r)) H, contract (J (p r)) H, ?_, ?_, ?_, ?_⟩
  · exact fun x => Finset.sum_nonneg fun u _ => mul_nonneg (Up_pos u).le (hnonneg _)
  · exact fun x => Finset.sum_nonneg fun u _ => mul_nonneg (Jp_pos u).le (hnonneg _)
  · obtain ⟨u, hu⟩ := weight_one_suffix hr
    have hw : wt (Fin.append (0 : Word N) u) = 1 := by
      rw [wt_append, hu]
      simp [wt]
    exact Finset.sum_pos' (fun v _ => mul_nonneg (Up_pos v).le (hnonneg _))
      ⟨u, Finset.mem_univ u, mul_pos (Up_pos u) (hpos _ hw)⟩
  · intro x hx
    have hzero (w : Word r → ℝ) : contract w H x = 0 := by
      apply Finset.sum_eq_zero
      intro u _
      rw [hvanish _ (by rw [wt_append]; omega), mul_zero]
    have h := dual_contract (p r) H H
    rw [← hdual] at h
    rw [← Pi.add_apply, h, hzero, hzero, zero_div, add_zero]

/-- Finite upper bound for all exact qubit subspace codes of dimension at least two. -/
theorem short_distance (hL : 2 ≤ L) (hc : IsCode N L d) : d ≤ 2 * (N / 6) + 3 := by
  obtain ⟨z, hz⟩ := code_shadow hL hc
  obtain ⟨f, h, hf, hh, hf0, hs⟩ := short_test (extra_bounds N).1 (padded_length N) L
  have hpositive : 0 < ∑ x, ((U z x + z x / L) * f x + J z x * h x) := by
    apply Finset.sum_pos'
    · intro x _
      exact add_nonneg (mul_nonneg (hz.ordinary x) (hf x)) (mul_nonneg (hz.shadow x) (hh x))
    exact ⟨0, Finset.mem_univ _, add_pos_of_pos_of_nonneg (mul_pos hz.strict hf0)
      (mul_nonneg (hz.shadow 0) (hh 0))⟩
  rw [← dual_pairing] at hpositive
  by_contra! hd
  apply hpositive.ne'
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : wt x < d
  · rw [hz.gap x hx, zero_mul]
  · rw [hs x (by omega), mul_zero]

/-- Unconditional upper bound along sequences of unbounded block length tending to infinity. -/
theorem short_limsup (N L d : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hL : ∀ k, 2 ≤ L k) (hc : ∀ k, IsCode (N k) (L k) (d k)) :
    limsup (fun k => (d k : ℝ) / N k) atTop ≤ 1 / 3 := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro γ hγ
  apply limsup_le_of_le (isCoboundedUnder_le_of_le _ (x := 0) (fun _ => by positivity))
  have hlen := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hN
  have hgap := sub_pos.mpr hγ
  filter_upwards [hlen.eventually (eventually_gt_atTop (3 / (γ - 1 / 3)))] with k hk
  change (3 : ℝ) / (γ - 1 / 3) < N k at hk
  have hpos : (0 : ℝ) < N k := lt_trans (by positivity) hk
  have hadd : 3 * d k ≤ N k + 9 := by
    have := short_distance (hL k) (hc k)
    omega
  have hbound : 3 * (d k : ℝ) ≤ N k + 9 := by exact_mod_cast hadd
  rw [div_le_iff₀ hpos]
  linarith only [hbound, (div_lt_iff₀ hgap).mp hk]

end Copositive.Paper10
