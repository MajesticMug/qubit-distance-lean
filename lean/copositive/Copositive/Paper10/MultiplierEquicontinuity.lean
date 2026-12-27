import Copositive.Paper10.MultiplierOdd
import Copositive.Paper10.Saddle

/-!
# Uniform continuity of the multiplier at the saddle

The limiting factors are uniformly continuous on a compact annulus times
the unit interval. Uniform convergence handles all sufficiently large
lengths at once. The finitely many shorter lengths use ordinary continuity.
-/

noncomputable section

namespace Copositive.Paper10.Multiplier

open Complex Filter Set Topology

variable {l u : ℝ}

/-- Equicontinuity in the square root, including the finitely many initial lengths. -/
theorem amplitude_equicontinuous (j : ℝ) (hl : 0 < l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ n k : ℕ, k ≤ n → ∀ s z : ℂ,
      l ≤ ‖s‖ → ‖s‖ ≤ u → l ≤ ‖z‖ → ‖z‖ ≤ u → ‖s - z‖ ≤ δ →
      ‖amplitude (Real.exp (j / n)) n k s - amplitude (Real.exp (j / n)) n k z‖ ≤ ε := by
  let K := {s : ℂ | l ≤ ‖s‖ ∧ ‖s‖ ≤ u}
  have hK : IsCompact K := annulus_compact l u
  have huc := (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous
    (symbol_continuous j hl)
  obtain ⟨d, hd, he⟩ := Metric.uniformContinuousOn_iff.mp huc _ (show 0 < ε/3 by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (amplitude_annulus j (u := u) hl (show 0 < ε/3 by positivity))
  let A := fun (n k : ℕ) => amplitude (Real.exp (j / n)) n k
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ n ∈ Finset.range (N+1), ∀ k ∈ Finset.range (n+1),
      ∀ s ∈ K, ∀ z ∈ K, ‖s - z‖ ≤ δ → ‖A n k s - A n k z‖ ≤ ε := by
    apply (eventually_all_finset _).mpr
    intro n _
    apply (eventually_all_finset _).mpr
    intro k _
    have hcont : ContinuousOn (A n k) K := by
      intro y hy
      have hy0 : y ≠ 0 := norm_pos_iff.mp (hl.trans_le hy.1)
      unfold A amplitude occupied vacant
      apply ContinuousAt.continuousWithinAt
      fun_prop
    obtain ⟨r, hr, h⟩ := Metric.uniformContinuousOn_iff_le.mp
      (hK.uniformContinuousOn_of_continuous hcont) _ hε
    filter_upwards [(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with δ hδ s hs z hz hsz
    rw [← dist_eq_norm]
    exact h s hs z hz (by rw [dist_eq_norm]; exact hsz.trans hδ.le)
  filter_upwards [hsmall, (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds] with δ hδ hδd n k hk s z hs hsu hz hzu hsz
  by_cases hn : n ≤ N
  · exact hδ n (Finset.mem_range.mpr (by omega)) k (Finset.mem_range.mpr (by omega))
      s ⟨hs, hsu⟩ z ⟨hz, hzu⟩ hsz
  have hx := fraction_mem (by omega : 0 < n) hk
  have hdist : dist ((k/n : ℝ), s) ((k/n : ℝ), z) < d := by
    rw [dist_prod_same_left, dist_eq_norm]
    exact hsz.trans_lt hδd
  have hmid := he _ ⟨hx, hs, hsu⟩ _ ⟨hx, hz, hzu⟩ hdist
  rw [dist_eq_norm] at hmid
  have ha := hN n (by omega) k hk s hs hsu
  have hb := hN n (by omega) k hk z hz hzu
  rw [norm_sub_rev] at hb
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add ha.le ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add hmid.le hb.le)) |>.trans ?_)
  linarith

variable {ι : Type*} {S : ι → ℝ → ℂ}

structure Roots (S : ι → ℝ → ℂ) (l u : ℝ) : Prop where
  lower : 0 < l
  bounds : ∀ i θ, |θ| ≤ Real.pi → l ≤ ‖S i θ‖ ∧ ‖S i θ‖ ≤ u
  measurable : ∀ i, Measurable (S i)
  at_zero : ∀ ε : ℝ, 0 < ε → ∀ᶠ θ : ℝ in 𝓝 0, ∀ i, ‖S i θ - S i 0‖ ≤ ε

theorem Roots.odd_equicontinuous (h : Roots S l u) (j : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ θ : ℝ in 𝓝 0, ∀ i, ∀ n k : ℕ, k ≤ n →
      ‖oddAmplitude (Real.exp (j / n)) n k (S i θ) -
        oddAmplitude (Real.exp (j / n)) n k (S i 0)‖ ≤ ε := by
  obtain ⟨δ, hd, ha⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (amplitude_equicontinuous (u := u) j h.lower hε)).exists
  filter_upwards [h.at_zero δ hd, Icc_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos]
    with θ hθ hπ i n k hk
  obtain ⟨hs, hsu⟩ := h.bounds i θ (abs_le.mpr hπ)
  obtain ⟨hz, hzu⟩ := h.bounds i 0 (by simp [Real.pi_pos.le])
  have hp := ha n k hk (S i θ) (S i 0) hs hsu hz hzu (hθ i)
  have hm := ha n k hk (-S i θ) (-S i 0) (by simpa) (by simpa) (by simpa) (by simpa)
    (by simpa only [neg_sub_neg, norm_sub_rev] using hθ i)
  rw [oddAmplitude, oddAmplitude, ← sub_div, sub_sub_sub_comm, ← mul_sub, norm_div,
    Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_two]
  exact add_le_add hp hm

end Copositive.Paper10.Multiplier
