import Copositive.Paper10.MultiplierLimit

/-!
# The odd part and bounded padding shifts

The two parity terms use opposite square roots on the same compact annulus.
A bounded suffix changes the fraction by at most the suffix length divided by
the total length, so both terms can use the original fraction.
-/

noncomputable section

namespace Copositive.Paper10.Multiplier

open Complex Filter Set Topology

def limitAmplitude (j x : ℝ) (k : ℕ) (s : ℂ) : ℂ :=
  (exp (j * symbol x s) - (-1 : ℂ) ^ k * exp (j * symbol x (-s))) / 2

theorem limitAmplitude_real (j x s : ℝ) (k : ℕ) :
    limitAmplitude j x k s =
      (((Real.exp (j * ((3 - 2*x - (3*(1-x)*s + x/s))/4)) -
        (-1 : ℝ) ^ k * Real.exp (j * ((3 - 2*x - (3*(1-x)*(-s) + x/(-s)))/4))) / 2 : ℝ) : ℂ) := by
  rw [limitAmplitude, symbol_formula, symbol_formula]
  push_cast
  rfl

theorem fraction_mem {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) : (i : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hi)⟩

theorem symbol_continuous (j : ℝ) {l u : ℝ} (hl : 0 < l) :
    ContinuousOn (fun z : ℝ × ℂ => exp (j * symbol z.1 z.2))
      (Icc 0 1 ×ˢ {s | l ≤ ‖s‖ ∧ ‖s‖ ≤ u}) := by
  intro z hz
  have hs : z.2 ≠ 0 := norm_pos_iff.mp (hl.trans_le hz.2.1)
  unfold symbol occupied vacant
  apply ContinuousAt.continuousWithinAt
  fun_prop

theorem amplitude_shift (j : ℝ) (B : ℕ) {l u ε : ℝ} (hl : 0 < l) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i b : ℕ, i + b ≤ n → b ≤ B → ∀ s : ℂ, l ≤ ‖s‖ → ‖s‖ ≤ u →
      ‖amplitude (Real.exp (j / n)) n (i+b) s - exp (j * symbol (i / n) s)‖ < ε := by
  have hK := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (annulus_compact l u)
  have huc := hK.uniformContinuousOn_of_continuous (symbol_continuous j hl)
  obtain ⟨δ, hδ, he⟩ := Metric.uniformContinuousOn_iff.mp huc _ (half_pos hε)
  have ht : Tendsto (fun n : ℕ => (B : ℝ) / n) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  filter_upwards [amplitude_annulus j (u := u) hl (half_pos hε), ht.eventually (gt_mem_nhds hδ),
    eventually_gt_atTop 0] with n han hδn hn i b hk hb s hs hu
  have hdist : dist ((((i + b : ℕ) : ℝ) / n), s) ((i : ℝ) / n, s) < δ := by
    rw [dist_prod_same_right, Real.dist_eq, Nat.cast_add, add_div, add_sub_cancel_left,
      abs_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hb : (b : ℝ) ≤ B)
      (Nat.cast_nonneg n)).trans_lt hδn
  have hy := he _ ⟨fraction_mem hn hk, hs, hu⟩ _ ⟨fraction_mem hn (by omega), hs, hu⟩ hdist
  rw [dist_eq_norm] at hy
  have h₁ := han (i+b) hk s hs hu
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add h₁ hy).trans_eq (add_halves ε))

theorem oddAmplitude_shift (j : ℝ) (B : ℕ) {l u ε : ℝ} (hl : 0 < l) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i b : ℕ, i + b ≤ n → b ≤ B → ∀ s : ℂ, l ≤ ‖s‖ → ‖s‖ ≤ u →
      ‖oddAmplitude (Real.exp (j / n)) n (i+b) s - limitAmplitude j (i / n) (i+b) s‖ < ε := by
  filter_upwards [amplitude_shift j B (u := u) hl hε] with n hn i b hk hb s hs hu
  have hp := hn i b hk hb s hs hu
  have hm := hn i b hk hb (-s) (by simpa) (by simpa)
  rw [oddAmplitude, limitAmplitude, ← sub_div, sub_sub_sub_comm, ← mul_sub, norm_div,
    Complex.norm_ofNat, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_two]
  exact add_lt_add hp hm

theorem oddAmplitude_bound (j : ℝ) {l u : ℝ} (hl : 0 < l) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, ∀ s : ℂ, l ≤ ‖s‖ → ‖s‖ ≤ u →
      ‖oddAmplitude (Real.exp (j / n)) n k s‖ ≤ C := by
  have hK := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (annulus_compact l u)
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (symbol_continuous j hl)
  refine ⟨1 + |D|, by positivity, ?_⟩
  filter_upwards [amplitude_annulus j (u := u) hl one_pos, eventually_gt_atTop 0]
    with n hn hn0 k hk s hs hu
  have h (v : ℂ) (hv : l ≤ ‖v‖) (hv' : ‖v‖ ≤ u) :
      ‖amplitude (Real.exp (j / n)) n k v‖ ≤ 1 + |D| := by
    have hlim := hD (k/n, v) ⟨fraction_mem hn0 hk, hv, hv'⟩
    exact (norm_le_norm_sub_add _ _).trans
      (add_le_add (hn k hk v hv hv').le (hlim.trans (le_abs_self _)))
  rw [oddAmplitude, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_two]
  exact add_le_add (h s hs hu) (h (-s) (by simpa) (by simpa))

end Copositive.Paper10.Multiplier
