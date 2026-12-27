import Copositive.Paper10.GluingProfiles
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing padded and original weights

Write N for the original length and n for the length of the coefficient test.
On the short interval where i/N is past the cutoff but i/n is still below
it, the favorable sign itself proves the required one-sided tail bound.
-/

noncomputable section

namespace Copositive.Paper10

open Filter Real Set

/-- Constant multiples of a fixed power of the length fit in any positive
exponential rate, however small. -/
theorem eventual_power_le_exp (B : ℝ) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, B * (n : ℝ)^k ≤ exp (n * η) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (one_lt_exp_iff.mpr hη)).const_mul B
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [exp_nat_mul]
  change B * ((n : ℝ) ^ k / exp η ^ n) < 1 at hn
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < exp η ^ n), one_mul] at hn
  exact hn.le

namespace Local

variable {n N L : ℕ} {u d ρ σ C η : ℝ} {v : Word N → ℝ} {p : DualPair N}

/-- The coefficient estimates are at fraction i/n and with a loss P in both
directions. The word, contraction and layer size use length N throughout. -/
def PaddedBounds (n : ℕ) (v : Word N → ℝ) (L : ℕ) (u d ρ σ C P : ℝ) (p : DualPair N) : Prop :=
  ∀ x j,
    let t := (wt x : ℝ) / n
    let e := weightedEntry v L p x j
    (t ≤ u + ρ → -P ≤ e ∧ (j ≠ .margin → 0 ≤ e) ∧
      (u + d ≤ t → exp (n * (-(C * (t - u)^2))) ≤ P * e)) ∧
    (u + ρ < t → -(P * exp (n * (-σ))) ≤ e)

/-- A fixed positive transition width dominates the change of denominator. -/
private lemma fractions (x : Word N) (hN : 0 < (N : ℝ)) (hn : (N : ℝ) ≤ n)
    (hpad : (n : ℝ) ≤ N + 6) (hd : 0 < d) (hlarge : 12 ≤ N * d) :
    (wt x : ℝ) / n ≤ (wt x : ℝ) / N ∧ (wt x : ℝ) / N ≤ (wt x : ℝ) / n + d / 2 := by
  have hn' := hN.trans_le hn
  have hwt : wt x ≤ N := by simpa [wt] using Finset.card_filter_le Finset.univ (fun i => x i ≠ 0)
  have hfrac : (wt x : ℝ) / N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hwt) hN.le
  refine ⟨div_le_div_of_nonneg_left (Nat.cast_nonneg _) hN hn, ?_⟩
  apply (mul_le_mul_iff_left₀ hn').mp
  rw [add_mul, div_mul_cancel₀ _ hn'.ne']
  have hs := mul_le_mul_of_nonneg_left hpad (show 0 ≤ (wt x : ℝ) / N by positivity)
  have hm := div_mul_cancel₀ (wt x : ℝ) hN.ne'
  linarith only [hs, hm, hfrac, hlarge, mul_le_mul_of_nonneg_right hn hd.le]

/-- On the right side of the saddle, the quadratic penalty can only decrease
when the length increases at fixed absolute weight. -/
private lemma quadratic (x : Word N) (hN : 0 < (N : ℝ)) (hn : (N : ℝ) ≤ n)
    (hu : 0 ≤ u) (ht : u ≤ (wt x : ℝ) / n) (hx : (wt x : ℝ) / n ≤ (wt x : ℝ) / N) :
    (n : ℝ) * ((wt x : ℝ) / n - u)^2 ≤ N * ((wt x : ℝ) / N - u)^2 := by
  have hn' := hN.trans_le hn
  have hi : (n : ℝ) * ((wt x : ℝ) / n - u) ≤ N * ((wt x : ℝ) / N - u) := by
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hn'.ne', mul_div_cancel₀ _ hN.ne']
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hn hu)
  rw [sq, sq, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul hi (sub_le_sub hx le_rfl) (sub_nonneg.mpr ht)
    (mul_nonneg hN.le (sub_nonneg.mpr (ht.trans hx)))

private lemma remove_loss {P r s e : ℝ} (hp : 0 < P) (hp' : P ≤ exp (N * η))
    (hr : s ≤ r) (h : exp r ≤ P * e) : exp (s - N * η) ≤ e := by
  have he := pos_of_mul_pos_right ((exp_pos _).trans_le h) hp.le
  rw [exp_sub, div_le_iff₀ (exp_pos _), mul_comm e]
  exact (exp_le_exp.mpr hr).trans (h.trans (mul_le_mul_of_nonneg_right hp' he.le))

private lemma convert_bounds {P : ℝ} (hN : 0 < (N : ℝ)) (hn : (N : ℝ) ≤ n)
    (hpad : (n : ℝ) ≤ N + 6) (hlarge : 12 ≤ N * d)
    (hu : 0 ≤ u) (hd : 0 < d) (hw : d < ρ) (hσ : 0 < σ) (hC : 0 < C) (hη : 0 < η)
    (hp : 0 < P) (hpη : P ≤ exp (N * η)) (hpσ : P ≤ exp (N * (σ / 2)))
    (h : PaddedBounds n v L u (d / 2) ρ σ C P p) : LocalProfile v L u d ρ (σ / 2) C η p := by
  intro x j
  obtain ⟨hle, hgap⟩ := fractions x hN hn hpad hd hlarge
  rcases le_or_gt ((wt x : ℝ) / n) (u + ρ) with hlo | hhi
  · obtain ⟨hm, hnonneg, hgood⟩ := (h x j).1 hlo
    have hright (hx : u + d ≤ (wt x : ℝ) / N) :
        exp (N * (-(C * ((wt x : ℝ) / N - u)^2) - η)) ≤ weightedEntry v L p x j := by
      have ht : u + d / 2 ≤ (wt x : ℝ) / n := by linarith only [hgap, hx]
      rw [mul_sub]
      apply remove_loss hp hpη _ (hgood ht)
      have hquad := quadratic x hN hn hu (by linarith only [ht, hd]) hle
      linarith only [mul_le_mul_of_nonneg_left hquad hC.le]
    refine ⟨(neg_le_neg hpη).trans hm, ?_, fun _ => hnonneg, fun hx _ => hright hx⟩
    intro hx
    exact (neg_nonpos.mpr (exp_pos _).le).trans ((exp_pos _).le.trans
      (hright (by linarith only [hw, hx])))
  · have htail := (h x j).2 hhi
    have hrate : P * exp (n * (-σ)) ≤ exp (N * (-(σ / 2))) := by
      refine (mul_le_mul_of_nonneg_right hpσ (exp_pos _).le).trans ?_
      rw [← exp_add, exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right hn hσ.le]
    have hneg := (neg_le_neg hrate).trans htail
    have hweak : exp (N * (-(σ / 2))) ≤ exp (N * η) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [hσ, hη]) hN.le)
    have hfar := hhi.trans_le hle
    exact ⟨(neg_le_neg hweak).trans hneg, fun _ => hneg,
      fun hx => (hfar.not_ge hx).elim, fun _ hx => (hfar.not_ge hx).elim⟩

/-- The polynomial majorant can depend on both the critical point and the
chosen transition. The tail gap remains uniform. -/
theorem of_padded_bounds {v : ∀ N, Word N → ℝ} {b : ℝ}
    (hb : tailThreshold < b) (hρ : 0 < ρ) (hσ : 0 < σ) (hC : 0 < C)
    (h : ∀ u ∈ Icc delta b, ∀ d ∈ Ioo (0 : ℝ) ρ, ∃ B : ℝ, 0 < B ∧ ∃ k : ℕ,
      ∀ᶠ N : ℕ in atTop, ∃ n ∈ Icc N (N + 6), ∀ L : ℕ, 2 ≤ L →
        ∃ p, PaddedBounds n (v N) L u d ρ σ C (B * (n : ℝ)^k) p) :
    LocalProfiles v := by
  refine ⟨b, ρ, σ / 2, C, hb, hρ, by positivity, hC, ?_⟩
  rintro u hu d ⟨hd, hw⟩ η hη
  obtain ⟨B, hB, k, htest⟩ := h u hu (d / 2) ⟨by linarith, by linarith⟩
  have hlarge : ∀ᶠ N : ℕ in atTop, 12 ≤ N * d := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (12 / d))]
      with N hN using (div_le_iff₀ hd).mp hN
  filter_upwards [htest, eventually_ge_atTop 6, hlarge,
    eventual_power_le_exp (B * 2^k) k hη,
    eventual_power_le_exp (B * 2^k) k (show 0 < σ / 2 by positivity)] with N hN h6 hsize hη' hσ'
  obtain ⟨n, ⟨hn, hpad⟩, hall⟩ := hN
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos := hN'.trans_le hn'
  have htwo : (n : ℝ) ≤ 2 * N := by exact_mod_cast (show n ≤ 2 * N by omega)
  have hp : B * (n : ℝ)^k ≤ B * 2^k * (N : ℝ)^k := by
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnpos.le htwo k) hB.le
  intro L hL
  obtain ⟨p, hp'⟩ := hall L hL
  have hu' : 0 ≤ u := le_trans (by norm_num [delta]) hu.1
  exact ⟨p, convert_bounds hN' hn' (by exact_mod_cast hpad) hsize hu' hd hw hσ hC hη
    (by positivity) (hp.trans hη') (hp.trans hσ') hp'⟩

end Local

end Copositive.Paper10
