import Copositive.Paper10.GluingProfiles
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One dual test for all weights

Combine finitely many tests with an exponential tilt in their critical points.
A common lower bound controls every adverse summand. Above the low-weight
region, one term beats this bound by a fixed exponential factor. The winning
term may depend on the word, whereas the sum and all its coefficients do not.
-/

noncomputable section

namespace Copositive.Paper10

open Filter Real Set

namespace Gluing

variable {ι : Type} [Fintype ι] {n L : ℕ}

private def mix (c : ι → ℝ) (f : ι → Word n → ℝ) (x : Word n) : ℝ :=
  ∑ i, c i * f i x

private lemma U_mix (c : ι → ℝ) (f : ι → Word n → ℝ) :
    U (mix c f) = mix c (fun i => U (f i)) := by
  funext x
  simp only [U, mix, Finset.mul_sum, ← mul_div_assoc, ← Finset.sum_div]
  rw [Finset.sum_comm]
  apply congrArg (· / (2 : ℝ) ^ n)
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma T_mix (c : ι → ℝ) (f : ι → Word n → ℝ) :
    T (mix c f) = mix c (fun i => T (f i)) := by
  funext x
  simp only [T, mix, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma J_mix (c : ι → ℝ) (f : ι → Word n → ℝ) :
    J (mix c f) = mix c (fun i => J (f i)) := by
  rw [J, U_mix, T_mix, U_mix]
  rfl

private def combine (c : ι → ℝ) (p : ι → DualPair n) : DualPair n :=
  (mix c (fun i => (p i).1), mix c (fun i => (p i).2))

private lemma entry_combine (c : ι → ℝ) (p : ι → DualPair n)
    (v : Word n → ℝ) (x : Word n) (j : SignedEntry) :
    weightedEntry v L (combine c p) x j = ∑ i, c i * weightedEntry v L (p i) x j := by
  cases j
  · simp only [weightedEntry, combine, mix, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · simp only [weightedEntry, combine, mix, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · simp only [weightedEntry, combine, U_mix, J_mix]
    simp only [mix, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- The open windows suffice even at both transition weights. -/
private lemma finite_grid {a b : ℝ} (ha : 0 < a) (hb : delta < b) :
    ∃ grid : Set ℝ, grid.Finite ∧ grid ⊆ Icc delta b ∧
      ∀ t ∈ Icc (delta + 2 * a) (b + a), ∃ u ∈ grid, a ≤ t - u ∧ t - u ≤ 2 * a := by
  let window (u : ℝ) := Ioo (u + a) (u + 2 * a)
  have cover : Icc (delta + 2 * a) (b + a) ⊆ ⋃ u ∈ Icc delta b, window u := by
    rintro t ⟨lo, hi⟩
    have gap : max delta (t - 2 * a) < min b (t - a) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨hb, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨u, hu, hu'⟩ := exists_between gap
    obtain ⟨hδ, hl⟩ := max_lt_iff.mp hu
    obtain ⟨hb', hr⟩ := lt_min_iff.mp hu'
    exact mem_iUnion₂.mpr ⟨u, ⟨hδ.le, hb'.le⟩, by unfold window; exact ⟨by linarith, by linarith⟩⟩
  obtain ⟨grid, hsub, hfin, hcover⟩ :=
    isCompact_Icc.elim_finite_subcover_image (fun _ _ => isOpen_Ioo) cover
  refine ⟨grid, hfin, hsub, ?_⟩
  intro t ht
  obtain ⟨u, hu, hlo, hhi⟩ := mem_iUnion₂.mp (hcover ht)
  exact ⟨u, hu, by linarith, by linarith⟩

private def amount (n : ℕ) (r : ℝ) := exp (n * r)

private lemma amount_pos (r : ℝ) : 0 < amount n r := exp_pos _

private lemma amount_add (r s : ℝ) : amount n (r + s) = amount n r * amount n s := by
  simp only [amount, mul_add, exp_add]

private lemma amount_le {r s : ℝ} (h : r ≤ s) : amount n r ≤ amount n s :=
  exp_le_exp_of_le (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

private lemma scale_lower {r s z e : ℝ} (h : amount n s ≤ e) (hr : z ≤ r + s) :
    amount n z ≤ amount n r * e := by
  refine (amount_le hr).trans ?_
  rw [amount_add]
  exact mul_le_mul_of_nonneg_left h (amount_pos _).le

private lemma scale_adverse {r s z e : ℝ} (h : -amount n s ≤ e) (hr : r + s ≤ z) :
    -amount n z ≤ amount n r * e := by
  refine (neg_le_neg (amount_le hr)).trans ?_
  rw [amount_add, ← mul_neg]
  exact mul_le_mul_of_nonneg_left h (amount_pos _).le

/-- Once the exponential advantage exceeds the number of terms, one good
summand forces strict positivity even with the worst allowed signs. -/
private lemma wins {r η : ℝ} (hn : (Fintype.card ι : ℝ) < amount n (2 * η))
    (g : ι → ℝ) (hw : ∀ i, -amount n r ≤ g i)
    (hs : ∃ i, amount n (2 * η + r) ≤ g i) : 0 < ∑ i, g i := by
  obtain ⟨i, hi⟩ := hs
  rw [amount_add] at hi
  have htotal : g i + amount n r ≤ ∑ j, (g j + amount n r) := by
    exact Finset.single_le_sum (f := fun j => g j + amount n r)
      (fun j _ => neg_le_iff_add_nonneg.mp (hw j)) (Finset.mem_univ i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htotal
  have hgain := mul_lt_mul_of_pos_right hn (amount_pos r (n := n))
  linarith only [hi, htotal, hgain, amount_pos r (n := n)]

private lemma eventually_wins (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (m : ℝ) < amount n (2 * η) := by
  have h : 0 < 2 * η := by positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (m / (2 * η)))]
    with n hn
  exact lt_of_lt_of_le ((div_lt_iff₀ h).mp hn |>.trans (lt_add_one _)) (add_one_le_exp _)

/-- Choose the grid spacing a, the slope s of the exponential tilt, and the
tolerance η together. The largest quadratic penalty is then at most 8η. -/
private structure Tilt (ρ σ C : ℝ) where
  a : ℝ
  s : ℝ
  η : ℝ
  ha : 0 < a
  hs : 0 < s
  hη : 0 < η
  hC : 0 < C
  width : 2 * a < ρ
  gap : s < σ
  slope : s * a = 16 * η
  quadratic : C * (2 * a) ^ 2 = 8 * η

variable {b ρ σ C γ u z : ℝ} {v : Word n → ℝ} {p : DualPair n}

private lemma choose_tilt (hρ : 0 < ρ) (hσ : 0 < σ) (hC : 0 < C) (hγ : delta < γ) :
    ∃ k : Tilt ρ σ C, delta + 2 * k.a < γ := by
  have h : (0 : ℝ) < min (ρ / 2) (min (σ / (8 * C)) ((γ - delta) / 2)) := by
    exact lt_min (by positivity) (lt_min (by positivity) (by linarith))
  obtain ⟨a, ha, hl⟩ := exists_between h
  obtain ⟨hw, hl'⟩ := lt_min_iff.mp hl
  obtain ⟨hs, hg⟩ := lt_min_iff.mp hl'
  have hgap := (lt_div_iff₀ (by positivity : 0 < 8 * C)).mp hs
  refine ⟨⟨a, 8 * C * a, C * a ^ 2 / 2, ha, by positivity, by positivity,
    hC, by linarith, by linarith, by ring, by ring⟩, ?_⟩
  change delta + 2 * a < γ
  linarith

/-- All adverse terms are bounded in magnitude at this rate. In applications
z is the relative weight capped at b + a. -/
private def Tilt.adverse (k : Tilt ρ σ C) (z : ℝ) := -k.s * z + 5 * k.η

private lemma rel_le_one (x : Word n) : (wt x : ℝ) / n ≤ 1 := by
  have hw : wt x ≤ n := by simpa [wt] using Finset.card_filter_le Finset.univ (fun i => x i ≠ 0)
  exact div_le_one_of_le₀ (by exact_mod_cast hw) (Nat.cast_nonneg _)

private lemma local_adverse (k : Tilt ρ σ C) (hu : delta ≤ u)
    (h : LocalProfile v L u (k.a / 4) ρ σ C k.η p) (x : Word n) (j : SignedEntry)
    (hz : z ≤ (wt x : ℝ) / n) :
    -amount n (k.adverse z) ≤ amount n (-k.s * u) * weightedEntry v L p x j := by
  obtain ⟨hany, htail, _, hgood⟩ := h x j
  unfold Tilt.adverse
  rcases lt_or_ge (u + ρ) ((wt x : ℝ) / n) with hfar | hnear
  · apply scale_adverse (htail hfar)
    have hu' : 0 ≤ u := le_trans (by norm_num [delta]) hu
    have hz' := mul_le_mul_of_nonneg_left (hz.trans (rel_le_one x)) k.hs.le
    linarith only [hz', mul_nonneg k.hs.le hu', k.gap, k.hη]
  rcases lt_or_ge ((wt x : ℝ) / n) (u + k.a / 4) with hleft | hright
  · apply scale_adverse hany
    have hzu := mul_le_mul_of_nonneg_left (hz.trans hleft.le) k.hs.le
    linarith only [hzu, k.slope]
  · have he := (exp_pos _).le.trans (hgood hright hnear)
    exact (neg_nonpos.mpr (amount_pos _).le).trans (mul_nonneg (amount_pos _).le he)

private lemma tail_adverse (k : Tilt ρ σ C) (hb : tailThreshold < b)
    (h : TailProfile v L k.η p) (x : Word n) (j : SignedEntry)
    (hz : z ≤ (wt x : ℝ) / n) :
    -amount n (k.adverse z) ≤ amount n (-k.s * b) * weightedEntry v L p x j := by
  obtain ⟨hany, _, hgood⟩ := h x j
  rcases lt_or_ge ((wt x : ℝ) / n) tailThreshold with hleft | hright
  · apply scale_adverse hany
    unfold Tilt.adverse
    have hzb := mul_le_mul_of_nonneg_left (hz.trans (hleft.trans hb).le) k.hs.le
    linarith only [hzb, k.hη]
  · have he := (exp_pos _).le.trans (hgood hright)
    exact (neg_nonpos.mpr (amount_pos _).le).trans (mul_nonneg (amount_pos _).le he)

private lemma local_advantage (k : Tilt ρ σ C)
    (h : LocalProfile v L u (k.a / 4) ρ σ C k.η p) (x : Word n) (j : SignedEntry)
    (hlo : k.a ≤ (wt x : ℝ) / n - u) (hhi : (wt x : ℝ) / n - u ≤ 2 * k.a) :
    amount n (2 * k.η + k.adverse ((wt x : ℝ) / n)) ≤
      amount n (-k.s * u) * weightedEntry v L p x j := by
  have hstart : u + k.a / 4 ≤ (wt x : ℝ) / n := by linarith only [hlo, k.ha]
  have hend : (wt x : ℝ) / n ≤ u + ρ := by linarith only [hhi, k.width]
  apply scale_lower ((h x j).2.2.2 hstart hend)
  have htilt := mul_le_mul_of_nonneg_left hlo k.hs.le
  have hsq := pow_le_pow_left₀ (k.ha.le.trans hlo) hhi 2
  have hcost := mul_le_mul_of_nonneg_left hsq k.hC.le
  unfold Tilt.adverse
  linarith only [htilt, hcost, k.slope, k.quadratic]

private lemma tail_advantage (k : Tilt ρ σ C) (hb : tailThreshold < b)
    (h : TailProfile v L k.η p) (x : Word n) (j : SignedEntry)
    (hx : b + k.a ≤ (wt x : ℝ) / n) :
    amount n (2 * k.η + k.adverse (b + k.a)) ≤
      amount n (-k.s * b) * weightedEntry v L p x j := by
  have hfar : tailThreshold ≤ (wt x : ℝ) / n := by linarith only [hx, hb, k.ha]
  apply scale_lower ((h x j).2.2 hfar)
  unfold Tilt.adverse
  linarith only [k.slope, k.hη]

/-- Index the local tests by their grid points and the far-tail test by `none`.
The cap in the adverse rate is exactly the location where the tail test takes
over as a witness of the strict advantage. -/
private lemma combine_test {grid : Set ℝ} [Fintype grid] (k : Tilt ρ σ C)
    (hb : tailThreshold < b) (hγ : delta + 2 * k.a < γ) (hv : ∀ x, 0 < v x)
    (hsub : grid ⊆ Icc delta b)
    (hcover : ∀ t ∈ Icc (delta + 2 * k.a) (b + k.a), ∃ u ∈ grid, k.a ≤ t - u ∧ t - u ≤ 2 * k.a)
    (hn : (Fintype.card (Option grid) : ℝ) < amount n (2 * k.η))
    (q : grid → DualPair n) (hq : ∀ u : grid, LocalProfile v L u (k.a / 4) ρ σ C k.η (q u))
    (ht : TailProfile v L k.η p) : HasTest n L γ := by
  let c (i : Option grid) := amount n (-k.s * i.elim b Subtype.val)
  let pairs (i : Option grid) := i.elim p q
  let result := combine c pairs
  have strict (x : Word n) (hx : delta + 2 * k.a ≤ (wt x : ℝ) / n) (j : SignedEntry) :
      0 < weightedEntry v L result x j := by
    unfold result
    rw [entry_combine]
    apply wins (r := k.adverse (min ((wt x : ℝ) / n) (b + k.a))) hn
    · rintro (_ | u)
      · exact tail_adverse k hb ht x j (min_le_left _ _)
      · exact local_adverse k (hsub u.property).1 (hq u) x j (min_le_left _ _)
    · rcases le_total ((wt x : ℝ) / n) (b + k.a) with hmid | hfar
      · obtain ⟨u, hu, hlo, hhi⟩ := hcover _ ⟨hx, hmid⟩
        rw [min_eq_left hmid]
        exact ⟨some ⟨u, hu⟩, local_advantage k (hq ⟨u, hu⟩) x j hlo hhi⟩
      · rw [min_eq_right hfar]
        exact ⟨none, tail_advantage k hb ht x j hfar⟩

  have nonneg (x : Word n) (j : SignedEntry) (hj : j ≠ .margin) :
      0 ≤ weightedEntry v L result x j := by
    rcases le_or_gt (delta + 2 * k.a) ((wt x : ℝ) / n) with hx | hx
    · exact (strict x hx j).le
    unfold result
    rw [entry_combine]
    apply Finset.sum_nonneg
    rintro (_ | u) _
    · exact mul_nonneg (amount_pos _).le ((ht x j).2.1 hj)
    · have hu : delta ≤ (u : ℝ) := (hsub u.property).1
      have hlow : (wt x : ℝ) / n ≤ (u : ℝ) + ρ := by linarith only [hu, hx, k.width]
      exact mul_nonneg (amount_pos _).le ((hq u x j).2.2.1 hlow hj)

  refine ⟨result.1, result.2, ?_, ?_, ?_⟩
  · exact fun x => nonneg_of_mul_nonneg_right (nonneg x .first (by simp)) (hv x)
  · exact fun x => nonneg_of_mul_nonneg_right (nonneg x .second (by simp)) (hv x)
  · intro x hx
    exact neg_pos.mp (pos_of_mul_pos_right (strict x (hγ.le.trans hx) .margin) (hv x).le)

end Gluing

open Gluing

/-- The continuum of individual estimates suffices for one everywhere valid
test. The grid and all transition widths are chosen before the length cutoff. -/
theorem assemble {γ : ℝ} (hγ : delta < γ) (hprofiles : Profiles) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, 2 ≤ L → HasTest n L γ := by
  obtain ⟨v, hv, ⟨b, ρ, σ, C, hb, hρ, hσ, hC, near⟩, far⟩ := hprofiles
  obtain ⟨k, hk⟩ := choose_tilt hρ hσ hC hγ
  have hδ : delta < tailThreshold := by norm_num [delta, tailThreshold]
  obtain ⟨grid, hfin, hsub, hcover⟩ := finite_grid k.ha (hδ.trans hb)
  let _ := hfin.fintype
  have hd : k.a / 4 ∈ Ioo (0 : ℝ) ρ := by
    exact ⟨by linarith only [k.ha], by linarith only [k.ha, k.width]⟩
  have hgrid : ∀ᶠ n : ℕ in atTop, ∀ u : grid, ∀ L : ℕ, 2 ≤ L →
      ∃ p, LocalProfile (v n) L u (k.a / 4) ρ σ C k.η p :=
    eventually_all.mpr fun u => near u (hsub u.property) _ hd k.η k.hη
  filter_upwards [hgrid, far k.η k.hη, eventually_wins (Fintype.card (Option grid)) k.hη]
    with n hall htail hn
  intro L hL
  obtain ⟨p, hp⟩ := htail L hL
  let q (u : grid) := Classical.choose (hall u L hL)
  exact combine_test k hb hk (hv n) hsub hcover hn q (fun u => Classical.choose_spec (hall u L hL)) hp

end Copositive.Paper10
