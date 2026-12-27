import Copositive.Paper10.LocalProfilesRates
import Copositive.Paper10.PaddingSigns
import Copositive.Paper10.TailRadial

/-!
# From scalar coefficient estimates to local dual profiles

A test lives on n = N+r letters until contraction. The unshifted layer size
at length n is appropriate for every bounded shift. The cost of replacing it
by the layer size at N is at most n^6, even at the last original weight.
-/

noncomputable section

namespace Copositive.Paper10.Local

open Filter Real Set Padding

variable {N r L : ℕ} {u d ρ σ C s₀ P : ℝ} {x : Word N} {f h : Word (N+r) → ℝ}

/-- The size of layer i before contracting the r extra coordinates. -/
def volume (n i : ℕ) : ℝ := 3 ^ i * (n.choose i : ℝ)

/-- Scalar estimates before summing over suffixes. The same bound applies
with or without the exponential factor in the far tail. -/
def ShiftBounds (x : Word N) (f h : Word (N+r) → ℝ) (P : ℝ) : Prop :=
  ∀ y : Word r,
    let z := Fin.append x y
    let V := volume (N+r) (wt x)
    V * |f z| ≤ P ∧ V * |h z| ≤ P ∧ V * |(U f + J h) z| ≤ P

/-- The three scalar approximations use a single saddle amplitude and
geometric ratio for a given unshifted word. Only the negative window
requires a lower bound on the amplitude. -/
def SaddleBounds (x : Word N) (f h : Word (N+r) → ℝ) (u d C s₀ P : ℝ) : Prop :=
  ∃ A s : ℝ, 0 ≤ A ∧ s₀ ≤ s ∧
    (∀ y : Word r, |f (Fin.append x y) - A * signal (wt x) (wt y) s| ≤ A * eps s₀) ∧
    (∀ y : Word r, |h (Fin.append x y) - A * signal (wt x) (wt y) s| ≤ A * eps s₀) ∧
    (u + d ≤ (wt x : ℝ) / ↑(N+r) →
      exp (↑(N+r) * (-(C * ((wt x : ℝ) / ↑(N+r) - u)^2))) ≤
        P * (volume (N+r) (wt x) * A) ∧
      ∀ y : Word r, |(U f + J h) (Fin.append x y) - (-8) * (A * signal (wt x) (wt y) s)| ≤
        A * eps s₀)

/-- There is no sign requirement outside the saddle range. -/
def ScalarBounds (N r : ℕ) (f h : Word (N+r) → ℝ) (u d ρ σ C s₀ P : ℝ) : Prop :=
  ∀ x : Word N,
    let t := (wt x : ℝ) / ↑(N+r)
    (t ≤ u + ρ → ShiftBounds x f h P ∧ SaddleBounds x f h u d C s₀ P) ∧
    (u + ρ < t → ShiftBounds x f h (P * exp (↑(N+r) * (-σ))))

private lemma choose_upper {i : ℕ} (hi : i ≤ N) (r : ℕ) :
    (N + r).choose i ≤ (N + r)^r * N.choose i := by
  induction r with
  | zero => simp
  | succ r ih =>
    have step : (N+r+1).choose i ≤ (N+r).choose i * (N+r+1) := by
      rw [Nat.choose_mul_succ_eq]
      exact Nat.le_mul_of_pos_right _ (by omega)
    calc
      _ ≤ (N+r).choose i * (N+r+1) := step
      _ ≤ ((N+r+1)^r * N.choose i) * (N+r+1) := by
        exact Nat.mul_le_mul_right _ (ih.trans
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) r)))
      _ = (N + r.succ)^r.succ * N.choose i := by
        rw [pow_succ]
        exact mul_right_comm _ _ _

private lemma volume_le (x : Word N) (hr : r ≤ 6) (hn : 1 ≤ N+r) :
    volume (N+r) (wt x) ≤ (↑(N+r) : ℝ)^6 * layerSize N x := by
  have h : (N+r).choose (wt x) ≤ (N+r)^6 * N.choose (wt x) := by
    refine (choose_upper (Tail.weight_bound x) r).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn hr)
  unfold volume layerSize
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)

private lemma layer_le_volume (x : Word N) (r : ℕ) :
    layerSize N x ≤ volume (N+r) (wt x) := by
  unfold layerSize volume
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_add N r (wt x)) (by positivity)

def contracted (N r : ℕ) (f h : Word (N+r) → ℝ) : DualPair N :=
  (contract (U (p r)) f, contract (J (p r)) h)

/-- All three suffix measures have total mass at most one. -/
private lemma contract_le {w : Word r → ℝ} (hw : ∀ y, 0 < w y) (hw' : ∑ y, w y ≤ 1)
    (hP : 0 ≤ P) (hf : ∀ y : Word r, volume (N+r) (wt x) * |f (Fin.append x y)| ≤ P) :
    |layerSize N x * contract w f x| ≤ P := by
  rw [contract, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ y, w y * P := by
      apply Finset.sum_le_sum
      intro y _
      rw [abs_mul, abs_of_pos (layerSize_pos _ _), abs_mul, abs_of_pos (hw y), mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (layer_le_volume x r) (abs_nonneg _)).trans (hf y)) (hw y).le
    _ ≤ P := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left hP hw'

private lemma margin_eq (f h : Word (N+r) → ℝ) (L : ℕ) (x : Word N) :
    weightedEntry (layerSize N) L (contracted N r f h) x .margin =
      layerSize N x * (-(contract (p r) (U f + J h) x + contract (U (p r)) f x / L)) := by
  rw [← dual_contract]
  rfl

private lemma entry_lower (hL : 2 ≤ L) (hP : 0 ≤ P) (hs : ShiftBounds x f h P) (j : SignedEntry) :
    -(2 * P) ≤ weightedEntry (layerSize N) L (contracted N r f h) x j := by
  have hf := contract_le (x := x) (f := f) Up_pos (sum_Up r) hP (fun y => (hs y).1)
  cases j with
  | first => exact (neg_le_neg (by linarith : P ≤ 2 * P)).trans (abs_le.mp hf).1
  | second =>
    have hh := contract_le (x := x) (f := h) Jp_pos (sum_Jp r).le hP (fun y => (hs y).2.1)
    exact (neg_le_neg (by linarith : P ≤ 2 * P)).trans (abs_le.mp hh).1
  | margin =>
    have hg := contract_le (x := x) (f := U f + J h) p_pos (sum_p r).le hP (fun y => (hs y).2.2)
    have hl : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    rw [margin_eq, mul_neg, mul_add, ← mul_div_assoc, neg_le_neg_iff]
    have hdiv := div_le_div_of_nonneg_right (abs_le.mp hf).2 (zero_le_one.trans hl)
    linarith only [(abs_le.mp hg).2, hdiv, div_le_self hP hl]

private lemma saddle_sign {Q : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 6)
    (hL : 2 ≤ L) (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ 1) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hscale : P * (↑(N+r) : ℝ)^6 ≤ Q * eps s₀) (hs : SaddleBounds x f h u d C s₀ P)
    (j : SignedEntry) :
    (j ≠ .margin → 0 ≤ weightedEntry (layerSize N) L (contracted N r f h) x j) ∧
    (u + d ≤ (wt x : ℝ) / ↑(N+r) →
      exp (↑(N+r) * (-(C * ((wt x : ℝ) / ↑(N+r) - u)^2))) ≤
        Q * weightedEntry (layerSize N) L (contracted N r f h) x j) := by
  obtain ⟨A, s, hA, hs, hf, hh, hneg⟩ := hs
  have hsign (hcase : j ≠ .margin ∨ u + d ≤ (wt x : ℝ) / ↑(N+r)) :
      layerSize N x * (A * eps s₀) ≤ weightedEntry (layerSize N) L (contracted N r f h) x j := by
    cases j with
    | first =>
      exact mul_le_mul_of_nonneg_left (first_bound hr hr' hs₀ hs₁ hs hA hf) (layerSize_pos _ _).le
    | second =>
      exact mul_le_mul_of_nonneg_left (second_bound hr hr' hs₀ hs₁ hs hA hh) (layerSize_pos _ _).le
    | margin =>
      rw [margin_eq]
      have hg := (hneg (hcase.resolve_left (by simp))).2
      exact mul_le_mul_of_nonneg_left (le_neg.mpr (margin_bound hr hr' hs₀ hs₁ hs hA hL hf hg))
        (layerSize_pos _ _).le
  constructor
  · intro hj
    have hl := mul_nonneg (layerSize_pos N x).le (mul_nonneg hA (eps_pos hs₀).le)
    exact hl.trans (hsign (.inl hj))
  intro ht
  calc
    _ ≤ P * (volume (N+r) (wt x) * A) := (hneg ht).1
    _ ≤ P * (((↑(N+r) : ℝ)^6 * layerSize N x) * A) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (volume_le x hr' (by omega)) hA) hP
    _ = (P * (↑(N+r) : ℝ)^6) * (layerSize N x * A) := by ring
    _ ≤ (Q * eps s₀) * (layerSize N x * A) :=
      mul_le_mul_of_nonneg_right hscale (mul_nonneg (layerSize_pos _ _).le hA)
    _ = Q * (layerSize N x * (A * eps s₀)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsign (.inr ht)) hQ

/-- The loss in both directions is enlarged by a constant and six powers
of the length. The exponential gap σ itself is unchanged by contraction. -/
theorem contract_bounds {B : ℝ} {k : ℕ} (hr : 1 ≤ r) (hr' : r ≤ 6) (hL : 2 ≤ L)
    (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ 1) (hB : 0 < B)
    (hscalar : ScalarBounds N r f h u d ρ σ C s₀ (B * (↑(N+r) : ℝ)^k)) :
    PaddedBounds (N+r) (layerSize N) L u d ρ σ C
      ((2 * B / eps s₀) * (↑(N+r) : ℝ)^(k+6)) (contracted N r f h) := by
  let n : ℝ := ↑(N+r)
  let P := B * n ^ k
  let Q := (2 * B / eps s₀) * n ^ (k+6)
  have he := eps_pos hs₀
  have he' : eps s₀ ≤ 1 := by unfold eps; linarith
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast (show 1 ≤ N+r by omega)
  have hP : 0 ≤ P := by unfold P; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hfactor : Q * eps s₀ = 2 * P * n ^ 6 := by
    unfold Q P
    rw [mul_right_comm, div_mul_cancel₀ _ he.ne', pow_add]
    ring
  have hscale : P * n^6 ≤ Q * eps s₀ := by
    rw [hfactor]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hmajor : 2 * P ≤ Q := by
    calc
      _ ≤ 2 * P * n^6 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hn)
      _ = Q * eps s₀ := hfactor.symm
      _ ≤ Q := mul_le_of_le_one_right hQ he'
  intro x j
  constructor
  · intro ht
    obtain ⟨hb, hs⟩ := (hscalar x).1 ht
    exact ⟨(neg_le_neg hmajor).trans (entry_lower hL hP hb j),
      saddle_sign hr hr' hL hs₀ hs₁ hP hQ hscale hs j⟩
  · intro ht
    have htail := (hscalar x).2 ht
    refine le_trans ?_ (entry_lower hL (mul_nonneg hP (exp_pos _).le) htail j)
    rw [neg_le_neg_iff, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hmajor (exp_pos _).le

/-- Scalar saddle and tail estimates at the next strictly larger multiple
of six. All constants except b, ρ, σ, C can depend on u and d. -/
def ScalarProfiles : Prop :=
  ∃ b ρ σ C : ℝ, tailThreshold < b ∧ 0 < ρ ∧ 0 < σ ∧ 0 < C ∧
    ∀ u ∈ Icc delta b, ∀ d ∈ Ioo (0 : ℝ) ρ,
      ∃ s₀ B : ℝ, 0 < s₀ ∧ s₀ ≤ 1 ∧ 0 < B ∧ ∃ k : ℕ,
        ∀ᶠ N : ℕ in atTop, ∃ f h : Word (N + extra N) → ℝ,
          ScalarBounds N (extra N) f h u d ρ σ C s₀ (B * (↑(N + extra N) : ℝ)^k)

/-- The local part of the assembly hypothesis uses the original layer size. -/
theorem of_scalar_profiles (h : ScalarProfiles) : LocalProfiles layerSize := by
  obtain ⟨b, ρ, σ, C, hb, hρ, hσ, hC, htest⟩ := h
  apply of_padded_bounds hb hρ hσ hC
  intro u hu d hd
  obtain ⟨s₀, B, hs₀, hs₁, hB, k, hall⟩ := htest u hu d hd
  have he := eps_pos hs₀
  refine ⟨2 * B / eps s₀, by positivity, k + 6, ?_⟩
  filter_upwards [hall] with N hN
  obtain ⟨f, h, hscalar⟩ := hN
  obtain ⟨hr, hr'⟩ := extra_bounds N
  refine ⟨N + extra N, ⟨by omega, by omega⟩, ?_⟩
  intro L hL
  exact ⟨_, contract_bounds hr hr' hL hs₀ hs₁ hB hscalar⟩

end Copositive.Paper10.Local
