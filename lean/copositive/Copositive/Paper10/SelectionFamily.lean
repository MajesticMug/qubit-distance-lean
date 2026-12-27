import Copositive.Paper10.SelectionMonomials

/-!
# Choosing one threshold for a finite set of exponents

The analytic estimates can be proved separately for each fixed exponential
multiplier. The underlying H, saddle ratio and amplitude are shared.
A finite maximum of polynomial orders changes none of the exponential rates.
-/

noncomputable section

namespace Copositive.Paper10.Selection

open Real Filter Set Local Padding

/-- The common scale at the unshifted center. -/
def AmplitudeBound (n : ℕ) (A s : ℕ → ℝ) (u d ρ C s₀ P : ℝ) : Prop :=
  ∀ i ≤ n, let t := (i : ℝ) / n
    t ≤ u + ρ → 0 ≤ A i ∧ s₀ ≤ s i ∧ s i ≤ 1 ∧
      sample t (s i) ∈ Icc (-10) u ∧ sample t (-s i) ∈ Icc (1/2) 10 ∧
      volume n i * A i ≤ P ∧
      (u + d ≤ t → exp (n * (-(C * (t - u)^2))) ≤ P * (volume n i * A i))

/-- The approximation for one exponent at all admissible shifts, including even layers. -/
def OrdinaryBound (n : ℕ) (H : Word n → ℝ) (A s : ℕ → ℝ) (u ρ ε : ℝ) (j : ℕ) : Prop :=
  ∀ i b : ℕ, i + b ≤ n → b ≤ 6 → (i : ℝ) / n ≤ u + ρ →
    ∀ z : Word n, wt z = i + b →
      |term H j z - leading i b j (i / (n : ℝ)) (A i) (s i)| ≤ A i * ε

/-- For the same exponent, the tail is measured with the unshifted layer volume. -/
def ExteriorBound (n : ℕ) (H : Word n → ℝ) (u ρ σ P : ℝ) (j : ℕ) : Prop :=
  ∀ i b : ℕ, i + b ≤ n → b ≤ 6 → u + ρ < (i : ℝ) / n →
    ∀ z : Word n, wt z = i + b → volume n i * |term H j z| ≤ P * exp (n * (-σ))

/-- An analytic family at multiples of six. Each exponent may have its
own threshold length, leading constant and polynomial order. -/
structure OrdinaryEstimates (H : ∀ m, Word (6*m) → ℝ) (A s : ℕ → ℕ → ℝ)
    (u d ρ σ C s₀ : ℝ) : Prop where
  reflections : ∀ᶠ m : ℕ in atTop, T (H m) = -H m ∧ U (H m) + J (H m) = H m
  amplitude : ∃ B : ℝ, 0 < B ∧ ∃ k : ℕ, ∀ᶠ m : ℕ in atTop,
    AmplitudeBound (6*m) (A m) (s m) u d ρ C s₀ (B * (↑(6*m) : ℝ)^k)
  interior : ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    OrdinaryBound (6*m) (H m) (A m) (s m) u ρ ε j
  exterior : ∀ j : ℕ, ∃ B : ℝ, 0 < B ∧ ∃ k : ℕ, ∀ᶠ m : ℕ in atTop,
    ExteriorBound (6*m) (H m) u ρ σ (B * (↑(6*m) : ℝ)^k) j

variable {N r n : ℕ} {u d ρ σ C s₀ ε P : ℝ} {S : Finset ℕ}

private theorem append_bounds (hr : r ≤ 6) (hlen : N + r = n) {H : Word n → ℝ} {A s : ℕ → ℝ}
    (hH : T H = -H ∧ U H + J H = H) (ha : AmplitudeBound n A s u d ρ C s₀ P)
    (hi : ∀ j ∈ S, OrdinaryBound n H A s u ρ ε j) (he : ∀ j ∈ S, ExteriorBound n H u ρ σ P j) :
    ∃ f : Word (N+r) → ℝ, MonomialBounds N r f u d ρ σ C s₀ P ε S := by
  subst n
  refine ⟨H, hH.1, hH.2, ?_⟩
  intro x
  have hx := Tail.weight_bound x
  have hxy (y : Word r) := Nat.add_le_add hx (Tail.weight_bound y)
  have hy (y : Word r) := (Tail.weight_bound y).trans hr
  constructor
  · intro ht
    obtain ⟨hA, hs, hs', hp, hm, hup, hlo⟩ := ha (wt x) (by omega) ht
    exact ⟨A (wt x), s (wt x), hA, hs, hs', hp, hm, hup, hlo,
      fun y j hj => hi j hj _ _ (hxy y) (hy y) ht _ (wt_append x y)⟩
  · exact fun ht y j hj => he j hj _ _ (hxy y) (hy y) ht _ (wt_append x y)

private theorem common_length : Tendsto (fun N : ℕ => N / 6 + 1) atTop atTop := by
  refine tendsto_atTop.2 (fun m => ?_)
  filter_upwards [eventually_ge_atTop (6*m)] with N hN
  omega

variable {H : ∀ m, Word (6*m) → ℝ} {A s : ℕ → ℕ → ℝ}

theorem OrdinaryEstimates.finite (h : OrdinaryEstimates H A s u d ρ σ C s₀)
    (hε : 0 < ε) (S : Finset ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∃ k : ℕ, ∀ᶠ N : ℕ in atTop, ∃ f : Word (N + extra N) → ℝ,
      MonomialBounds N (extra N) f u d ρ σ C s₀ (B * (↑(N + extra N) : ℝ)^k) ε S := by
  obtain ⟨B, hB, k, ha⟩ := h.amplitude
  choose D hD l he using h.exterior
  let M := B + ∑ j ∈ S, D j
  let K := max k (S.sup l)
  have hB' : B ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (hD j).le)
  have hi : ∀ᶠ m in atTop, ∀ j ∈ S, OrdinaryBound (6*m) (H m) (A m) (s m) u ρ ε j :=
    (eventually_all_finset S).mpr fun j _ => h.interior j ε hε
  have ht : ∀ᶠ m in atTop, ∀ j ∈ S, ExteriorBound (6*m) (H m) u ρ σ (D j * (↑(6*m) : ℝ)^l j) j :=
    (eventually_all_finset S).mpr fun j _ => he j
  refine ⟨M, hB.trans_le hB', K, ?_⟩
  filter_upwards [common_length.eventually h.reflections, common_length.eventually ha,
    common_length.eventually hi, common_length.eventually ht] with N hH hamp hint hext
  let m := N / 6 + 1
  have hn : (1 : ℝ) ≤ ↑(6*m) := by exact_mod_cast (show 1 ≤ 6*m by unfold m; omega)
  rw [show (↑(N + extra N) : ℝ) = ↑(6*m) by rw [padded_length N]]
  refine append_bounds (extra_bounds N).2 (padded_length N) hH ?_ hint ?_
  · have hmajor : B * (↑(6*m) : ℝ)^k ≤ M * (↑(6*m) : ℝ)^K :=
      mul_le_mul hB' (pow_le_pow_right₀ hn (le_max_left _ _)) (by positivity) (hB.trans_le hB').le
    intro i hi t ht
    obtain ⟨ha, hs, hs', hp, hm, hup, hlo⟩ := hamp i hi ht
    have hv : 0 ≤ volume (6*m) i := by unfold volume; positivity
    exact ⟨ha, hs, hs', hp, hm, hup.trans hmajor,
      fun hu => (hlo hu).trans (mul_le_mul_of_nonneg_right hmajor (mul_nonneg hv ha))⟩
  · intro j hj i b hib hb ht z hz
    have hD' : D j ≤ M := (Finset.single_le_sum (f := D) (fun j _ => (hD j).le) hj).trans
      (le_add_of_nonneg_left hB.le)
    have hl : l j ≤ K := (Finset.le_sup (f := l) hj).trans (le_max_right _ _)
    have hmajor : D j * (↑(6*m) : ℝ)^l j ≤ M * (↑(6*m) : ℝ)^K :=
      mul_le_mul hD' (pow_le_pow_right₀ hn hl) (by positivity) (hB.trans_le hB').le
    exact (hext j hj i b hib hb ht z hz).trans (mul_le_mul_of_nonneg_right hmajor (exp_pos _).le)

theorem monomial_profiles {b : ℝ} (hb : tailThreshold < b) (hbρ : b + ρ < 1/2)
    (hρ : 0 < ρ) (hσ : 0 < σ) (hC : 0 < C)
    (htest : ∀ u ∈ Icc delta b, ∀ d ∈ Ioo (0 : ℝ) ρ, ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 1 ∧
      ∃ H A s, OrdinaryEstimates H A s u d ρ σ C s₀) : MonomialProfiles := by
  refine ⟨b, ρ, σ, C, hb, hbρ, hρ, hσ, hC, ?_⟩
  intro u hu d hd
  obtain ⟨s₀, h₀, h₁, H, A, s, h⟩ := htest u hu d hd
  exact ⟨s₀, h₀, h₁, fun _ hε S _ => h.finite hε S⟩

end Copositive.Paper10.Selection
