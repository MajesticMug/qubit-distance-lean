import Copositive.Paper10.Code
import Copositive.Paper10.Transforms
import Copositive.Paper10.Gluing
import Mathlib.Tactic.Linarith

/-!
# Shadow constraints and exclusion by a dual test

No symmetry, growth of dimension or lower bound on rate enters the argument.
-/

noncomputable section

namespace Copositive.Paper10

open Filter

variable {n L d : ℕ}

/-- A nonnegative difference of two enumerators, with a strict normalization at zero. -/
structure Shadow (L d : ℕ) (z : Word n → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ z x
  gap : ∀ x, wt x < d → z x = 0
  ordinary : ∀ x, 0 ≤ U z x + z x / L
  strict : 0 < U z 0 + z 0 / L
  shadow : ∀ x, 0 ≤ J z x

private theorem U_difference (a b : Word n → ℝ) (l : ℝ) :
    U (fun y => l * b y - a y) = fun x => l * U b x - U a x := by
  funext x
  simp only [U, mul_sub, Finset.sum_sub_distrib, sub_div, ← mul_div_assoc, Finset.mul_sum,
    mul_left_comm]

private theorem J_difference (a b : Word n → ℝ) (l : ℝ) :
    J (fun y => l * b y - a y) = fun x => l * J b x - J a x := by
  unfold J
  rw [U_difference]
  have ht : T (fun x => l * U b x - U a x) = fun x => l * T (U b) x - T (U a) x := by
    funext x
    simp only [T, mul_sub, mul_left_comm]
  rw [ht, U_difference]

theorem code_shadow (hL : 2 ≤ L) (hc : IsCode n L d) :
    ∃ z : Word n → ℝ, Shadow L d z := by
  obtain ⟨a, b, ha0, ha, hab, heq, hb, hs⟩ := code_enumerators hL hc
  let z (x : Word n) := (L : ℝ) * U a x - a x
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hp : (0 : ℝ) < L := by linarith
  have hz (x) : z x = b x - a x := by rw [hb]
  have hor (x) : U z x + z x / L = ((L : ℝ) - 1 / L) * a x := by
    unfold z
    rw [U_difference, U_U]
    field_simp
    ring
  have hfac : 0 < (L : ℝ) - 1 / L := sub_pos.mpr ((div_lt_iff₀ hp).mpr (by nlinarith))
  refine ⟨z, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hz]
    exact sub_nonneg.mpr (hab x)
  · intro x hx
    rw [hz, heq x hx, sub_self]
  · intro x
    rw [hor]
    exact mul_nonneg hfac.le (ha x)
  · rw [hor, ha0, mul_one]
    exact hfac
  · intro x
    have hu : J (U a) = U (T a) := by unfold J; rw [U_U]
    have hn : (-1 : ℝ)^n * (-1 : ℝ)^wt x ≤ 1 := by
      rw [← pow_add]
      rcases Nat.even_or_odd (n + wt x) with h | h
      · rw [h.neg_one_pow]
      · rw [h.neg_one_pow]; norm_num
    unfold z
    simp only [J_difference, hu]
    rw [J_eq a]
    change 0 ≤ L * U (T a) x - (-1)^n * ((-1)^wt x * U (T a) x)
    rw [← mul_assoc, ← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr (hn.trans (by linarith : (1 : ℝ) ≤ L))) (hs x)

theorem dual_pairing (z f h : Word n → ℝ) :
    (∑ x, z x * (U f x + J h x + f x / L)) =
    ∑ x, ((U z x + z x / L) * f x + J z x * h x) := by
  simp only [mul_add, add_mul, Finset.sum_add_distrib, ← U_pair, ← J_pair,
    div_mul_eq_mul_div, ← mul_div_assoc]
  ring

theorem Shadow.has_support {z : Word n → ℝ} (hz : Shadow L d z) :
    ∃ x, 0 < z x := by
  by_contra! he
  have hall (x) := le_antisymm (he x) (hz.nonneg x)
  have h := hz.strict
  simp [U, hall] at h

theorem Shadow.exclude {z : Word n → ℝ} (hz : Shadow L d z) {γ : ℝ}
    (test : HasTest n L γ) : (d : ℝ) / n < γ := by
  by_contra! hγ
  obtain ⟨f, h, hf, hh, hsign⟩ := test
  have hneg (x) (hx : 0 < z x) : U f x + J h x + f x / L < 0 := by
    have hd : d ≤ wt x := le_of_not_gt fun ht => hx.ne' (hz.gap x ht)
    exact hsign x (hγ.trans (div_le_div_of_nonneg_right (by exact_mod_cast hd) (by positivity)))
  have hn : ∑ x, z x * (U f x + J h x + f x / L) < 0 := by
    refine Finset.sum_neg' ?_ ?_
    · intro x _
      rcases (hz.nonneg x).eq_or_lt with he | hp
      · rw [← he, zero_mul]
      exact (mul_neg_of_pos_of_neg hp (hneg x hp)).le
    obtain ⟨x, hx⟩ := hz.has_support
    exact ⟨x, Finset.mem_univ x, mul_neg_of_pos_of_neg hx (hneg x hx)⟩
  rw [dual_pairing] at hn
  exact hn.not_ge (Finset.sum_nonneg fun x _ =>
    add_nonneg (mul_nonneg (hz.ordinary x) (hf x)) (mul_nonneg (hz.shadow x) (hh x)))

/-- This is a reduction. The two individual profile estimates are separate obligations. -/
theorem distance_of_profiles (hp : Profiles) : distanceBound IsCode := by
  intro N L d hN hL hc
  apply le_of_forall_gt_imp_ge_of_dense
  intro γ hγ
  apply limsup_le_of_le (isCoboundedUnder_le_of_le _ (x := 0) (fun _ => by positivity))
  filter_upwards [hN.eventually (assemble hγ hp)] with k hk
  obtain ⟨z, hz⟩ := code_shadow (hL k) (hc k)
  exact (hz.exclude (hk _ (hL k))).le

end Copositive.Paper10
