import Copositive.Paper10.Padding
import Mathlib.Tactic.Linarith

/-!
# Quantitative signs after padding

A suffix of weight zero or one makes the total weight odd. Its leading
contribution alone pays for the errors on all suffixes, uniformly for
one through six appended letters. The leading term in the negative test
has coefficient -8, so even the upper bound 4 for the change of measure
leaves room for the correction from the first multiplier.
-/

noncomputable section

namespace Copositive.Paper10.Padding

variable {N r L : ℕ} {A s₀ s : ℝ} {x : Word N} {f h g : Word (N + r) → ℝ}

/-- The relative tolerance and a common lower bound after contraction. -/
def eps (s₀ : ℝ) : ℝ := s₀ / (4 * 20 ^ 6)

theorem eps_pos (h : 0 < s₀) : 0 < eps s₀ := by
  unfold eps
  positivity

/-- The leading geometric term for a suffix of weight b, with odd parity imposed. -/
def signal (i b : ℕ) (s : ℝ) : ℝ := if (i + b) % 2 = 1 then s ^ b else 0

theorem signal_nonneg (i b : ℕ) (hs : 0 ≤ s) : 0 ≤ signal i b s := by
  unfold signal
  split <;> positivity

private theorem signal_witness (hr : 1 ≤ r) (hs₁ : s₀ ≤ 1) (hs : s₀ ≤ s) (i : ℕ) :
    ∃ u : Word r, s₀ ≤ signal i (wt u) s := by
  by_cases hi : i % 2 = 1
  · refine ⟨0, ?_⟩
    simpa [signal, wt, hi] using hs₁
  let k : Fin r := ⟨0, hr⟩
  let u : Word r := fun j => if j = k then 1 else 0
  have hu : wt u = 1 := by
    have hfilter : Finset.univ.filter (fun j => u j ≠ 0) = {k} := by
      ext j
      simp [u]
    rw [wt, hfilter, Finset.card_singleton]
  refine ⟨u, ?_⟩
  simpa [signal, hu, show (i + 1) % 2 = 1 by omega] using hs

private theorem signal_lower (hr : 1 ≤ r) (hr' : r ≤ 6) (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ 1)
    (hs : s₀ ≤ s) (hA : 0 ≤ A) {w : Word r → ℝ} (hw : ∀ u, (1 / 20 : ℝ) ^ r ≤ w u) (i : ℕ) :
    4 * (A * eps s₀) ≤ ∑ u, w u * (A * signal i (wt u) s) := by
  obtain ⟨u, hu⟩ := signal_witness hr hs₁ hs i
  have hmin : (1 / 20 : ℝ) ^ 6 ≤ w u :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr').trans (hw u)
  calc
    4 * (A * eps s₀) = (1 / 20 : ℝ) ^ 6 * (A * s₀) := by unfold eps; ring
    _ ≤ w u * (A * signal i (wt u) s) :=
      mul_le_mul hmin (mul_le_mul_of_nonneg_left hu hA) (by positivity)
        (le_trans (by positivity) hmin)
    _ ≤ ∑ v, w v * (A * signal i (wt v) s) := by
      apply Finset.single_le_sum _ (Finset.mem_univ u)
      intro v _
      exact mul_nonneg (le_trans (by positivity) (hw v))
        (mul_nonneg hA (signal_nonneg _ _ (hs₀.le.trans hs)))

/-- Every extra measure has mass at most one, so contraction does not amplify
a uniform approximation error. -/
private theorem contraction_error {w v : Word r → ℝ} {B : ℝ} (hw : ∀ u, 0 < w u)
    (hw' : ∑ u, w u ≤ 1) (hB : 0 ≤ B)
    (hf : ∀ u : Word r, |f (Fin.append x u) - v u| ≤ B) :
    |contract w f x - ∑ u, w u * v u| ≤ B := by
  rw [contract, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ u, w u * B := by
      apply Finset.sum_le_sum
      intro u _
      rw [← mul_sub, abs_mul, abs_of_pos (hw u)]
      exact mul_le_mul_of_nonneg_left (hf u) (hw u).le
    _ ≤ B := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left hB hw'

theorem first_bound (hr : 1 ≤ r) (hr' : r ≤ 6) (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ 1)
    (hs : s₀ ≤ s) (hA : 0 ≤ A)
    (hf : ∀ u : Word r, |f (Fin.append x u) - A * signal (wt x) (wt u) s| ≤ A * eps s₀) :
    A * eps s₀ ≤ contract (U (p r)) f x := by
  have hB := mul_nonneg hA (eps_pos hs₀).le
  have herr := (abs_le.mp (contraction_error Up_pos (sum_Up r) hB hf)).1
  have hmain := signal_lower hr hr' hs₀ hs₁ hs hA Up_lower (wt x)
  linarith only [hB, herr, hmain]

theorem second_bound (hr : 1 ≤ r) (hr' : r ≤ 6) (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ 1)
    (hs : s₀ ≤ s) (hA : 0 ≤ A)
    (hh : ∀ u : Word r, |h (Fin.append x u) - A * signal (wt x) (wt u) s| ≤ A * eps s₀) :
    A * eps s₀ ≤ contract (J (p r)) h x := by
  have hB := mul_nonneg hA (eps_pos hs₀).le
  have herr := (abs_le.mp (contraction_error Jp_pos (sum_Jp r).le hB hh)).1
  have hmain := signal_lower hr hr' hs₀ hs₁ hs hA Jp_lower (wt x)
  linarith only [hB, herr, hmain]

theorem margin_bound (hr : 1 ≤ r) (hr' : r ≤ 6) (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ 1)
    (hs : s₀ ≤ s) (hA : 0 ≤ A) (hL : 2 ≤ L)
    (hf : ∀ u : Word r, |f (Fin.append x u) - A * signal (wt x) (wt u) s| ≤ A * eps s₀)
    (hg : ∀ u : Word r, |g (Fin.append x u) - (-8) * (A * signal (wt x) (wt u) s)| ≤ A * eps s₀) :
    contract (p r) g x + contract (U (p r)) f x / L ≤ -(A * eps s₀) := by
  have hB := mul_nonneg hA (eps_pos hs₀).le
  have ef := (abs_le.mp (contraction_error Up_pos (sum_Up r) hB hf)).2
  have eg := (abs_le.mp (contraction_error p_pos (sum_p r).le hB hg)).2
  have hmain := signal_lower hr hr' hs₀ hs₁ hs hA p_lower (wt x)
  let v (u : Word r) := A * signal (wt x) (wt u) s
  have hratio : (∑ u, U (p r) u * v u) ≤ 4 * ∑ u, p r u * v u := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u _
    rw [← mul_assoc (4 : ℝ)]
    exact mul_le_mul_of_nonneg_right (Up_le hr' u)
      (mul_nonneg hA (signal_nonneg _ _ (hs₀.le.trans hs)))
  have hgmain : (∑ u, p r u * ((-8) * v u)) = (-8) * ∑ u, p r u * v u := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hfirst : 0 ≤ contract (U (p r)) f x :=
    hB.trans (first_bound hr hr' hs₀ hs₁ hs hA hf)
  have hdiv := div_le_self hfirst (by exact_mod_cast (show 1 ≤ L by omega) : (1 : ℝ) ≤ L)
  dsimp only [v] at hratio hgmain
  rw [hgmain] at eg
  linarith only [hB, ef, eg, hmain, hratio, hdiv]

end Copositive.Paper10.Padding
