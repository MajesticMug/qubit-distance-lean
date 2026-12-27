import Copositive.Paper10.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A short frequency window for the qubit tail test

A quadratic taper gives an explicit subeigenvector. Neither a spectral
existence theorem nor an asymptotic eigenvalue estimate is needed.
Only the 4096 layers just above ⌊.18899 n⌋ are used.
-/

noncomputable section

namespace Copositive.Paper10.Tail

def start (n : ℕ) : ℕ := 18899 * n / 100000

private def taper (j : ℝ) : ℝ := max 0 (j * (4097 - j))

private def ratio : ℝ := 2787 / 10000

def coeff (n i : ℕ) : ℝ := ratio ^ i * taper (i - (start n : ℝ))

theorem coeff_nonneg (n i : ℕ) : 0 ≤ coeff n i := by
  exact mul_nonneg (by unfold ratio; positivity) (le_max_left _ _)

theorem coeff_first_pos (n : ℕ) : 0 < coeff n (start n + 1) := by
  unfold coeff
  apply mul_pos (by unfold ratio; positivity)
  norm_num [taper]

private theorem taper_support (n i : ℕ) (h : coeff n i ≠ 0) :
    start n + 1 ≤ i ∧ i ≤ start n + 4096 := by
  have hp : 0 < (i - (start n : ℝ)) * (4097 - (i - (start n : ℝ))) := by
    by_contra! hneg
    exact h (by simp [coeff, taper, max_eq_left hneg])
  constructor
  · by_contra! hlt
    have hi : (i : ℝ) ≤ start n := by exact_mod_cast Nat.le_of_lt_succ hlt
    exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  · by_contra! hlt
    have hi : (start n : ℝ) + 4097 ≤ i := by exact_mod_cast (show start n + 4097 ≤ i by omega)
    exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))

theorem coeff_support {n i : ℕ} (hn : 409600000 ≤ n) (h : coeff n i ≠ 0) :
    18899 * n ≤ 100000 * i ∧ 1000 * i ≤ 189 * n := by
  obtain ⟨hl, hu⟩ := taper_support n i h
  unfold start at hl hu
  omega

private theorem taper_sum (j : ℝ) (hl : 1 ≤ j) (hu : j ≤ 4096) :
    (2 - 2 / 4096) * taper j ≤ taper (j - 1) + taper (j + 1) := by
  have hp : 4096 ≤ j * (4097 - j) := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  unfold taper
  rw [max_eq_right (show 0 ≤ j * (4097 - j) by linarith)]
  refine le_trans ?_ (add_le_add (le_max_right _ _) (le_max_right _ _))
  linarith

private theorem taper_estimate {n i j : ℝ} (hn : 0 ≤ n)
    (hl : 18899 * n ≤ 100000 * i) (hu : 1000 * i ≤ 189 * n)
    (hj : 1 ≤ j) (hk : j ≤ 4096) :
    17334 / 10000 * n * taper j ≤
      i / ratio * taper (j - 1) + 2 * i * taper j + 3 * (n - i) * ratio * taper (j + 1) := by
  have hm : 678 / 1000 * n ≤ i / ratio := by unfold ratio; linarith
  have hp : 678 / 1000 * n ≤ 3 * (n - i) * ratio := by unfold ratio; linarith
  have ht (k : ℝ) : 0 ≤ taper k := le_max_left _ _
  have hs : 17334 / 10000 * n ≤ 678 / 1000 * n * (2 - 2 / 4096) + 2 * i := by linarith
  linarith only [mul_le_mul_of_nonneg_right hm (ht (j - 1)), mul_le_mul_of_nonneg_right hp (ht (j + 1)),
    mul_le_mul_of_nonneg_right hs (ht j), mul_le_mul_of_nonneg_left (taper_sum j hj hk) hn]

/-- The radial action of the single-letter Hamming adjacency matrix. -/
def radialAdj (n : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  i * f (i - 1) + 2 * i * f i + 3 * (n - (i : ℝ)) * f (i + 1)

theorem subeigenvector {n i : ℕ} (hn : 409600000 ≤ n) (hi : i ≤ n) :
    17334 / 10000 * n * coeff n i ≤ radialAdj n (coeff n) i := by
  unfold radialAdj
  by_cases hz : coeff n i = 0
  · rw [hz, mul_zero, mul_zero, add_zero]
    have h : (i : ℝ) ≤ n := by exact_mod_cast hi
    exact add_nonneg (mul_nonneg (by positivity) (coeff_nonneg _ _))
      (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h)) (coeff_nonneg _ _))
  obtain ⟨hl, hu⟩ := coeff_support hn hz
  obtain ⟨hj, hk⟩ := taper_support n i hz
  have hj' : (start n : ℝ) + 1 ≤ i := by exact_mod_cast hj
  have hk' : (i : ℝ) ≤ start n + 4096 := by exact_mod_cast hk
  have h := taper_estimate (n := n) (i := i) (j := i - (start n : ℝ))
    (by positivity) (by exact_mod_cast hl) (by exact_mod_cast hu) (by linarith) (by linarith)
  have hr : ratio ≠ 0 := by unfold ratio; norm_num
  have hp : ratio ^ (i - 1) = ratio ^ i / ratio := by
    rw [eq_div_iff hr, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ i)]
  unfold coeff
  rw [hp, pow_succ, Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one, Nat.cast_add, Nat.cast_one,
    show (i : ℝ) - 1 - start n = i - (start n : ℝ) - 1 by ring,
    show (i : ℝ) + 1 - start n = i - (start n : ℝ) + 1 by ring]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ ratio ^ i by unfold ratio; positivity)]

end Copositive.Paper10.Tail
