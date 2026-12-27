import Copositive.Paper10.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The two excluded regions

The divided difference is supplied as a separate number because the input
interval contains the point where the quotient would be undefined. The
radial comparison below applies throughout the filled curve, including the
negative ray. No regularity of the polar function is needed here.
-/

noncomputable section

namespace Copositive.Paper10.Contour

open Complex

def ell : ℝ := delta / (3 - 3 * delta)
def kappa : ℝ := (1 - ell) / (1 + 3 * ell)
def tau (s : ℂ) : ℂ := (1 - s) / (1 + 3 * s)

def radius (q : ℝ → ℝ) (w : ℝ) : ℝ := q w / (3 - 3 * q w)
def angleW (s : ℂ) : ℝ := (s.im / ‖s‖) ^ 2

/-- The radial part of (A), including the removable quotient at zero. -/
structure PolarBounds (q : ℝ → ℝ) : Prop where
  range : ∀ w ∈ Set.Icc (0 : ℝ) 1, 14/100 < radius q w ∧ radius q w < 22/100
  slope : ∀ w ∈ Set.Icc (0 : ℝ) 1, ∃ a : ℝ,
    q w - delta = w * a ∧ 0 < a ∧ a < 1/10 ∧
    (1 + 54/100 * (radius q w + ell)) * a / (q w * (1 - delta)) < 1/2

theorem delta_bounds : 30/100 < delta ∧ delta < 302/1000 := by
  norm_num [delta]

theorem ell_bounds : 14/100 < ell ∧ ell < 15/100 := by
  norm_num [ell, delta]

theorem kappa_bounds : 59/100 < kappa ∧ kappa < 60/100 := by
  norm_num [kappa, ell, delta]

theorem kappa_eq : kappa = 1 - 4 * delta / 3 := by
  norm_num [kappa, ell, delta]

theorem tau_im (s : ℂ) : (tau s).im = -4 * s.im / normSq (1 + 3 * s) := by
  simp [tau, Complex.div_im]
  ring

theorem tau_re (s : ℂ) :
    (tau s).re = (1 + 2 * s.re - 3 * ‖s‖ ^ 2) / normSq (1 + 3 * s) := by
  simp [tau, Complex.div_re, Complex.sq_norm, normSq_apply]
  ring

theorem angleW_mem (s : ℂ) : angleW s ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).mpr (abs_im_div_norm_le_one _)⟩

theorem angleW_half (s : ℂ) : angleW s / 2 ≤ 1 - s.re / ‖s‖ := by
  by_cases hs : s = 0
  · norm_num [angleW, hs]
  have h : (s.re / ‖s‖) ^ 2 + angleW s = 1 := by
    unfold angleW
    have hn := norm_ne_zero_iff.mpr hs
    field_simp
    linarith [sq_norm_sub_sq_re s]
  nlinarith [sq_nonneg (1 - s.re / ‖s‖)]

variable {q : ℝ → ℝ} {s : ℂ}

theorem PolarBounds.q_bounds (hq : PolarBounds q) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    delta ≤ q w ∧ q w < 1 := by
  obtain ⟨a, he, ha, ha', -⟩ := hq.slope w hw
  constructor
  · linarith [mul_nonneg hw.1 ha.le]
  · nlinarith [hw.2, delta_bounds.2]

theorem PolarBounds.at_zero (hq : PolarBounds q) : radius q 0 = ell := by
  obtain ⟨a, he, -⟩ := hq.slope 0 ⟨le_rfl, zero_le_one⟩
  unfold radius ell
  rw [show q 0 = delta by linarith]

theorem PolarBounds.chord (hq : PolarBounds q) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    (1 + 54/100 * (radius q w + ell)) * (radius q w - ell) ≤ radius q w * (w/2) ∧
    (0 < w → (1 + 54/100 * (radius q w + ell)) * (radius q w - ell) < radius q w * (w/2)) := by
  obtain ⟨a, he, -, -, h⟩ := hq.slope w hw
  have hS : 0 < radius q w := by linarith [(hq.range w hw).1]
  have hq' : 0 < q w := by linarith [(hq.q_bounds hw).1, delta_bounds.1]
  have hd : 0 < 1 - delta := by linarith [delta_bounds.2]
  have hu : 0 < 3 - 3 * q w := by linarith [(hq.q_bounds hw).2]
  have ht : 0 < 3 - 3 * delta := by linarith
  have hr : radius q w - ell = radius q w * ((q w - delta) / (q w * (1 - delta))) := by
    have hlt : 0 < 1 - q w := by linarith
    unfold radius ell
    field_simp
    ring
  rw [hr, he]
  have e : (1 + 54 / 100 * (radius q w + ell)) * (radius q w * (w * a / (q w * (1 - delta)))) =
      radius q w * w * ((1 + 54/100 * (radius q w + ell)) * a / (q w * (1 - delta))) := by ring
  rw [e, show radius q w * (w / 2) = radius q w * w * (1 / 2) by ring]
  exact ⟨mul_le_mul_of_nonneg_left h.le (mul_nonneg hS.le hw.1),
    fun hw' => mul_lt_mul_of_pos_left h (mul_pos hS hw')⟩

private def A : ℝ := 2 + 6 * kappa ^ 2
private def B : ℝ := 9 * kappa ^ 2 - 1

private theorem constants : 0 < A ∧ 0 < B ∧ B ≤ A * (54/100) ∧
    1 - kappa ^ 2 = A * ell + B * ell ^ 2 := by
  norm_num [A, B, kappa, ell, delta]

private def gap (r c : ℝ) : ℝ := 1 - kappa ^ 2 - A * r * c - B * r ^ 2

private theorem gap_boundary (hq : PolarBounds q) (s : ℂ) :
    0 ≤ gap (radius q (angleW s)) (s.re / ‖s‖) := by
  let r := radius q (angleW s)
  have hw := angleW_mem s
  obtain ⟨hA, -, hB, e⟩ := constants
  have hr : 0 < r := by dsimp [r]; linarith [(hq.range _ hw).1]
  have hl : ell ≤ r := by
    have hq' := hq.q_bounds hw
    unfold ell
    dsimp [r, radius]
    rw [div_le_div_iff₀ (by linarith [delta_bounds.2]) (by linarith [hq'.2])]
    linarith [hq'.1]
  have h₁ : (1 + 54/100 * (r + ell)) * (r - ell) ≤ r * (1 - s.re / ‖s‖) :=
    (hq.chord hw).1.trans (mul_le_mul_of_nonneg_left (angleW_half _) hr.le)
  have h₂ := mul_le_mul_of_nonneg_right hB
    (mul_nonneg (show 0 ≤ r + ell by linarith [ell_bounds.1]) (sub_nonneg.mpr hl))
  change 0 ≤ 1 - kappa ^ 2 - A * r * (s.re / ‖s‖) - B * r ^ 2
  linarith only [e, h₂, mul_le_mul_of_nonneg_left h₁ hA.le]

private theorem gap_interior (hq : PolarBounds q) (hs : ‖s‖ ≤ radius q (angleW s)) :
    0 ≤ gap ‖s‖ (s.re / ‖s‖) := by
  let r := radius q (angleW s)
  obtain ⟨hA, hB, -, e⟩ := constants
  have hl : 0 < ell := by linarith [ell_bounds.1]
  have hr : 0 < r := by dsimp [r]; linarith [(hq.range _ (angleW_mem s)).1]
  have h := mul_nonneg (sub_nonneg.mpr hs)
    (show 0 ≤ A * ell + B * ell ^ 2 + B * ‖s‖ * r by positivity)
  have h' := mul_nonneg (norm_nonneg s) (gap_boundary hq s)
  apply nonneg_of_mul_nonneg_left _ hr
  change 0 ≤ (1 - kappa ^ 2 - A * ‖s‖ * (s.re / ‖s‖) - B * ‖s‖ ^ 2) * r
  change 0 ≤ (r - ‖s‖) * _ at h
  change 0 ≤ ‖s‖ * (1 - kappa ^ 2 - A * r * (s.re / ‖s‖) - B * r ^ 2) at h'
  linear_combination h + h' - (r - ‖s‖) * e

theorem tau_den_pos (hs : ‖s‖ < 22/100) : 0 < normSq (1 + 3 * s) := by
  rw [normSq_pos]
  intro h
  have hh := congrArg Complex.re h
  simp at hh
  linarith [(abs_le.mp (abs_re_le_norm s)).1]

theorem tau_re_pos (hs : ‖s‖ < 22/100) : 0 < (tau s).re := by
  rw [tau_re]
  apply div_pos _ (tau_den_pos hs)
  nlinarith [(abs_le.mp (abs_re_le_norm s)).1, norm_nonneg s]

/-- The translate of the entire polar region misses the open disk of radius κ. -/
theorem PolarBounds.translated (hq : PolarBounds q) (hs : ‖s‖ ≤ radius q (angleW s)) :
    kappa ≤ ‖tau s‖ := by
  by_cases h : s = 0
  · simp [h, tau]
    linarith [kappa_bounds.2]
  have hd := tau_den_pos (hs.trans_lt (hq.range _ (angleW_mem s)).2)
  suffices kappa ^ 2 ≤ ‖tau s‖ ^ 2 by nlinarith [norm_nonneg (tau s)]
  rw [Complex.sq_norm, tau, normSq_div, le_div_iff₀ hd]
  have hg := gap_interior hq hs
  have he : ‖s‖ * (s.re / ‖s‖) = s.re := by
    have hn := norm_ne_zero_iff.mpr h
    field_simp
  unfold gap A B at hg
  rw [mul_assoc _ ‖s‖, he, Complex.sq_norm, normSq_apply] at hg
  simp [normSq_apply]
  linarith only [hg]

end Copositive.Paper10.Contour
