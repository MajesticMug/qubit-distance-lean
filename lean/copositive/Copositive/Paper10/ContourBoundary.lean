import Copositive.Paper10.ContourCovariance

/-!
# Quantitative boundary signs

We subtract ε/t from X(t) before propagating the sign. On each curve the
available sign margin absorbs this term, and the correction is real on the
axes of the s-plane. This gives a derivative estimate without a boundary
point lemma.
-/

noncomputable section

namespace Copositive.Paper10.Contour

open Complex

def margin : ℝ := 1 / 10 ^ 31

theorem margin_pos : 0 < margin := by norm_num [margin]

def corrected (p : ℂ → ℂ) (t : ℂ) : ℂ := X p t - (margin : ℂ) * t⁻¹

/-- Only the x and y clauses of (A) are needed in addition to the radial data.
The factor multiplying y is sin(2φ) in Cartesian coordinates. -/
structure AngularBounds (q : ℝ → ℝ) (p : ℂ → ℂ) : Prop extends PolarBounds q where
  values : ∀ s : ℂ, ‖s‖ = radius q (angleW s) →
    29/100 < (X p (s ^ 2)).re ∧ ∃ y : ℝ,
      (X p (s ^ 2)).im = 2 * (s.re / ‖s‖) * (s.im / ‖s‖) * y ∧
      -(1/1000) < y ∧ y < -(1 / 10 ^ 26)

variable {q : ℝ → ℝ} {p : ℂ → ℂ} {s : ℂ}

theorem corrected_im (p : ℂ → ℂ) (t : ℂ) :
    (corrected p t).im = (X p t).im + margin * t.im / ‖t‖ ^ 2 := by
  simp [corrected, inv_im, Complex.sq_norm]
  ring

theorem AngularBounds.original (h : AngularBounds q p) (hb : ‖s‖ = radius q (angleW s))
    (hr : 0 ≤ s.re) (hi : 0 ≤ s.im) : (corrected p (s ^ 2)).im ≤ 0 := by
  obtain ⟨-, y, he, -, hy⟩ := h.values s hb
  have hl : 14/100 < ‖s‖ := by rw [hb]; exact (h.range _ (angleW_mem s)).1
  have hs : 0 < ‖s‖ := by linarith
  have h₁ : margin / ‖s‖ ^ 2 < 1 / 10 ^ 26 := by
    rw [div_lt_iff₀ (by positivity)]
    unfold margin
    nlinarith
  rw [corrected_im, he, norm_pow, pow_two s, mul_im]
  calc
    _ = 2 * s.re * s.im / ‖s‖ ^ 2 * (y + margin / ‖s‖ ^ 2) := by field_simp; ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

private def bracket (r c x y : ℝ) : ℝ :=
  -3 * r ^ 2 + x * (3 * r ^ 2 + 1) + 2 * c * y * (-2 * r + (3 * r ^ 2 - 1) * c)

private theorem bracket_lower {r c x y : ℝ} (hr : 0 < r) (hr' : r < 22/100)
    (hc : |c| ≤ 1) (hx : 29/100 < x) (hy : -(1/1000) < y) (hy' : y < -(1 / 10 ^ 26)) :
    2 * r ^ 2 < bracket r c x y := by
  have h₁ : |2 * c * y| ≤ 2/1000 := by
    rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hya : |y| ≤ 1/1000 := abs_le.mpr ⟨hy.le, by linarith⟩
    nlinarith [abs_nonneg c, abs_nonneg y]
  have h₂ : |-2 * r + (3 * r ^ 2 - 1) * c| ≤ 2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_neg (show (-2 : ℝ) < 0 by norm_num)]
    have h : |3 * r ^ 2 - 1| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    nlinarith [abs_nonneg c, abs_nonneg (3 * r ^ 2 - 1)]
  have h₃ := mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)
  rw [← abs_mul, abs_le] at h₃
  unfold bracket
  nlinarith [h₃.1, mul_nonneg (show 0 ≤ x by linarith) (sq_nonneg r)]

private theorem small_poles (hs : ‖s‖ < 22/100) : 1 - s ≠ 0 ∧ 1 + s ≠ 0 := by
  have hu := abs_le.mp (abs_re_le_norm s)
  constructor <;> intro h <;> have hh := congrArg Complex.re h <;> simp at hh <;> linarith

/-- The displayed bracket in the translated-boundary calculation,
multiplied by the positive radius to remove divisions. -/
private theorem translated_im (hs : s ≠ 0) (hr : ‖s‖ < 22/100) {y : ℝ}
    (he : (X p (s ^ 2)).im = 2 * (s.re / ‖s‖) * (s.im / ‖s‖) * y) :
    4 * (X p (tau s ^ 2)).im * ‖s‖ ^ 2 =
      s.im * bracket ‖s‖ (s.re / ‖s‖) (X p (s ^ 2)).re y := by
  obtain ⟨hp, hm⟩ := small_poles hr
  have hd := normSq_pos.mp (tau_den_pos hr)
  have e := congrArg Complex.im (covariance p hs hp hm hd)
  simp [div_im, he, ← Complex.sq_norm] at e
  have hn := norm_ne_zero_iff.mpr hs
  rw [e]
  unfold bracket
  field_simp
  ring

private theorem translated_correction (hs : ‖s‖ < 22/100) (hi : s.im ≤ 0) :
    s.im / 2 ≤ margin * ((tau s ^ 2)⁻¹).im := by
  have hu := (abs_le.mp (abs_re_le_norm s)).2
  have hd : 1/2 < normSq (1 - s) := by
    simp [normSq_apply]
    nlinarith [sq_nonneg s.im]
  have hd' : 0 < normSq (1 - s) := by linarith
  have e : (tau s)⁻¹.im = 4 * s.im / normSq (1 - s) := by
    rw [tau, inv_div]
    simp [div_im]
    ring
  have e' : (tau s)⁻¹.re = (1 + 2 * s.re - 3 * ‖s‖ ^ 2) / normSq (1 - s) := by
    rw [tau, inv_div]
    simp [div_re, Complex.sq_norm, normSq_apply]
    ring
  have h₁ : (tau s)⁻¹.re ≤ 3 := by rw [e', div_le_iff₀ hd']; nlinarith
  have h₂ : 8 * margin * (tau s)⁻¹.re / normSq (1 - s) ≤ 1/2 := by
    rw [div_le_iff₀ hd']
    unfold margin
    linarith
  rw [← inv_pow, pow_two, mul_im, e]
  calc
    _ = 1/2 * s.im := by ring
    _ ≤ 8 * margin * (tau s)⁻¹.re / normSq (1 - s) * s.im :=
      mul_le_mul_of_nonpos_right h₂ hi
    _ = _ := by ring

theorem AngularBounds.translated_boundary (h : AngularBounds q p) (hb : ‖s‖ = radius q (angleW s))
    (hi : 0 ≤ (tau s).im) : (corrected p (tau s ^ 2)).im ≤ 0 := by
  obtain ⟨hx, y, he, hy, hy'⟩ := h.values s hb
  have hr : 0 < ‖s‖ := by rw [hb]; linarith [(h.range _ (angleW_mem s)).1]
  have hr' : ‖s‖ < 22/100 := by rw [hb]; exact (h.range _ (angleW_mem s)).2
  rw [tau_im, le_div_iff₀ (tau_den_pos hr')] at hi
  have hi' : s.im ≤ 0 := by linarith
  have h₁ := translated_im (norm_pos_iff.mp hr) hr' he
  have h₂ := mul_le_mul_of_nonpos_left
    (bracket_lower hr hr' (abs_re_div_norm_le_one s) hx hy hy').le hi'
  have h₃ : (X p (tau s ^ 2)).im ≤ s.im / 2 := by
    apply le_of_mul_le_mul_right _ (show 0 < ‖s‖ ^ 2 by positivity)
    linarith only [h₁, h₂]
  simpa [corrected, sub_nonpos] using h₃.trans (translated_correction hr' hi')

end Copositive.Paper10.Contour
