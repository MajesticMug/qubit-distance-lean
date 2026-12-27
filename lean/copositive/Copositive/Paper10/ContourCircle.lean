import Copositive.Paper10.ContourBoundary

/-!
# From the unit-circle certificate to the square-root boundary
-/

noncomputable section

namespace Copositive.Paper10.Contour

open Complex

theorem AngularBounds.of_circle {q : ℝ → ℝ} {p : ℂ → ℂ} (h : PolarBounds q)
    (hx : ∀ z : ℂ, ‖z‖ = 1 → ∃ x y : ℝ,
      X p (z * (radius q ((1 - z.re) / 2) : ℂ) ^ 2) = (x : ℂ) + I * z.im * y ∧
      29/100 < x ∧ -(1/1000) < y ∧ y < -(1 / 10 ^ 26)) : AngularBounds q p := by
  refine ⟨h, ?_⟩
  intro s hb
  have hs : 0 < ‖s‖ := by rw [hb]; linarith [(h.range _ (angleW_mem s)).1]
  let z := (s / (‖s‖ : ℂ)) ^ 2
  have hz : ‖z‖ = 1 := by
    unfold z
    rw [norm_pow, norm_div, norm_real, Real.norm_of_nonneg hs.le, div_self hs.ne', one_pow]
  have hw : (1 - z.re) / 2 = angleW s := by
    simp [z, angleW, pow_two]
    field_simp
    linarith [sq_norm_sub_sq_re s]
  have hi : z.im = 2 * (s.re / ‖s‖) * (s.im / ‖s‖) := by
    simp [z, pow_two]
    ring
  have ht : z * (‖s‖ : ℂ) ^ 2 = s ^ 2 := by
    have hh := ofReal_ne_zero.mpr hs.ne'
    unfold z
    field_simp
  obtain ⟨x, y, he, hx, hy, hy'⟩ := hx z hz
  rw [hw, ← hb, ht] at he
  rw [he]
  exact ⟨by simpa, y, by simp [hi], hy, hy'⟩

end Copositive.Paper10.Contour
