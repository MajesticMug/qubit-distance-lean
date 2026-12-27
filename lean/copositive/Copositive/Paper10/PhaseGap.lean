import Copositive.Paper10.Curve
import Copositive.Paper10.RateScale

/-!
# Strict comparison on the moving contour

Above the critical radius the contour is the maximum of a circle and
the fixed polar curve. On the circle the direct angular comparison applies.
On the curve use the critical weight comparison followed by the minimum
on the real ray. Only then pass from the weight to the coefficient phase.
-/

noncomputable section

namespace Copositive.Paper10.Contour.OffAxis

open Real Set

variable {ι : Type*} [TopologicalSpace ι] {C : SaddleContour ι}
    {P p : ℂ → ℂ} {q : ℝ → ℝ} {s t θ l : ℝ}

/-- Only the part of the polar curve outside the critical circle is needed. -/
def CurveComparison (q : ℝ → ℝ) (P : ℂ → ℂ) (l s : ℝ) : Prop :=
  ∀ θ, θ ≠ 0 → |θ| ≤ π → s^2 ≤ radius q (polarW θ)^2 →
    logW P l (ray (radius q (polarW θ)^2) θ) < logW P l ((s : ℂ)^2)

theorem comparison (h : Data q P p) (hl : l ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc ell saddleRoot) (hcrit : realX (scaled p l) (s^2) = fraction s) :
    CurveComparison q P l s := fun _ => curve_lt h hs hl hcrit

private theorem minimum (h : Data q P p) (hl : l ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc ell saddleRoot) (hcrit : realX (scaled p l) (s^2) = fraction s)
    (ht : t ∈ Icc (s^2) (kappa^2)) :
    logW P l ((s : ℂ)^2) ≤ logW P l t := by
  have hmem := root_mem hs
  have hs' : 0 ≤ s := by linarith [ell_bounds.1, hs.1]
  rw [← Complex.ofReal_pow]
  exact logW_minimum h.primitive radius_range.1 radius_range.2.2 (h.anti hl) hmem
    (hcrit.trans (fraction_sq hs').symm) ⟨hmem.1.trans ht.1, ht.2⟩

private theorem on_boundary (h : Data q P p)
    (hb : ∀ θ, C.b θ = radius q (polarW θ)^2) (i : ι)
    (ht : ell^2 ≤ C.t i) (θ : ℝ) :
    C.radius i θ = max (C.t i) (radius q (polarW θ)^2) := by
  have h0 : C.b 0 = ell^2 := by simp [hb, polarW, h.angular.at_zero]
  rw [SaddleContour.radius, SaddleContour.arc, h0, max_eq_right (sub_nonpos.mpr ht), sub_zero, hb]

/-- The moving radius is compared to the critical radius only on the
noncircular part. Equality of the radii uses the circular comparison. -/
theorem weight_strict (h : Data q P p) (hb : ∀ θ, C.b θ = radius q (polarW θ)^2)
    (hl : l ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc ell saddleRoot)
    (hcrit : realX (scaled p l) (s^2) = fraction s)
    (hcurve : CurveComparison q P l s) {i : ι} (ht : C.t i ∈ Icc (s^2) (kappa^2))
    (hn : θ ≠ 0) (hθ : |θ| ≤ π) :
    logW P l (C.zeta i θ) < logW P l (C.t i) := by
  have hz : C.zeta i θ = ray (C.radius i θ) θ := by
    rw [C.zeta_eq, ray, mul_comm Complex.I]
  rw [hz, on_boundary h hb i ((root_mem hs).1.trans ht.1)]
  rcases le_total (radius q (polarW θ)^2) (C.t i) with hcircle | harc
  · rw [max_eq_left hcircle]
    exact h.angular.weight_ray_strict h.curve h.slope h.entire h.real h.primitive h.symmetry
      hl hn hθ hcircle ht.2
  · rw [max_eq_right harc]
    exact (hcurve θ hn hθ (ht.1.trans harc)).trans_le (minimum h hl hs hcrit ht)

/-- Input at and below the critical fraction for the uniform angular collar. -/
theorem strict (h : Data q P p) (hb : ∀ θ, C.b θ = radius q (polarW θ)^2)
    {L x : ι → ℝ} {i : ι} (hl : L i ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc ell saddleRoot)
    (hcrit : realX (scaled p (L i)) (s^2) = fraction s)
    (hcurve : CurveComparison q P (L i) s) (ht : C.t i ∈ Icc (s^2) (kappa^2))
    (hx : x i ≤ fraction s) (hn : θ ≠ 0) (hθ : |θ| ≤ π) :
    (C.phase (fun j => potential P (L j)) x i (C.step i θ)).re < 0 := by
  have hs' : 0 < s := by linarith [ell_bounds.1, hs.1]
  have hw := weight_strict h hb hl hs hcrit hcurve ht hn hθ
  rw [logW, logW, C.norm_zeta, Complex.norm_real, Real.norm_of_nonneg (C.pos i).le] at hw
  have hrad : C.t i ≤ C.radius i θ := le_max_left _ _
  have hc := correction_le hs' ht.1 hx hrad
  change (potential P (L i) (C.zeta i θ) - potential P (L i) (C.t i) -
    ((1 - 3 * x i : ℝ) : ℂ) * C.step i θ).re < 0
  rw [Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul]
  have hre : (C.step i θ).re = log (C.radius i θ) - log (C.t i) := by
    simp [SaddleContour.step, log_div (C.pos_radius i θ).ne' (C.pos i).ne']
  rw [hre]
  linarith only [hw, hc]

/-- The interval required for the angular comparison follows from the
two endpoint values of the same strictly decreasing real saddle map. -/
theorem strict_of_inverse (h : Data q P p) (hb : ∀ θ, C.b θ = radius q (polarW θ)^2)
    {L x : ι → ℝ} {i : ι} {lo hi ρ K : ℝ} (hl : L i ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc ell saddleRoot) (hcrit : realX (scaled p (L i)) (s^2) = fraction s)
    (hinv : InverseControl (scaled p (L i)) s lo hi ρ K) (ht : C.t i ∈ Icc lo hi)
    (he : realX (scaled p (L i)) (C.t i) = x i) (hx : 0 ≤ x i) (hxu : x i ≤ fraction s)
    (hn : θ ≠ 0) (hθ : |θ| ≤ π) :
    (C.phase (fun j => potential P (L j)) x i (C.step i θ)).re < 0 := by
  have hlo : s^2 ≤ C.t i := (hinv.anti.le_iff_ge ht hinv.criticalMem).mp (by rwa [he, hcrit])
  have hhi : C.t i ≤ realTau s ^ 2 := (hinv.anti.le_iff_ge hinv.zeroMem ht).mp (by rwa [hinv.zero, he])
  exact strict h hb hl hs hcrit (comparison h hl hs hcrit)
    ⟨hlo, hhi.trans (realTau_saddle hs).2⟩ hxu hn hθ

/-- At a critical saddle the weight can meet its bound only on the
positive ray, where the radius and hence the density are unchanged. -/
theorem contact (h : Data q P p) (hb : ∀ θ, C.b θ = radius q (polarW θ)^2)
    (hl : l ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc ell saddleRoot)
    (hcrit : realX (scaled p l) (s^2) = fraction s)
    (hcurve : CurveComparison q P l s) {i : ι} (ht : C.t i = s^2)
    (hθ : θ ∈ Icc (-π) π) :
    let actual := Rate.weight (C.radius i θ) (exp (potential P l (C.zeta i θ)).re)
    let base := Rate.weight (s^2) (exp (potential P l (s^2 : ℝ)).re)
    actual ≤ base ∧ (actual = base → Rate.density (C.radius i θ) = Rate.density (s^2)) := by
  by_cases hn : θ = 0
  · simp [hn, ht]
  have hm : C.t i ∈ Icc (s^2) (kappa^2) := by
    rw [ht]
    exact left_mem_Icc.mpr (root_mem hs).2
  have hw := weight_strict h hb hl hs hcrit hcurve hm hn (abs_le.mpr hθ)
  have hz : C.zeta i θ ≠ 0 := norm_pos_iff.mp (by rw [C.norm_zeta]; exact C.pos_radius _ _)
  have hc : (C.t i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (C.pos i).ne'
  have he := exp_lt_exp.mpr hw
  rw [← Rate.weight_eq_exp_logW P l hz, ← Rate.weight_eq_exp_logW P l hc,
    C.norm_zeta, Complex.norm_real, Real.norm_of_nonneg (C.pos i).le, ht] at he
  exact ⟨he.le, fun e => (he.ne e).elim⟩

end Copositive.Paper10.Contour.OffAxis
