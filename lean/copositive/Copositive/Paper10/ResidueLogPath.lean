import Copositive.Paper10.Residue

/-!
# Deforming the coefficient contour

Pulling the differential back by the exponential gives a holomorphic differential
on a half-plane. There it has a primitive, whose increment under one turn is
constant. This works for contours with corners. Only right derivatives and
interval integrability are needed.
-/

noncomputable section

namespace Copositive.Paper10.Residue

open Complex Metric Set MeasureTheory
open scoped Real

/-- A single positive turn in logarithmic coordinates. -/
structure LogPath (w w' : ℝ → ℂ) : Prop where
  continuous : ContinuousOn w (Icc (-π) π)
  left : ∀ θ ∈ Icc (-π) π, (w θ).re < 0
  turn : w π = w (-π) + 2 * π * I
  right : ∀ θ ∈ Ioo (-π) π, HasDerivWithinAt w (w' θ) (Ioi θ) θ
  integrable : IntervalIntegrable w' volume (-π) π

theorem kernel_differentiable (m : ℕ) {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (t : ℂ) (ht : 0 < ‖t‖) (ht1 : ‖t‖ < 1) : DifferentiableAt ℂ (kernel m E) t := by
  have hn := regular ht ht1 (mem_sphere_zero_iff_norm.mpr rfl)
  have hV := (hasDerivAt_residueV hn).differentiableAt
  apply DifferentiableAt.mul _ ((hE _).comp t hV)
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) (pow_ne_zero _ hn)

/-- This involution exchanges the disk and the left half-plane. -/
private def cayley (z : ℂ) := (z + 1) / (z - 1)

private lemma cayley_deriv {z : ℂ} (hz : z - 1 ≠ 0) :
    HasDerivAt cayley (-2 / (z - 1) ^ 2) z := by
  convert! ((hasDerivAt_id' z).add_const 1).div ((hasDerivAt_id' z).sub_const 1) hz using 1
  ring

private lemma cayley_left {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : (cayley z).re < 0 := by
  rw [mem_ball_zero_iff] at hz
  have hne : z - 1 ≠ 0 := sub_ne_zero.mpr (by intro h; norm_num [h] at hz)
  have hs := (sq_lt_sq₀ (norm_nonneg z) zero_le_one).mpr hz
  rw [Complex.sq_norm, normSq_apply] at hs
  rw [cayley, div_re]
  simp only [sub_re, add_re, one_re, sub_im, add_im, one_im, sub_zero, add_zero]
  have hp := Complex.normSq_pos.mpr hne
  rw [← add_div]
  exact div_neg_of_neg_of_pos (by nlinarith) hp

private lemma cayley_disk {z : ℂ} (hz : z.re < 0) : cayley z ∈ ball (0 : ℂ) 1 := by
  have hne : z - 1 ≠ 0 := sub_ne_zero.mpr (by intro h; norm_num [h] at hz)
  rw [mem_ball_zero_iff, cayley, norm_div, div_lt_one (norm_pos_iff.mpr hne)]
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm, normSq_apply, add_re, sub_re, one_re, add_im, sub_im,
    one_im, add_zero, sub_zero]
  linarith

private theorem halfPlane_primitive {F : ℂ → ℂ}
    (hF : ∀ z : ℂ, z.re < 0 → DifferentiableAt ℂ F z) :
    ∃ G : ℂ → ℂ, ∀ z : ℂ, z.re < 0 → HasDerivAt G (F z) z := by
  let f (z : ℂ) := F (cayley z) * (-2 / (z - 1) ^ 2)
  have hd : DifferentiableOn ℂ f (ball 0 1) := by
    intro z hz
    have hn : z - 1 ≠ 0 := sub_ne_zero.mpr (by
      intro h
      simp [h] at hz)
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.mul ((hF _ (cayley_left hz)).comp z (cayley_deriv hn).differentiableAt)
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) (pow_ne_zero _ hn)
  obtain ⟨g, hg⟩ := hd.isExactOn_ball
  refine ⟨g ∘ cayley, fun z hz => ?_⟩
  have hn : z - 1 ≠ 0 := sub_ne_zero.mpr (by intro h; norm_num [h] at hz)
  have hs : cayley z - 1 = 2 / (z - 1) := by
    unfold cayley
    field_simp
    ring
  have hi : cayley (cayley z) = z := by
    rw [cayley, hs, cayley]
    field_simp
    ring
  convert! (hg _ (cayley_disk hz)).comp z (cayley_deriv hn) using 1
  dsimp only [f]
  rw [hi, hs]
  field_simp

private def pullback (f : ℂ → ℂ) (z : ℂ) := exp z * f (exp z)

variable {f G : ℂ → ℂ}

private lemma pullback_differentiable
    (hf : ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < 1 → DifferentiableAt ℂ f t)
    (z : ℂ) (hz : z.re < 0) : DifferentiableAt ℂ (pullback f) z := by
  have he := (Complex.hasDerivAt_exp z).differentiableAt
  have h := hf (exp z) (norm_pos_iff.mpr (exp_ne_zero _)) (by
    rw [norm_exp, Real.exp_lt_one_iff]
    exact hz)
  exact he.mul (h.comp z he)

private lemma increment (hG : ∀ z : ℂ, z.re < 0 → HasDerivAt G (pullback f z) z)
    {x y : ℂ} (hx : x.re < 0) (hy : y.re < 0) :
    G (x + 2 * π * I) - G x = G (y + 2 * π * I) - G y := by
  let d (z : ℂ) := G (z + 2 * π * I) - G z
  have hd (z : ℂ) (hz : z.re < 0) : HasDerivAt d 0 z := by
    have hz' : (z + 2 * π * I).re < 0 := by simpa using hz
    have h := ((hG _ hz').comp z ((hasDerivAt_id' z).add_const (2 * π * I))).sub (hG _ hz)
    simpa only [pullback, Function.comp_def, exp_periodic z, mul_one, sub_self] using! h
  have hopen : IsOpen {z : ℂ | z.re < 0} := isOpen_lt continuous_re continuous_const
  exact hopen.is_const_of_deriv_eq_zero (convex_halfSpace_re_lt 0).isPreconnected
    (f := d) (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun {z} hz => (hd z hz).deriv) hx hy

private lemma circle_increment
    (hf : ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < 1 → DifferentiableAt ℂ f t)
    (hG : ∀ z : ℂ, z.re < 0 → HasDerivAt G (pullback f z) z)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (∮ t in C(0, r), f t) = G (Real.log r + 2 * π * I) - G (Real.log r) := by
  let w (θ : ℝ) : ℂ := Real.log r + θ * I
  have hd (θ : ℝ) : HasDerivAt w I θ := by
    simpa only [ofRealCLM_apply, ofReal_one, one_mul]
      using! ((ofRealCLM.hasDerivAt (x := θ)).mul_const I).const_add (Real.log r : ℂ)
  have he (θ : ℝ) : exp (w θ) = circleMap 0 r θ := by
    rw [show w θ = (Real.log r : ℂ) + θ * I from rfl, exp_add, ← ofReal_exp, Real.exp_log hr]
    simp only [circleMap, zero_add]
  have hc : CircleIntegrable f 0 r := by
    apply ContinuousOn.circleIntegrable hr.le
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    exact (hf z (hz ▸ hr) (hz ▸ hr1)).continuousAt.continuousWithinAt
  have hl (θ : ℝ) : (w θ).re < 0 := by
    simpa [w] using Real.log_neg hr hr1
  have hg (θ : ℝ) : HasDerivAt (G ∘ w) (deriv (circleMap 0 r) θ • f (circleMap 0 r θ)) θ := by
    convert! (hG _ (hl θ)).scomp θ (hd θ) using 1
    rw [deriv_circleMap, pullback, he, smul_eq_mul, smul_eq_mul]
    ring
  rw [circleIntegral, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hg θ) hc.out]
  simp only [w, Function.comp_apply, ofReal_mul, ofReal_ofNat, ofReal_zero, zero_mul, add_zero]

/-- The contour may have corners and need not share its starting radius with the circle. -/
theorem integral_logPath
    (hf : ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < 1 → DifferentiableAt ℂ f t)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {w w' : ℝ → ℂ} (hw : LogPath w w') :
    (∮ t in C(0, r), f t) = ∫ θ in -π..π, w' θ * (exp (w θ) * f (exp (w θ))) := by
  have hF := pullback_differentiable hf
  obtain ⟨G, hG⟩ := halfPlane_primitive hF
  have hπ : -π ≤ π := neg_le_self Real.pi_pos.le
  have hc : ContinuousOn (G ∘ w) (Icc (-π) π) := by
    intro θ hθ
    exact (hG _ (hw.left θ hθ)).continuousAt.comp_continuousWithinAt (hw.continuous θ hθ)
  have hd : ∀ θ ∈ Ioo (-π) π, HasDerivWithinAt (G ∘ w)
      (w' θ * (exp (w θ) * f (exp (w θ)))) (Ioi θ) θ := by
    intro θ hθ
    exact (hG _ (hw.left θ (Ioo_subset_Icc_self hθ))).scomp_hasDerivWithinAt θ (hw.right θ hθ)
  have hint : IntervalIntegrable (fun θ => w' θ * (exp (w θ) * f (exp (w θ)))) volume (-π) π := by
    apply hw.integrable.mul_continuousOn
    rw [uIcc_of_le hπ]
    intro θ hθ
    exact (hF _ (hw.left θ hθ)).continuousAt.comp_continuousWithinAt (hw.continuous θ hθ)
  rw [circle_increment hf hG hr hr1, intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    hπ hc hd hint, Function.comp_apply, Function.comp_apply, hw.turn]
  exact increment hG (by simpa using Real.log_neg hr hr1) (hw.left _ (left_mem_Icc.mpr hπ))

private lemma radius_independent
    (hf : ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < 1 → DifferentiableAt ℂ f t)
    {r s : ℝ} (hr : 0 < r) (hr1 : r < 1) (hs : 0 < s) (hs1 : s < 1) :
    (∮ t in C(0, r), f t) = ∮ t in C(0, s), f t := by
  obtain ⟨G, hG⟩ := halfPlane_primitive (pullback_differentiable hf)
  rw [circle_increment hf hG hr hr1, circle_increment hf hG hs hs1]
  exact increment hG (by simpa using Real.log_neg hr hr1) (by simpa using Real.log_neg hs hs1)

/-- The coefficient depends only on the winding, including at essential singularities. -/
theorem residueLayer_radius (m k : ℕ) {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    {r s : ℝ} (hr : 0 < r) (hr1 : r < 1) (hs : 0 < s) (hs1 : s < 1) :
    residueLayer m E r k = residueLayer m E s k := by
  have h (t : ℂ) (ht : 0 < ‖t‖) (ht1 : ‖t‖ < 1) :
      DifferentiableAt ℂ (fun z => kernel m E z * atom k z) t := by
    apply DifferentiableAt.mul (kernel_differentiable _ hE t ht ht1)
    unfold atom
    split <;> fun_prop
  unfold residueLayer
  rw [radius_independent h hr hr1 hs hs1]

end Copositive.Paper10.Residue
