import Copositive.Paper10.ContourLog

/-!
# Strict angular comparison

At a fixed radius beyond the contour, the entire circular arc from the
positive ray remains beyond it. The upper radial endpoint is included.
-/

noncomputable section

namespace Copositive.Paper10.Contour

open Complex Set
open scoped Real ComplexConjugate

variable {q : ℝ → ℝ} {P p : ℂ → ℂ} {r θ l : ℝ}

theorem polarW_mono : MonotoneOn polarW (Icc 0 π) := by
  intro x hx y hy hxy
  unfold polarW
  linarith [Real.cos_le_cos_of_nonneg_of_le_pi hx.1 hy.2 hxy]

theorem PolarBounds.radius_mono (h : PolarBounds q) (hc : Continuous q)
    (hq : ∀ w ∈ Icc (0 : ℝ) 1, 0 < deriv q w) : MonotoneOn (radius q) (Icc 0 1) := by
  have hm := strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc.continuousOn
    (fun w hw => hq w (interior_subset hw))
  intro x hx y hy hxy
  have he := hm.monotoneOn hx hy hxy
  unfold radius
  rw [div_le_div_iff₀ (by linarith [(h.q_bounds hx).2]) (by linarith [(h.q_bounds hy).2])]
  linarith

theorem AngularBounds.im_ray (h : AngularBounds q p) (hc : Continuous q)
    (hd : Differentiable ℂ p) (hr : ∀ z, conj (p z) = p (conj z))
    (hθ : θ ∈ Ioo (0 : ℝ) π) (hb : radius q (polarW θ) ^ 2 ≤ r) (hu : r ≤ kappa^2) :
    (X p (ray r θ)).im < 0 := by
  have hs : 0 < radius q (polarW θ) := by linarith [(h.range _ (polarW_mem θ)).1]
  have ht : 0 < r := lt_of_lt_of_le (by positivity) hb
  have ha := Real.sqrt_pos_of_pos ht
  have ha' := Real.sq_sqrt ht.le
  have h₁ : 0 ≤ (ray (Real.sqrt r) (θ/2)).re := by
    rw [ray_re]
    apply mul_nonneg ha.le
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, hθ.2], by linarith [hθ.2]⟩
  have h₂ : 0 ≤ (ray (Real.sqrt r) (θ/2)).im := by
    rw [ray_im]
    exact mul_nonneg ha.le (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.1, hθ.2])).le
  have he : ray (Real.sqrt r) (θ/2) ∈ exterior q := by
    apply h.exterior_of_le hc h₁ h₂
    · rw [angleW_ray ha, ray_norm ha.le]
      nlinarith
    · rw [ray_norm ha.le]
      nlinarith [kappa_bounds.1]
  have hi := h.angular hc hd hr he
  rw [ray_square, ha'] at hi
  have hy : 0 < (ray r θ).im := by
    rw [ray_im]
    exact mul_pos ht (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  apply hi.trans_lt
  rw [ray_norm ht.le]
  exact neg_neg_of_pos (div_pos (mul_pos margin_pos hy) (by positivity))

private theorem base_im {t : ℂ} (ht : 0 < t.im) : (X (fun _ => 0) t).im < 0 := by
  have h₁ : 1 - t ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    simp at hi
    linarith
  have he : X (fun _ => 0) t = 1 - (2/3 : ℂ) * (1 - t)⁻¹ := by
    unfold X
    field_simp
    ring
  rw [he]
  simp [inv_im, mul_im]
  have hd := normSq_pos.mpr h₁
  field_simp
  linarith

theorem AngularBounds.scaled_im_ray (h : AngularBounds q p) (hc : Continuous q)
    (hd : Differentiable ℂ p) (hr : ∀ z, conj (p z) = p (conj z))
    (hl : l ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Ioo (0 : ℝ) π)
    (hb : radius q (polarW θ) ^ 2 ≤ r) (hu : r ≤ kappa^2) :
    (X (scaled p l) (ray r θ)).im < 0 := by
  have hs : 0 < radius q (polarW θ) := by linarith [(h.range _ (polarW_mem θ)).1]
  have ht : 0 < r := lt_of_lt_of_le (by positivity) hb
  have h₁ := h.im_ray hc hd hr hθ hb hu
  have h₀ : (X (fun _ => 0) (ray r θ)).im < 0 :=
    base_im (by rw [ray_im]; exact mul_pos ht (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2))
  rw [X_affine, ← ofReal_one, ← ofReal_sub, add_im, im_ofReal_mul, im_ofReal_mul]
  rcases hl.1.eq_or_lt with hz | hz
  · simpa [← hz] using h₀
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl.2) h₀.le)
    (mul_neg_of_pos_of_neg hz h₁)

theorem AngularBounds.potential_strict (h : AngularBounds q p) (hc : Continuous q)
    (hq : ∀ w ∈ Icc (0 : ℝ) 1, 0 < deriv q w)
    (hd : Differentiable ℂ p) (hr : ∀ z, conj (p z) = p (conj z))
    (hP : ∀ z, HasDerivAt P (p z) z) (hPr : ∀ z, conj (P z) = P (conj z))
    (hl : l ∈ Icc (0 : ℝ) 1) (hn : θ ≠ 0) (hθ : |θ| ≤ π)
    (hb : radius q (polarW θ) ^ 2 ≤ r) (hu : r ≤ kappa^2) :
    (potential P l (ray r θ)).re < (potential P l r).re := by
  have hs : 0 < radius q (polarW θ) := by linarith [(h.range _ (polarW_mem θ)).1]
  have ht : 0 < r := lt_of_lt_of_le (by positivity) hb
  have ht' : r < 1 := by nlinarith [kappa_bounds.1, kappa_bounds.2]
  have hd' (x : ℝ) : HasDerivAt (fun y => (potential P l (ray r y)).re)
      (3 * (X (scaled p l) (ray r x)).im) x := by
    simpa using polar_deriv hP l (hasDerivAt_const x r) ht ht'
  have hanti : StrictAntiOn (fun y => (potential P l (ray r y)).re) (Icc 0 |θ|) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun x _ => (hd' x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    have hx' : x ∈ Ioo (0 : ℝ) π := ⟨hx.1, hx.2.trans_le hθ⟩
    have hw := polarW_mono (Ioo_subset_Icc_self hx') ⟨abs_nonneg θ, hθ⟩ hx.2.le
    rw [polarW_abs] at hw
    have hm := h.radius_mono hc hq (polarW_mem x) (polarW_mem θ) hw
    have hx₀ : 0 < radius q (polarW x) := by linarith [(h.range _ (polarW_mem x)).1]
    have hb' : radius q (polarW x) ^ 2 ≤ r := by nlinarith
    rw [(hd' x).deriv]
    exact mul_neg_of_pos_of_neg (by norm_num) (h.scaled_im_ray hc hd hr hl hx' hb' hu)
  have he := hanti (left_mem_Icc.mpr (abs_nonneg θ)) (right_mem_Icc.mpr (abs_nonneg θ)) (abs_pos.mpr hn)
  simp only [ray_zero] at he
  rcases ray_abs r θ with he' | he'
  · rwa [he'] at he
  · rwa [he', potential_re_conj hPr] at he

end Copositive.Paper10.Contour
