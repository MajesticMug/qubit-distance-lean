import Copositive.Paper10.Center
import Copositive.Paper10.RealMinimum

/-!
# Interpolation of the boundary comparison

For a fixed point on the polar arc, choose the first parameter where its
radius is at least the critical radius. Compare against the desired real
point at both parameter endpoints. The difference is affine.
-/

noncomputable section

namespace Copositive.Paper10.Contour

open Set
open scoped Real

variable {q : ℝ → ℝ} {P p : ℂ → ℂ} {l s θ : ℝ}

theorem Data.anti (h : Data q P p) (hl : l ∈ Icc (0 : ℝ) 1) :
    StrictAntiOn (realX (scaled p l)) (Icc (ell^2) (kappa^2)) := by
  obtain ⟨lo,hi,c,_,hlo,hhi,_,hc,hd⟩ := h.angular.collar h.curve h.entire h.real
  have hneg (t) (ht : t ∈ Icc (ell^2) (kappa^2)) : deriv (realX (scaled p l)) t < 0 :=
    (hd l hl t (Icc_subset_Icc hlo.le hhi.le ht)).trans_lt (neg_neg_of_pos hc)
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · intro t ht
    exact (differentiableAt_of_deriv_ne_zero (hneg t ht).ne).continuousAt.continuousWithinAt
  exact fun t ht => hneg t (interior_subset ht)

theorem Data.minimum (h : Data q P p) (hl : l ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc ell saddleRoot) (he : realX (scaled p l) (s^2) = fraction s)
    {t : ℝ} (ht : t ∈ Icc ell saddleRoot) :
    logW P l ((s : ℂ)^2) ≤ logW P l ((t : ℂ)^2) := by
  have hs₀ : 0 ≤ s := by linarith [ell_bounds.1, hs.1]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow]
  exact logW_minimum h.primitive radius_range.1 radius_range.2.2 (h.anti hl) (root_mem hs)
    (he.trans (fraction_sq hs₀).symm) (root_mem ht)

private theorem interpolate (P : ℂ → ℂ) {z w : ℂ} {a : ℝ} (ha : a ≤ l) (hl : l ≤ 1)
    (h₀ : logW P a z < logW P a w) (h₁ : logW P 1 z < logW P 1 w) :
    logW P l z < logW P l w := by
  rw [logW_affine P a, logW_affine P a] at h₀
  rw [logW_affine P l, logW_affine P l]
  rcases le_total (logW P 0 z - logW P 0 w) (logW P 1 z - logW P 1 w) with h | h
  · linarith only [h₁, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h)]
  · linarith only [h₀, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h)]

private theorem Data.crossing (h : Data q P p) (hl : l ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc ell saddleRoot) (he : realX (scaled p l) (s^2) = fraction s)
    {r : ℝ} (hrs : s ≤ r) (hr : r ≤ saddleRoot) :
    ∃ a ∈ Icc 0 l, realX (scaled p a) (r^2) = fraction r := by
  have hr' := show r ∈ Icc ell saddleRoot from ⟨hs.1.trans hrs,hr⟩
  have hs₀ : 0 ≤ s := by linarith [hs.1, ell_bounds.1]
  have hc : Continuous (fun a => realX (scaled p a) (r^2)) := by
    simp_rw [realX_affine]
    fun_prop
  apply intermediate_value_Icc' hl.1 hc.continuousOn
  refine ⟨?_, ?_⟩
  · exact ((h.anti hl).antitoneOn (root_mem hs) (root_mem hr') (by nlinarith)).trans
      (he.le.trans (fraction_mono hs₀ hrs))
  · rw [realX_affine, sub_zero, one_mul, zero_mul, add_zero]
    exact realX_base_ge hr'

theorem curve_lt (h : Data q P p) (hs : s ∈ Icc ell saddleRoot) (hl : l ∈ Icc (0 : ℝ) 1)
    (he : realX (scaled p l) (s^2) = 3*s/(1+3*s))
    (hn : θ ≠ 0) (hθ : |θ| ≤ π) (hb : s^2 ≤ radius q (polarW θ)^2) :
    logW P l (ray (radius q (polarW θ)^2) θ) < logW P l ((s : ℂ)^2) := by
  have hmin := h.minimum (l := 1) (right_mem_Icc.mpr zero_le_one)
    (left_mem_Icc.mpr root_interval.1.le)
    (by rw [realX_affine, sub_self, zero_mul, zero_add, one_mul, h.endpoint, fraction_ell]) hs
  have h₁ := (h.angular.toPolarBounds.weight_strict h.slope h.primitive h.symmetry h.negative hn hθ).trans_le hmin
  rcases le_total saddleRoot (radius q (polarW θ)) with hlarge | hsmall
  · have hz := h.minimum (l := 0) (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr root_interval.1.le) (realX_base_root p) hs
    have hw := h.angular.toPolarBounds.weight_zero_strict P
      (show saddleRoot^2 ≤ radius q (polarW θ)^2 by nlinarith [saddleRoot_bounds.1])
    exact interpolate P hl.1 hl.2 (hw.trans_le hz) h₁
  have hrs : s ≤ radius q (polarW θ) := by nlinarith [(h.angular.toPolarBounds.polar_range θ).1]
  obtain ⟨a,ha,hc⟩ := h.crossing hl hs he hrs hsmall
  have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1,ha.2.trans hl.2⟩
  have hr : radius q (polarW θ) ∈ Icc ell saddleRoot := ⟨hs.1.trans hrs,hsmall⟩
  have hw := h.angular.weight_ray_strict h.curve h.slope h.entire h.real h.primitive
    h.symmetry ha' hn hθ le_rfl (root_mem hr).2
  rw [Complex.ofReal_pow] at hw
  exact interpolate P ha.2 hl.2 (hw.trans_le (h.minimum ha' hr hc hs)) h₁

end Copositive.Paper10.Contour
