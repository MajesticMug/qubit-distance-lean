import Copositive.Paper10.ContourFamily
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Explicit estimates at angular switches

The radial displacement is at most θ²/4 and the velocity at most |θ|.
Both estimates hold even as the two arcs meet and the radius passes
below the real endpoint of the polar curve.
-/

noncomputable section

namespace Copositive.Paper10.Contour

open Set

variable {ι : Type*} [TopologicalSpace ι] {q : ℝ → ℝ}

theorem continuous_logW_of_range {P : ℂ → ℂ} {l : ι → ℝ} {z : ι → ℂ} (hP : Continuous P)
    (hl : Continuous l) (hz : Continuous z) (ht : ∀ i, 0 < ‖z i‖ ∧ ‖z i‖ < 1) :
    Continuous (fun i => logW P (l i) (z i)) := by
  have hs (i) : 1 - z i ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff, Complex.sub_re, Complex.one_re]
    exact Or.inl (sub_pos.mpr ((Complex.re_le_norm _).trans_lt (ht i).2))
  have hn (i) : 1 - z i ≠ 0 := by
    intro he
    exact Complex.zero_notMem_slitPlane (he ▸ hs i)
  have hv : Continuous (fun i => residueV (z i)) := continuous_iff_continuousAt.mpr
    fun i => (hasDerivAt_residueV (mul_ne_zero (norm_pos_iff.mp (ht i).1)
      (pow_ne_zero 2 (hn i)))).continuousAt.comp hz.continuousAt
  have hu : Continuous (fun i => u (z i)) := (hv.sub continuous_const).div_const _
  have hf : Continuous (fun i => potential P (l i) (z i)) :=
    ((Complex.continuous_ofReal.comp hl).mul (hP.comp hu)).sub
      (continuous_const.mul ((continuous_const.sub hz).clog hs))
  have hw' : Continuous (fun i => 1 + 3 * Real.sqrt ‖z i‖) :=
    continuous_const.add (continuous_const.mul hz.norm.sqrt)
  have hw := hw'.log (fun _ => by positivity)
  exact ((Complex.continuous_re.comp hf).add (continuous_const.mul hw)).sub
    (hz.norm.log (fun i => (ht i).1.ne'))

namespace PolarBounds

theorem boundary_displacement (h : PolarBounds q) (θ : ℝ) :
    |radius q (polarW θ) ^ 2 - ell ^ 2| ≤ θ ^ 2 / 4 := by
  have hw := polarW_mem θ
  obtain ⟨hl, hu⟩ := h.range _ hw
  have he : ell ≤ radius q (polarW θ) := by
    have hq := h.q_bounds hw
    unfold ell radius
    rw [div_le_div_iff₀ (by linarith [delta_bounds.2]) (by linarith [hq.2])]
    linarith [hq.1]
  have hb := (h.chord hw).1
  have h₁ := mul_nonneg (sub_nonneg.mpr he) (show
    0 ≤ 1 + 54/100 * (radius q (polarW θ) + ell) - (radius q (polarW θ) + ell) by
      linarith [ell_bounds.2])
  have h₂ := mul_nonneg hw.1 (show 0 ≤ 2 - radius q (polarW θ) by linarith)
  have h₃ : polarW θ ≤ θ ^ 2 / 4 := by
    unfold polarW
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  rw [abs_of_nonneg (show 0 ≤ radius q (polarW θ) ^ 2 - ell ^ 2 by nlinarith [ell_bounds.1])]
  linarith only [h₁, h₂, h₃, hb]

theorem speed_bound (h : PolarBounds q)
    (hq : ∀ w ∈ Icc (0 : ℝ) 1, 0 < deriv q w ∧ deriv q w < 1) (θ : ℝ) :
    |arcSpeed q θ| ≤ |θ| := by
  have hw := polarW_mem θ
  have hl : 3/10 < q (polarW θ) := by linarith [delta_bounds.1, (h.q_bounds hw).1]
  have hu : q (polarW θ) < 1/2 := by
    obtain ⟨a, he, ha, ha', -⟩ := h.slope _ hw
    nlinarith [delta_bounds.2, hw.2]
  have hd : 0 < q (polarW θ) * (1 - q (polarW θ)) := by nlinarith
  obtain ⟨hd₀, hd₁⟩ := hq _ hw
  obtain ⟨hr₀, hr₁⟩ := h.range _ hw
  have he : radius q (polarW θ) ^ 2 * (deriv q (polarW θ) /
      (q (polarW θ) * (1 - q (polarW θ)))) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hd]
    have h₁ := mul_le_mul_of_nonneg_left hd₁.le (sq_nonneg (radius q (polarW θ)))
    nlinarith [mul_pos (sub_pos.mpr hl) (show 0 < 1 - q (polarW θ) by linarith)]
  unfold arcSpeed
  dsimp only
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg hd₀.le hd.le))]
  exact (mul_le_of_le_one_left (abs_nonneg _) he).trans Real.abs_sin_le_abs

variable (h : PolarBounds q) (hc : Continuous q) (hd : Continuous (deriv q))
  (hq : ∀ w ∈ Icc (0 : ℝ) 1, 0 < deriv q w)
  {t : ι → ℝ} (ht : Continuous t) (hp : ∀ i, 0 < t i)

include h hc hd hq ht hp

theorem family_displacement (i : ι) (θ : ℝ) :
    |(h.family hc hd hq ht hp).radius i θ - t i| ≤ θ ^ 2 / 4 := by
  have he := (h.family hc hd hq ht hp).radius_variation i θ
  rw [family_t, family_start, family_b] at he
  exact he.trans (h.boundary_displacement θ)

theorem family_velocity (hu : ∀ w ∈ Icc (0 : ℝ) 1, deriv q w < 1) (i : ι) (θ : ℝ) :
    |(h.family hc hd hq ht hp).radialVelocity i θ| ≤ |θ| :=
  ((h.family hc hd hq ht hp).velocity_bound i θ).trans
    (h.speed_bound (fun w hw => ⟨hq w hw, hu w hw⟩) θ)

theorem family_jacobian {lo : ℝ} (hl : 0 < lo) (hm : ∀ i, lo ≤ t i)
    (hu : ∀ w ∈ Icc (0 : ℝ) 1, deriv q w < 1) (i : ι) (θ : ℝ) :
    ‖(h.family hc hd hq ht hp).jacobian i θ‖ ≤ 1 + |θ| / lo := by
  apply ((h.family hc hd hq ht hp).jacobian_bound i θ).trans
  exact add_le_add le_rfl (div_le_div₀ (abs_nonneg _)
    (h.speed_bound (fun w hw => ⟨hq w hw, hu w hw⟩) θ) hl ((hm i).trans (le_max_left _ _)))

theorem family_logW {P : ℂ → ℂ} {l : ι → ℝ} (hP : Continuous P) (hl : Continuous l)
    (hu : ∀ i, t i < 1) :
    Continuous (fun a : ι × ℝ => logW P (l a.1) ((h.family hc hd hq ht hp).zeta a.1 a.2)) :=
  continuous_logW_of_range hP (hl.comp continuous_fst) (h.family hc hd hq ht hp).continuous_zeta
    (fun a => h.family_zeta_range hc hd hq ht hp hu a.1 a.2)

end PolarBounds

end Copositive.Paper10.Contour
