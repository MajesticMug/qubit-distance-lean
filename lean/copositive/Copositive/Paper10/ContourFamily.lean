import Copositive.Paper10.ContourCurve
import Copositive.Paper10.SaddleTransfer

/-!
# The certified polar curve as a family of coefficient contours

The parameter space is arbitrary. The only moving datum is a continuous
positive real saddle radius. All contours use the same angular function
and its derivative. The saddle construction supplies the right derivative
when the moving radius meets the deformed arc.
-/

noncomputable section

namespace Copositive.Paper10.Contour

open Set
open scoped Real

variable {ι : Type*} [TopologicalSpace ι] {q : ℝ → ℝ}

/-- The logarithmic radial velocity is q′ sin θ / (q (1−q)). -/
def arcSpeed (q : ℝ → ℝ) (θ : ℝ) : ℝ :=
  let w := polarW θ
  radius q w ^ 2 * (deriv q w / (q w * (1 - q w))) * Real.sin θ

theorem PolarBounds.boundary_deriv (h : PolarBounds q)
    (hq : ∀ w ∈ Icc (0 : ℝ) 1, 0 < deriv q w) (θ : ℝ) :
    HasDerivAt (fun x => radius q (polarW x) ^ 2) (arcSpeed q θ) θ := by
  convert! (h.arc_deriv hq θ).pow 2 using 1
  unfold arcSpeed
  norm_num
  ring

theorem PolarBounds.continuous_arcSpeed (h : PolarBounds q) (hc : Continuous q)
    (hd : Continuous (deriv q)) : Continuous (arcSpeed q) := by
  have hw : Continuous polarW := continuous_iff_continuousAt.mpr fun θ => (polarW_deriv θ).continuousAt
  have h₀ (θ : ℝ) : q (polarW θ) ≠ 0 := by
    linarith [(h.q_bounds (polarW_mem θ)).1, delta_bounds.1]
  have h₁ (θ : ℝ) : 1 - q (polarW θ) ≠ 0 := by linarith [(h.q_bounds (polarW_mem θ)).2]
  have h₂ (θ : ℝ) : 3 - 3 * q (polarW θ) ≠ 0 := by linarith [(h.q_bounds (polarW_mem θ)).2]
  have hq := hc.comp hw
  have hr := hq.div (continuous_const.sub (continuous_const.mul hq)) h₂
  have hder := (hd.comp hw).div (hq.mul (continuous_const.sub hq))
    (fun θ => mul_ne_zero (h₀ θ) (h₁ θ))
  exact ((hr.pow 2).mul hder).mul Real.continuous_sin

namespace PolarBounds

variable (h : PolarBounds q) (hc : Continuous q) (hd : Continuous (deriv q))
  (hq : ∀ w ∈ Icc (0 : ℝ) 1, 0 < deriv q w)
  {t : ι → ℝ} (ht : Continuous t) (hp : ∀ i, 0 < t i)

include h hc hd hq ht hp

/-- The angular boundary is the square of the certified polar radius. -/
def family : SaddleContour ι where
  t := t
  b := fun θ => radius q (polarW θ) ^ 2
  db := arcSpeed q
  ht := ht
  pos := hp
  deriv := h.boundary_deriv hq
  hdb := h.continuous_arcSpeed hc hd
  flat := by simp [arcSpeed]

@[simp] theorem family_t (i : ι) : (h.family hc hd hq ht hp).t i = t i := rfl

@[simp] theorem family_b (θ : ℝ) : (h.family hc hd hq ht hp).b θ = radius q (polarW θ) ^ 2 := rfl

theorem family_closed : (h.family hc hd hq ht hp).b π = (h.family hc hd hq ht hp).b (-π) := by
  simp [polarW]

theorem family_start : (h.family hc hd hq ht hp).b 0 = ell ^ 2 := by
  simp [polarW, h.at_zero]

theorem family_arc_lt_one (θ : ℝ) : (h.family hc hd hq ht hp).b θ < 1 := (h.polar_range θ).2

theorem family_radius {i : ι} (hi : ell ^ 2 ≤ t i) (θ : ℝ) :
    (h.family hc hd hq ht hp).radius i θ = max (t i) (radius q (polarW θ) ^ 2) := by
  rw [SaddleContour.radius, SaddleContour.arc, family_start, family_t, family_b,
    max_eq_right (sub_nonpos.mpr hi), sub_zero]

theorem family_zeta (i : ι) (θ : ℝ) : (h.family hc hd hq ht hp).zeta i θ =
    ray ((h.family hc hd hq ht hp).radius i θ) θ := by
  rw [SaddleContour.zeta_eq, ray, mul_comm Complex.I]

theorem family_radius_bounds {lo : ℝ} {i : ι} (hl : lo ≤ t i) (hu : t i < 1) (θ : ℝ) :
    lo ≤ (h.family hc hd hq ht hp).radius i θ ∧ (h.family hc hd hq ht hp).radius i θ < 1 := by
  rw [SaddleContour.radius, SaddleContour.arc, family_t]
  exact ⟨hl.trans (le_max_left _ _), max_lt hu
    ((sub_le_self _ (le_max_right _ _)).trans_lt (h.family_arc_lt_one hc hd hq ht hp θ))⟩

theorem family_zeta_range (hu : ∀ i, t i < 1) (i : ι) (θ : ℝ) :
    0 < ‖(h.family hc hd hq ht hp).zeta i θ‖ ∧ ‖(h.family hc hd hq ht hp).zeta i θ‖ < 1 := by
  rw [SaddleContour.norm_zeta]
  exact ⟨SaddleContour.pos_radius _ _ _, (h.family_radius_bounds hc hd hq ht hp (le_refl _) (hu i) θ).2⟩

end PolarBounds

end Copositive.Paper10.Contour
