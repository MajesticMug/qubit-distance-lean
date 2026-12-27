import Copositive.Paper10.SaddleTaylor

/-!
# The moving angular contour

Switches between the circular and deformed arcs can approach the positive
ray. At a switch the integration density uses the right derivative.
-/

noncomputable section

namespace Copositive.Paper10
open Filter Topology Real Set

/-- The positive saddle radii `t` and a common deformed radial boundary `b`. -/
structure SaddleContour (ι : Type*) [TopologicalSpace ι] where
  t : ι → ℝ
  b : ℝ → ℝ
  db : ℝ → ℝ
  ht : Continuous t
  pos : ∀ i, 0 < t i
  deriv : ∀ θ, HasDerivAt b (db θ) θ
  hdb : Continuous db
  flat : db 0 = 0

namespace SaddleContour
variable {ι : Type*} [TopologicalSpace ι] (C : SaddleContour ι)

/-- Lower the deformed arc by the shortfall of the saddle radius below `R = b 0`. -/
def arc (i : ι) (θ : ℝ) := C.b θ - max (C.b 0 - C.t i) 0

def radius (i : ι) (θ : ℝ) := max (C.t i) (C.arc i θ)

def radialVelocity (i : ι) (θ : ℝ) :=
  if C.t i < C.arc i θ then C.db θ else if C.arc i θ < C.t i then 0 else max 0 (C.db θ)

/-- Logarithmic displacement, continuous even at the ends of the integration interval. -/
def step (i : ι) (θ : ℝ) : ℂ :=
  (log (C.radius i θ / C.t i) : ℂ) + Complex.I * θ

/-- The factor multiplying `dθ` in `dζ / (i ζ)`. -/
def jacobian (i : ι) (θ : ℝ) : ℂ :=
  1 - Complex.I * ((C.radialVelocity i θ / C.radius i θ : ℝ) : ℂ)

theorem continuous_b : Continuous C.b := continuous_iff_continuousAt.mpr fun θ =>
  (C.deriv θ).continuousAt

theorem continuous_arc : Continuous (fun p : ι × ℝ => C.arc p.1 p.2) :=
  (C.continuous_b.comp continuous_snd).sub
    ((continuous_const.sub (C.ht.comp continuous_fst)).max continuous_const)

theorem continuous_radius : Continuous (fun p : ι × ℝ => C.radius p.1 p.2) :=
  (C.ht.comp continuous_fst).max C.continuous_arc

theorem pos_radius (i : ι) (θ : ℝ) : 0 < C.radius i θ :=
  (C.pos i).trans_le (le_max_left _ _)

theorem continuous_step : Continuous (fun p : ι × ℝ => C.step p.1 p.2) := by
  have h := C.continuous_radius.div (C.ht.comp continuous_fst) (fun p => (C.pos p.1).ne')
  have hlog := h.log (fun p => (div_pos (C.pos_radius p.1 p.2) (C.pos p.1)).ne')
  exact (Complex.continuous_ofReal.comp hlog).add
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))

@[simp] theorem radius_zero (i : ι) : C.radius i 0 = C.t i :=
  max_eq_left (by unfold arc; linarith [le_max_left (C.b 0 - C.t i) 0])

@[simp] theorem step_zero (i : ι) : C.step i 0 = 0 := by
  simp [step, div_self (C.pos i).ne']

@[simp] theorem velocity_zero (i : ι) : C.radialVelocity i 0 = 0 := by
  simp [radialVelocity, C.flat]

@[simp] theorem jacobian_zero (i : ι) : C.jacobian i 0 = 1 := by simp [jacobian]

theorem radius_variation (i : ι) (θ : ℝ) :
    |C.radius i θ - C.t i| ≤ |C.b θ - C.b 0| := by
  have h := abs_max_sub_max_le_abs (C.arc i θ) (C.arc i 0) (C.t i)
  rw [max_comm _ (C.t i), max_comm _ (C.t i)] at h
  change |C.radius i θ - C.radius i 0| ≤ |C.arc i θ - C.arc i 0| at h
  simpa only [radius_zero, arc, sub_sub_sub_cancel_right] using h

theorem velocity_bound (i : ι) (θ : ℝ) : |C.radialVelocity i θ| ≤ |C.db θ| := by
  unfold radialVelocity
  split_ifs
  · exact le_rfl
  · simp
  · rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) (le_abs_self _)

theorem hasDerivWithinAt_radius (i : ι) (θ : ℝ) :
    HasDerivWithinAt (C.radius i) (C.radialVelocity i θ) (Ioi θ) θ := by
  have hd : HasDerivAt (C.arc i) (C.db θ) θ := (C.deriv θ).sub_const _
  rcases lt_trichotomy (C.t i) (C.arc i θ) with h | h | h
  · rw [radialVelocity, if_pos h]
    apply HasDerivAt.hasDerivWithinAt
    apply hd.congr_of_eventuallyEq
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact max_eq_right (le_of_lt hy)
  · rw [radialVelocity, h, if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
    rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
    apply (tendsto_const_nhds.max (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hp : 0 < y - θ := sub_pos.mpr hy
    rw [slope_def_field, slope_def_field, radius, radius, h, max_self]
    rcases le_total (C.arc i θ) (C.arc i y) with hle | hle
    · rw [max_eq_right hle, max_eq_right (div_nonneg (sub_nonneg.mpr hle) hp.le)]
    · rw [max_eq_left hle, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hp.le),
        sub_self, zero_div]
  · rw [radialVelocity, if_neg h.not_gt, if_pos h]
    apply HasDerivAt.hasDerivWithinAt
    apply (hasDerivAt_const θ (C.t i)).congr_of_eventuallyEq
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact max_eq_left (le_of_lt hy)

theorem measurable_jacobian (i : ι) : Measurable (C.jacobian i) := by
  have hq : Continuous (C.radius i) := C.continuous_radius.comp (continuous_const.prodMk continuous_id)
  have ha : Continuous (C.arc i) := C.continuous_b.sub continuous_const
  have hv : Measurable (C.radialVelocity i) :=
    Measurable.ite (measurableSet_lt measurable_const ha.measurable) C.hdb.measurable
      (Measurable.ite (measurableSet_lt ha.measurable measurable_const)
        measurable_const (continuous_const.max C.hdb).measurable)
  unfold jacobian
  fun_prop

theorem continuousAt_jacobian (i : ι) :
    ContinuousAt (fun p : ι × ℝ => C.jacobian p.1 p.2) (i, 0) := by
  have hv : ContinuousAt (fun p : ι × ℝ => C.radialVelocity p.1 p.2) (i, 0) := by
    change Tendsto _ _ (𝓝 (C.radialVelocity i 0))
    rw [velocity_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hdb : Tendsto (fun p : ι × ℝ => ‖C.db p.2‖) (𝓝 (i, 0)) (𝓝 0) := by
      simpa [C.flat] using (C.hdb.comp continuous_snd).norm.continuousAt
        (x := (i, (0 : ℝ))) |>.tendsto
    exact squeeze_zero (fun _ => norm_nonneg _) (fun p => C.velocity_bound p.1 p.2) hdb
  exact continuousAt_const.sub (continuousAt_const.mul
    (hv.div C.continuous_radius.continuousAt (C.pos_radius i 0).ne').ofReal)

theorem jacobian_bound (i : ι) (θ : ℝ) :
    ‖C.jacobian i θ‖ ≤ 1 + |C.db θ| / C.radius i θ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_of_pos (C.pos_radius i θ)]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (C.velocity_bound i θ) (C.pos_radius i θ).le)

variable [CompactSpace ι]

/-- The angular displacement has unit tangent, uniformly even at arbitrarily close switches. -/
theorem step_tangent {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ θ : ℝ in 𝓝 0, ∀ i, ‖C.step i θ - Complex.I * θ‖ ≤ ε * |θ| := by
  obtain ⟨l, _, hl, ht⟩ := SaddleFamily.positive_bounds C.ht C.pos
  have hflat : HasDerivAt C.b 0 0 := by simpa only [C.flat] using C.deriv 0
  filter_upwards [hflat.isLittleO.bound (mul_pos hε hl)] with θ hθ i
  have hd : |C.b θ - C.b 0| ≤ ε * l * |θ| := by simpa [Real.norm_eq_abs] using hθ
  have ht' := C.pos i
  have hq := C.pos_radius i θ
  have hlog := Real.log_nonneg ((one_le_div ht').mpr (show C.t i ≤ C.radius i θ from le_max_left _ _))
  rw [step, add_sub_cancel_right, Complex.norm_real, Real.norm_of_nonneg hlog]
  refine (Real.log_le_sub_one_of_pos (div_pos hq ht')).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ ht']
  have hrad := (le_abs_self _).trans ((C.radius_variation i θ).trans hd)
  linarith only [hrad, mul_le_mul_of_nonneg_left (ht i).1 (mul_nonneg hε.le (abs_nonneg θ))]

end SaddleContour
end Copositive.Paper10
