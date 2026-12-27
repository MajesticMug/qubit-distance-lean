import Copositive.Paper10.SaddleContour
import Copositive.Paper10.Saddle

/-!
# Passing from the analytic phase to an angular integral

The stationary equations are checked on the positive ray. The angular
velocity can jump elsewhere, and the proof does not differentiate the contour
twice. The off-axis hypothesis is the strict pointwise comparison.
-/

noncomputable section

namespace Copositive.Paper10.SaddleContour
open Filter Topology Real Set

variable {ι : Type*} [TopologicalSpace ι] (C : SaddleContour ι)

def point (i : ι) (w : ℂ) := (C.t i : ℂ) * Complex.exp w

def zeta (i : ι) (θ : ℝ) := C.point i (C.step i θ)

/-- `F` is the logarithm of the generating factor and `x` the weight fraction. -/
def phase (F : ι → ℂ → ℂ) (x : ι → ℝ) (i : ι) (w : ℂ) :=
  F i (C.point i w) - F i (C.t i) - ((1 - 3 * x i : ℝ) : ℂ) * w

@[simp] theorem point_zero (i : ι) : C.point i 0 = C.t i := by simp [point]

@[simp] theorem zeta_zero (i : ι) : C.zeta i 0 = C.t i := by simp [zeta]

theorem zeta_eq (i : ι) (θ : ℝ) :
    C.zeta i θ = C.radius i θ * Complex.exp (Complex.I * θ) := by
  rw [zeta, point, step, Complex.exp_add, ← Complex.ofReal_exp,
    Real.exp_log (div_pos (C.pos_radius i θ) (C.pos i)), ← mul_assoc, ← Complex.ofReal_mul,
    mul_div_cancel₀ _ (C.pos i).ne']

theorem continuous_point : Continuous (fun p : ι × ℂ => C.point p.1 p.2) :=
  (Complex.continuous_ofReal.comp (C.ht.comp continuous_fst)).mul
    (Complex.continuous_exp.comp continuous_snd)

theorem continuous_zeta : Continuous (fun p : ι × ℝ => C.zeta p.1 p.2) :=
  C.continuous_point.comp (continuous_fst.prodMk C.continuous_step)

theorem norm_zeta (i : ι) (θ : ℝ) : ‖C.zeta i θ‖ = C.radius i θ := by
  rw [C.zeta_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (C.pos_radius i θ).le,
    Complex.norm_exp]
  simp

variable [CompactSpace ι]

private theorem composition_error {a : ι → ℝ} {f : ι → ℂ → ℂ}
    {u : ℝ} (hu : 0 < u) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ u)
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ w : ℂ in 𝓝 0, ∀ i, ‖f i w - a i * w ^ 2‖ ≤ ε * ‖w‖ ^ 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ θ : ℝ in 𝓝 0, ∀ i, ‖f i (C.step i θ) - ((-a i * θ ^ 2 : ℝ) : ℂ)‖ ≤ ε * θ ^ 2 := by
  have hsmall : ∀ᶠ θ : ℝ in 𝓝 0, ∀ j i,
      ‖f i (C.step j θ) - a i * C.step j θ ^ 2‖ ≤ ε / 8 * ‖C.step j θ‖ ^ 2 := by
    apply SaddleFamily.uniform_at_axis
    intro j
    have hc := C.continuous_step.tendsto (j, 0)
    rw [C.step_zero] at hc
    exact hc.eventually (ht (ε / 8) (by positivity))
  filter_upwards [hsmall, C.step_tangent one_pos, C.step_tangent (show 0 < ε / (6 * u) by positivity)]
    with θ hnear hstep hdiff i
  let w := C.step i θ
  let y := Complex.I * θ
  have hy : ‖y‖ = |θ| := by simp [y]
  have hw : ‖w‖ ≤ 2 * |θ| := by
    have hj : ‖w - y‖ ≤ 1 * |θ| := hstep i
    have h := norm_add_le (w - y) y
    rw [sub_add_cancel, hy] at h
    linarith
  have h₁ : ‖f i w - a i * w ^ 2‖ ≤ ε / 2 * θ ^ 2 := by
    refine (hnear i i).trans ?_
    calc
      _ ≤ ε / 8 * (2 * |θ|) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, sq_abs]; ring
  have h₂ : ‖(a i : ℂ) * w ^ 2 - ((-a i * θ ^ 2 : ℝ) : ℂ)‖ ≤ ε / 2 * θ ^ 2 := by
    have heq : (a i : ℂ) * w ^ 2 - ((-a i * θ ^ 2 : ℝ) : ℂ) =
        a i * (w - y) * (w + y) := by
      rw [show y = Complex.I * θ from rfl, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
      linear_combination (a i : ℂ) * (θ : ℂ) ^ 2 * Complex.I_sq
    have hsum : ‖w + y‖ ≤ 3 * |θ| := (norm_add_le w y).trans (by linarith)
    have hd : ‖w - y‖ ≤ ε / (6 * u) * |θ| := hdiff i
    rw [heq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha i).1]
    calc
      _ ≤ u * (ε / (6 * u) * |θ|) * (3 * |θ|) := by gcongr; exact (ha i).2
      _ = _ := by
        rw [← sq_abs θ]
        field_simp
        ring
  have htri := norm_add_le (f i w - a i * w ^ 2)
    ((a i : ℂ) * w ^ 2 - ((-a i * θ ^ 2 : ℝ) : ℂ))
  rw [sub_add_sub_cancel] at htri
  exact htri.trans ((add_le_add h₁ h₂).trans (by linarith))

/-- Analytic conditions in the original variable `ζ`. Here `2a = ν` is the second
logarithmic derivative, and the linear term is fixed by stationarity. -/
structure Stationary (F dF ddF : ι → ℂ → ℂ) (x a : ι → ℝ) : Prop where
  weight : Continuous x
  curvature : Continuous a
  positive : ∀ i, 0 < a i
  onContour : Continuous (fun p : ι × ℝ => F p.1 (C.zeta p.1 p.2))
  derivative : ∀ i, ∀ᶠ p : ι × ℂ in 𝓝 (i, (C.t i : ℂ)),
    HasDerivAt (F p.1) (dF p.1 p.2) p.2 ∧ HasDerivAt (dF p.1) (ddF p.1 p.2) p.2
  first : ∀ i, ContinuousAt (fun p : ι × ℂ => dF p.1 p.2) (i, (C.t i : ℂ))
  second : ∀ i, ContinuousAt (fun p : ι × ℂ => ddF p.1 p.2) (i, (C.t i : ℂ))
  stationary : ∀ i, dF i (C.t i) * C.t i = ((1 - 3 * x i : ℝ) : ℂ)
  quadratic : ∀ i, ddF i (C.t i) * C.t i * C.t i + dF i (C.t i) * C.t i = (a i : ℂ) * 2

/-- Add the global angular inequality only after using the local estimates to pick a collar. -/
structure LogSaddle (F dF ddF : ι → ℂ → ℂ) (x a : ι → ℝ) : Prop extends C.Stationary F dF ddF x a where
  strict : ∀ i θ, θ ≠ 0 → |θ| ≤ π → (C.phase F x i (C.step i θ)).re < 0

variable {C} {F dF ddF : ι → ℂ → ℂ} {x a : ι → ℝ}

theorem Stationary.taylor (h : C.Stationary F dF ddF x a) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w : ℂ in 𝓝 0, ∀ i, ‖C.phase F x i w - a i * w ^ 2‖ ≤ ε * ‖w‖ ^ 2 := by
  let df := fun i w => dF i (C.point i w) * C.point i w - ((1 - 3 * x i : ℝ) : ℂ)
  let ddf := fun i w => ddF i (C.point i w) * C.point i w * C.point i w + dF i (C.point i w) * C.point i w
  have hz (i : ι) : Tendsto (fun p : ι × ℂ => (p.1, C.point p.1 p.2)) (𝓝 (i, 0))
      (𝓝 (i, (C.t i : ℂ))) := by
    simpa using (continuous_fst.prodMk C.continuous_point).tendsto (i, 0)
  refine SaddleFamily.stationary_taylor (df := df) (ddf := ddf) (by simp [phase])
    (by simp [df, h.stationary]) (by simpa [ddf] using h.quadratic) ?_ ?_ hε
  · apply SaddleFamily.uniform_at_axis
    intro i
    filter_upwards [(hz i).eventually (h.derivative i)] with p hp
    have hpoint : HasDerivAt (C.point p.1) (C.point p.1 p.2) p.2 :=
      (Complex.hasDerivAt_exp _).const_mul _
    constructor
    · have hlin := (hasDerivAt_id' p.2).const_mul ((1 - 3 * x p.1 : ℝ) : ℂ)
      simpa only [phase, df, Function.comp_def, mul_one] using!
        (((hp.1.comp p.2 hpoint).sub_const (F p.1 (C.t p.1))).sub hlin)
    · exact (((hp.2.comp p.2 hpoint).mul hpoint).sub_const _)
  · intro i
    have h₁ : ContinuousAt (fun p : ι × ℂ => dF p.1 (C.point p.1 p.2)) (i, 0) := by
      simpa [ContinuousAt, Function.comp_def] using (h.first i).tendsto.comp (hz i)
    have h₂ : ContinuousAt (fun p : ι × ℂ => ddF p.1 (C.point p.1 p.2)) (i, 0) := by
      simpa [ContinuousAt, Function.comp_def] using (h.second i).tendsto.comp (hz i)
    have hp := C.continuous_point.continuousAt (x := (i, (0 : ℂ)))
    exact (((h₂.mul hp).mul hp).add (h₁.mul hp))

omit [CompactSpace ι] in
theorem Stationary.continuous_phase (h : C.Stationary F dF ddF x a) :
    Continuous (fun p : ι × ℝ => C.phase F x p.1 (C.step p.1 p.2)) := by
  have ht : Continuous (fun p : ι × ℝ => F p.1 (C.t p.1)) := by
    simpa [Function.comp_def] using h.onContour.comp
      (show Continuous (fun p : ι × ℝ => (p.1, (0 : ℝ))) by fun_prop)
  have hx : Continuous (fun p : ι × ℝ => x p.1) := h.weight.comp continuous_fst
  have hw : Continuous (fun p : ι × ℝ => ((1 - 3 * x p.1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul hx))
  exact (h.onContour.sub ht).sub (hw.mul C.continuous_step)

theorem Stationary.angular_expansion (h : C.Stationary F dF ddF x a) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ θ : ℝ in 𝓝 0, ∀ i,
      ‖C.phase F x i (C.step i θ) - ((-a i * θ ^ 2 : ℝ) : ℂ)‖ ≤ ε * θ ^ 2 := by
  obtain ⟨_, u, _, hu⟩ := SaddleFamily.positive_bounds h.curvature h.positive
  have hb : ∀ i, 0 ≤ a i ∧ a i ≤ max u 1 :=
    fun i => ⟨(h.positive i).le, (hu i).2.trans (le_max_left _ _)⟩
  exact C.composition_error (lt_of_lt_of_le one_pos (le_max_right _ _)) hb h.taylor ε hε

theorem LogSaddle.family (h : C.LogSaddle F dF ddF x a) {A : ι → ℝ → ℂ}
    (hA : Continuous (fun p : ι × ℝ => A p.1 p.2)) :
    SaddleFamily a (fun i θ => Complex.exp (C.phase F x i (C.step i θ)))
      (fun i θ => C.jacobian i θ * A i θ) := by
  have hc := h.continuous_phase
  have hcurv := SaddleFamily.positive_bounds h.curvature h.positive
  refine ⟨?_, ?_, hcurv, ?_, SaddleFamily.exterior_gap hc.continuousOn h.strict, ?_, ?_⟩
  · intro i
    exact (Complex.continuous_exp.comp (hc.comp
      (show Continuous (fun θ : ℝ => (i, θ)) by fun_prop))).measurable
  · intro i
    exact (C.measurable_jacobian i).mul
      (hA.comp (show Continuous (fun θ : ℝ => (i, θ)) by fun_prop)).measurable
  · obtain ⟨_, u, _, hu⟩ := hcurv
    have hb : ∀ i, 0 ≤ a i ∧ a i ≤ u := fun i => ⟨(h.positive i).le, (hu i).2⟩
    exact uniformQuadratic_of_log hb (Eventually.of_forall fun _ _ => rfl) h.angular_expansion

  · let b := fun p : ι × ℝ => (1 + |C.db p.2| / C.radius p.1 p.2) * ‖A p.1 p.2‖
    have hb : Continuous b := (continuous_const.add
      ((C.hdb.comp continuous_snd).abs.div C.continuous_radius
        (fun p => (C.pos_radius p.1 p.2).ne'))).mul hA.norm
    obtain ⟨B, hB⟩ := (isCompact_univ.prod (isCompact_Icc (a := -π) (b := π))).exists_bound_of_continuousOn
      hb.continuousOn
    refine ⟨max B 1, one_pos.trans_le (le_max_right _ _), ?_⟩
    intro i θ hθ
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right (C.jacobian_bound i θ) (norm_nonneg _)).trans ?_
    exact (le_abs_self (b (i, θ))).trans
      ((hB (i, θ) ⟨mem_univ _, abs_le.mp hθ⟩).trans (le_max_left _ _))
  · intro ε hε
    exact SaddleFamily.uniform_close_at_axis
      (f := fun i θ => C.jacobian i θ * A i θ)
      (fun i => (C.continuousAt_jacobian i).mul hA.continuousAt) hε

/-- The coefficient estimate with the contour measure included. All hypotheses concern
values, continuity or derivatives of the functions for one fixed compact family. -/
theorem LogSaddle.uniform (h : C.LogSaddle F dF ddF x a) {A : ι → ℝ → ℂ}
    (hA : Continuous (fun p : ι × ℝ => A p.1 p.2)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ i,
      |√(a i / π) * √m * (∫ θ in -π..π, Complex.exp (C.phase F x i (C.step i θ)) ^ m *
        (C.jacobian i θ * A i θ)).re - (A i 0).re| < ε := by
  simpa only [jacobian_zero, one_mul] using (h.family hA).uniform_normalized_re hε

end Copositive.Paper10.SaddleContour
