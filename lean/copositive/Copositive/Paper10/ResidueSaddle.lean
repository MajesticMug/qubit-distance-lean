import Copositive.Paper10.ResidueContour
import Copositive.Paper10.SaddleContour

/-!
# The moving contour realizes the logarithmic integral

At equality of the two radial formulas the supplied velocity is the right
derivative. The derivative of the log lift is `i` times the angular Jacobian.
-/

noncomputable section

namespace Copositive.Paper10.SaddleContour

open Complex Set MeasureTheory Residue
open scoped Real

variable {ι : Type*} [TopologicalSpace ι] (C : SaddleContour ι)

def logLift (i : ι) (θ : ℝ) : ℂ := (Real.log (C.radius i θ) : ℂ) + I * θ

theorem logLift_eq (i : ι) (θ : ℝ) :
    C.logLift i θ = (Real.log (C.t i) : ℂ) + C.step i θ := by
  rw [logLift, step, Real.log_div (C.pos_radius i θ).ne' (C.pos i).ne', ofReal_sub]
  ring

theorem logLift_deriv (i : ι) (θ : ℝ) :
    HasDerivWithinAt (C.logLift i) (I * C.jacobian i θ) (Ioi θ) θ := by
  have hq := ((C.hasDerivWithinAt_radius i θ).log (C.pos_radius i θ).ne').ofReal_comp
  have hθ : HasDerivAt (fun x : ℝ => I * x) I θ := by
    simpa only [ofRealCLM_apply, ofReal_one, mul_one] using! (ofRealCLM.hasDerivAt (x := θ)).const_mul I
  convert! hq.add hθ.hasDerivWithinAt using 1
  rw [jacobian, mul_sub, mul_one, ← mul_assoc, I_mul_I]
  ring

theorem jacobian_integrable (i : ι) :
    IntervalIntegrable (C.jacobian i) volume (-π) π := by
  have hq : Continuous (C.radius i) := C.continuous_radius.comp (continuous_const.prodMk continuous_id)
  have hb : Continuous (fun θ => 1 + |C.db θ| / C.radius i θ) :=
    continuous_const.add (C.hdb.abs.div hq (fun θ => (C.pos_radius i θ).ne'))
  exact (hb.intervalIntegrable (-π) π).mono_fun' (C.measurable_jacobian i).aestronglyMeasurable
    (ae_of_all _ (C.jacobian_bound i))

theorem logPath (i : ι) (ht : C.t i < 1) (hb : ∀ θ ∈ Icc (-π) π, C.b θ < 1)
    (hend : C.b π = C.b (-π)) :
    LogPath (C.logLift i) (fun θ => I * C.jacobian i θ) := by
  have hq : Continuous (C.radius i) := C.continuous_radius.comp (continuous_const.prodMk continuous_id)
  refine ⟨?_, ?_, ?_, fun θ _ => C.logLift_deriv i θ, (C.jacobian_integrable i).const_mul I⟩
  · have hlog := hq.log (fun θ => (C.pos_radius i θ).ne')
    exact ((continuous_ofReal.comp hlog).add (continuous_const.mul continuous_ofReal)).continuousOn
  · intro θ hθ
    have hq1 : C.radius i θ < 1 :=
      max_lt ht ((sub_le_self _ (le_max_right _ 0)).trans_lt (hb θ hθ))
    simpa [logLift] using Real.log_neg (C.pos_radius i θ) hq1
  · simp only [logLift, radius, arc, hend, ofReal_neg]
    ring

theorem exp_logLift (i : ι) (θ : ℝ) :
    exp (C.logLift i θ) = C.t i * exp (C.step i θ) := by
  rw [logLift_eq, exp_add, ← ofReal_exp, Real.exp_log (C.pos i)]

/-- This is the angular integral with the actual velocity of the moving contour. -/
theorem residue_integral (i : ι) (ht : C.t i < 1) (hb : ∀ θ ∈ Icc (-π) π, C.b θ < 1)
    (hend : C.b π = C.b (-π)) (m : ℕ) {E F : ℂ → ℂ} (hE : Differentiable ℂ E)
    (hF : Differentiable ℂ F) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ((2 * π * I)⁻¹ * ∮ t in C(0, r), kernel m (fun z => E z ^ m) t * F t).re =
      (∫ θ in -π..π, let z := (C.t i : ℂ) * exp (C.step i θ)
        (deformation E z / z) ^ m * (amplitude z * F z * C.jacobian i θ)).re / (2 * π) := by
  rw [integral_contour m hE hF hr hr1 (C.logPath i ht hb hend)]
  simp only [C.exp_logLift, ← mul_assoc (-I), neg_mul, I_mul_I, neg_neg, one_mul]

end Copositive.Paper10.SaddleContour
