import Copositive.Paper10.ResidueLogPath

/-!
# Angular coefficient formula

The entire multiplier is raised to the m-th power. Separating its angular
contribution from the fixed amplitude gives the exact integrand to which a
uniform saddle estimate applies. The same formula handles transformed
weights by varying the entire factor `F`.
-/

noncomputable section

namespace Copositive.Paper10.Residue

open Complex
open scoped Real

def amplitude (t : ℂ) : ℂ := (1 + 3 * t) ^ 2 / (1 - t) ^ 2

def deformation (E : ℂ → ℂ) (t : ℂ) : ℂ := E (residueV t) / (1 - t) ^ 2

theorem kernel_eq (m : ℕ) (E : ℂ → ℂ) {t : ℂ} (ht : t ≠ 0) :
    t * kernel m (fun z => E z ^ m) t =
      (deformation E t / t) ^ m * amplitude t := by
  unfold kernel deformation amplitude
  rw [pow_succ, mul_pow t, div_pow, div_pow]
  by_cases hu : 1 - t = 0
  · simp [hu]
  field_simp
  simp only [pow_succ]
  ring

private lemma normalize (g : ℝ → ℂ) :
    ((2 * π * I)⁻¹ * ∫ θ in -π..π, g θ).re =
      (∫ θ in -π..π, -I * g θ).re / (2 * π) := by
  rw [intervalIntegral.integral_const_mul, mul_inv_rev, Complex.inv_I, mul_comm (-I),
    mul_assoc, ← Complex.ofReal_ofNat (n := 2), ← ofReal_mul, ← ofReal_inv,
    Complex.re_ofReal_mul]
  ring

theorem integral_contour (m : ℕ) {E F : ℂ → ℂ} (hE : Differentiable ℂ E)
    (hF : Differentiable ℂ F) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {w w' : ℝ → ℂ} (hw : LogPath w w') :
    ((2 * π * I)⁻¹ * ∮ t in C(0, r), kernel m (fun z => E z ^ m) t * F t).re =
      (∫ θ in -π..π, (deformation E (exp (w θ)) / exp (w θ)) ^ m *
        (amplitude (exp (w θ)) * F (exp (w θ)) * (-I * w' θ))).re / (2 * π) := by
  have hf (t : ℂ) (ht : 0 < ‖t‖) (ht1 : ‖t‖ < 1) :
      DifferentiableAt ℂ (fun z => kernel m (fun u => E u ^ m) z * F z) t :=
    (kernel_differentiable m (hE.pow m) t ht ht1).mul (hF t)
  rw [integral_logPath hf hr hr1 hw, normalize]
  congr 2
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [← mul_assoc (exp (w θ)), kernel_eq m E (exp_ne_zero _)]
  ring

theorem odd_contour (m j : ℕ) {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {w w' : ℝ → ℂ} (hw : LogPath w w') :
    residueLayer m (fun z => E z ^ m) r (2 * j + 1) =
      (∫ θ in -π..π, (deformation E (exp (w θ)) / exp (w θ)) ^ m *
        (amplitude (exp (w θ)) * exp (w θ) ^ j * (-I * w' θ))).re / (2 * π) := by
  rw [residueLayer_odd]
  exact integral_contour m hE (F := fun z => z ^ j) (by fun_prop) hr hr1 hw

/-- The scale parameter of the paper is real. -/
def expFactor (a : ℝ) (P : ℂ → ℂ) (v : ℂ) : ℂ :=
  exp ((a : ℂ) * P ((v - 223 / 10) / 38))

theorem residueExp_eq (m : ℕ) (a : ℝ) (P : ℂ → ℂ) :
    residueExp m a P = fun z => expFactor a P z ^ m := by
  funext z
  rw [residueExp, expFactor, ← Complex.exp_nat_mul, mul_assoc]

theorem expFactor_entire {P : ℂ → ℂ} (a : ℝ) (hP : Differentiable ℂ P) :
    Differentiable ℂ (expFactor a P) := by
  unfold expFactor
  fun_prop

end Copositive.Paper10.Residue
