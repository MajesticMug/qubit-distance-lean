import Copositive.Paper10.ContourCovariance
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Deformation of the coefficient phase

The real part of the logarithm is the only part used globally. The complex
logarithm is analytic on a neighborhood of the contours as their radii are
strictly less than one.
-/

noncomputable section

namespace Copositive.Paper10.Contour

def potential (P : ℂ → ℂ) (l : ℝ) (t : ℂ) : ℂ :=
  (l : ℂ) * P (u t) - 2 * Complex.log (1 - t)

def logW (P : ℂ → ℂ) (l : ℝ) (t : ℂ) : ℝ :=
  (potential P l t).re + 6 * Real.log (1 + 3 * Real.sqrt ‖t‖) - Real.log ‖t‖

def scaled (p : ℂ → ℂ) (l : ℝ) (z : ℂ) : ℂ := (l : ℂ) * p z

theorem logW_affine (P : ℂ → ℂ) (l : ℝ) (t : ℂ) :
    logW P l t = (1 - l) * logW P 0 t + l * logW P 1 t := by
  simp [logW, potential]
  ring

theorem X_affine (p : ℂ → ℂ) (l : ℝ) (t : ℂ) :
    X (scaled p l) t = (1 - (l : ℂ)) * X (fun _ => 0) t + (l : ℂ) * X p t := by
  unfold X scaled
  ring

end Copositive.Paper10.Contour
