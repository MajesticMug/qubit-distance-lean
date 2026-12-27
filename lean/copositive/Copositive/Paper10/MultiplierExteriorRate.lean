import Copositive.Paper10.SaddleTransfer
import Copositive.Paper10.RateUniform

/-!
# The pointwise exterior estimate for the critical contour

We keep the unshifted layer volume outside the integral. The remaining
factors are bounded on the critical contour even at the last layer.
-/

noncomputable section

namespace Copositive.Paper10.SaddleContour

open Real Set Local

variable {ι : Type*} [TopologicalSpace ι]

/-- The pointwise output of `Rate.uniform_tail` on the critical contour. -/
def ExteriorRate (C : SaddleContour ι) (F : ι → ℂ → ℂ) (p : ι) (u ρ σ W : ℝ) : Prop :=
  ∀ θ ∈ Icc (-π) π, ∀ n m i : ℕ, n = 6*m → i ≤ n →
    ∀ y : ℝ, 0 ≤ y → y ≤ 1 → (n : ℝ) * y = i → u + ρ ≤ y →
      volume n i * Rate.core m i (C.radius p θ) (exp (F p (C.zeta p θ)).re) W ≤ exp (n * (-σ))

end Copositive.Paper10.SaddleContour
