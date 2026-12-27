import Copositive.Paper10.RealMinimum
import Copositive.Paper10.RateScale
import Copositive.Paper10.Inverse

/-!
# The two real comparisons in the coefficient estimate

The two generating factors are the positive ray values of the exponential
of the potential. The comparisons below are in the order used by
`Rate.uniform_scale`.
-/

noncomputable section

namespace Copositive.Paper10.Contour

open Real Set

variable {P p : ℂ → ℂ} {l x s t r lo hi ρ K : ℝ}

theorem weight_real_eq (P : ℂ → ℂ) (l : ℝ) (ht : 0 < t) :
    Rate.weight t (exp (potential P l t).re) = exp (logW P l t) := by
  have h := Rate.weight_eq_exp_logW P l (Complex.ofReal_ne_zero.mpr ht.ne')
  rwa [Complex.norm_real, Real.norm_of_nonneg ht.le] at h

theorem real_minima (hP : ∀ z, HasDerivAt P (p z) z) (hlo : 0 < lo) (hhi : hi < 1)
    (ha : StrictAntiOn (realX (scaled p l)) (Icc lo hi)) (hr : r ∈ Icc lo hi)
    (hc : realX (scaled p l) r = Rate.density r) (ht : t ∈ Icc lo hi)
    (he : realX (scaled p l) t = x) :
    Rate.phase x t (exp (potential P l t).re) ≤ Rate.phase x r (exp (potential P l r).re) ∧
    Rate.weight r (exp (potential P l r).re) ≤ Rate.weight t (exp (potential P l t).re) := by
  refine ⟨phase_minimum hP hlo hhi ha ht he hr, ?_⟩
  rw [weight_real_eq P l (hlo.trans_le hr.1), weight_real_eq P l (hlo.trans_le ht.1)]
  exact exp_le_exp.mpr (logW_minimum hP hlo hhi ha hr hc ht)

/-- Use the same inverse interval to compare both the moving saddle and
the critical point. Here s denotes the square root of the critical radius. -/
theorem InverseControl.real_minima (h : InverseControl (scaled p l) s lo hi ρ K)
    (hP : ∀ z, HasDerivAt P (p z) z) (hlo : 0 < lo) (hhi : hi < 1) (hs : 0 < s)
    (hc : realX (scaled p l) (s^2) = 3*s / (1+3*s)) (ht : t ∈ Icc lo hi)
    (he : realX (scaled p l) t = x) :
    Rate.phase x t (exp (potential P l t).re) ≤
      Rate.phase x (s^2) (exp (potential P l ((s : ℂ)^2)).re) ∧
    Rate.weight (s^2) (exp (potential P l ((s : ℂ)^2)).re) ≤
      Rate.weight t (exp (potential P l t).re) := by
  have hc' : realX (scaled p l) (s^2) = Rate.density (s^2) := by
    rwa [Rate.density, sqrt_sq hs.le]
  simpa only [Complex.ofReal_pow] using
    Contour.real_minima hP hlo hhi h.anti h.criticalMem hc' ht he

end Copositive.Paper10.Contour
