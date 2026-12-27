import Copositive.Paper10.ContourDerivative
import Copositive.Paper10.ContourWeight
import Copositive.Paper10.Deformation
import Copositive.Paper10.ResidueIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The analytic phase and its polar derivative

We use the single branch on 0 < |t| < 1 with 1 − t in the right half-plane.
The separate argument p is the derivative of the deformation P.
-/

noncomputable section

namespace Copositive.Paper10.Contour

open Complex Set
open scoped Real ComplexConjugate

def ray (r θ : ℝ) : ℂ := (r : ℂ) * exp ((θ : ℂ) * I)

def polarW (θ : ℝ) : ℝ := (1 - Real.cos θ) / 2

variable {P p : ℂ → ℂ} {t : ℂ} {r θ : ℝ}

theorem exp_potential (P : ℂ → ℂ) (l : ℝ) (ht : t ≠ 1) :
    exp (potential P l t) = exp ((l : ℂ) * P (u t)) / (1 - t) ^ 2 := by
  rw [potential, exp_sub, two_mul, exp_add, exp_log (sub_ne_zero.mpr ht.symm), pow_two]

theorem potential_hasDerivAt (hP : ∀ z, HasDerivAt P (p z) z) (l : ℝ) (ht : t ≠ 0) (hu : ‖t‖ < 1) :
    HasDerivAt (potential P l) ((1 - 3 * X (scaled p l) t) / t) t := by
  have h₁ : 1 - t ∈ slitPlane := mem_slitPlane_iff.mpr (.inl (by
    rw [sub_re, one_re]
    linarith [re_le_norm t]))
  have h : 1 - t ≠ 0 := by intro he; exact zero_notMem_slitPlane (he ▸ h₁)
  have hv := hasDerivAt_residueV (mul_ne_zero ht (pow_ne_zero _ h))
  have hu' := (hv.sub_const (223/10)).div_const 38
  have he := ((hasDerivAt_id' t).const_sub 1).clog h₁
  convert! (((hP (u t)).comp t hu').const_mul (l : ℂ)).sub (he.const_mul 2) using 1
  unfold X scaled
  field_simp
  ring

theorem potential_deriv_mul (hP : ∀ z, HasDerivAt P (p z) z) (l : ℝ) (ht : t ≠ 0) (hu : ‖t‖ < 1) :
    deriv (potential P l) t * t = 1 - 3 * X (scaled p l) t := by
  rw [(potential_hasDerivAt hP l ht hu).deriv, div_mul_cancel₀ _ ht]

theorem ray_norm (hr : 0 ≤ r) (θ : ℝ) : ‖ray r θ‖ = r := by
  rw [ray, norm_mul, norm_real, Real.norm_of_nonneg hr, norm_exp_ofReal_mul_I, mul_one]

theorem ray_re (r θ : ℝ) : (ray r θ).re = r * Real.cos θ := by
  rw [ray, re_ofReal_mul, exp_ofReal_mul_I_re]

theorem ray_im (r θ : ℝ) : (ray r θ).im = r * Real.sin θ := by
  rw [ray, im_ofReal_mul, exp_ofReal_mul_I_im]

@[simp] theorem ray_zero (r : ℝ) : ray r 0 = r := by simp [ray]

theorem polarW_mem (θ : ℝ) : polarW θ ∈ Icc (0 : ℝ) 1 := by
  unfold polarW
  constructor <;> linarith [Real.cos_le_one θ, Real.neg_one_le_cos θ]

theorem angleW_ray (hr : 0 < r) (θ : ℝ) : angleW (ray r (θ/2)) = polarW θ := by
  rw [angleW, ray_im, ray_norm hr.le, mul_div_cancel_left₀ _ hr.ne', Real.sin_sq_eq_half_sub]
  rw [mul_div_cancel₀ θ (by norm_num : (2 : ℝ) ≠ 0)]
  unfold polarW
  ring

theorem ray_square (r θ : ℝ) : ray r (θ/2) ^ 2 = ray (r^2) θ := by
  rw [ray, ray, mul_pow, ofReal_pow, pow_two (exp _), ← exp_add]
  push_cast
  ring_nf

theorem potential_re_conj (hr : ∀ z, conj (P z) = P (conj z)) (l : ℝ) (z : ℂ) :
    (potential P l (conj z)).re = (potential P l z).re := by
  have hu : u (conj z) = conj (u z) := by simp [u, residueV, map_ofNat]
  have hn : ‖1 - conj z‖ = ‖1 - z‖ := by rw [← norm_conj (1 - z), map_sub, map_one]
  simp only [potential, sub_re, re_ofReal_mul, hu, ← hr, conj_re, two_mul, add_re, log_re, hn]

theorem ray_abs (r θ : ℝ) : ray r |θ| = ray r θ ∨ ray r |θ| = conj (ray r θ) := by
  rcases le_total 0 θ with h | h
  · exact Or.inl (by rw [abs_of_nonneg h])
  · right
    rw [abs_of_nonpos h]
    apply Complex.ext <;> simp [ray_re, ray_im]

theorem polarW_abs (θ : ℝ) : polarW |θ| = polarW θ := by simp [polarW]

theorem polarW_deriv (θ : ℝ) : HasDerivAt polarW (Real.sin θ / 2) θ := by
  simpa [polarW] using! ((Real.hasDerivAt_cos θ).const_sub 1).div_const 2

theorem ray_deriv {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d θ) (hr : 0 < f θ) :
    HasDerivAt (fun x => ray (f x) x) ((((d / f θ : ℝ) : ℂ) + I) * ray (f θ) θ) θ := by
  have he := ((hasDerivAt_id' (θ : ℂ)).mul_const I).cexp.comp_ofReal
  have hn := ofReal_ne_zero.mpr hr.ne'
  convert! hf.ofReal_comp.mul he using 1
  unfold ray
  push_cast
  field_simp

theorem polar_deriv (hP : ∀ z, HasDerivAt P (p z) z) (l : ℝ)
    {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d θ) (hr : 0 < f θ) (hu : f θ < 1) :
    HasDerivAt (fun x => (potential P l (ray (f x) x)).re)
      ((d / f θ) * (1 - 3 * (X (scaled p l) (ray (f θ) θ)).re) +
        3 * (X (scaled p l) (ray (f θ) θ)).im) θ := by
  have ht : ray (f θ) θ ≠ 0 := norm_ne_zero_iff.mp (by rw [ray_norm hr.le]; exact hr.ne')
  have ht' : ‖ray (f θ) θ‖ < 1 := by rwa [ray_norm hr.le]
  have he := (potential_hasDerivAt hP l ht ht').scomp θ (h := fun x => ray (f x) x) (ray_deriv hf hr)
  rw [smul_eq_mul, mul_assoc, mul_div_cancel₀ _ ht] at he
  have hre := reCLM.hasFDerivAt.comp_hasDerivAt θ he
  convert! hre using 1
  simp [mul_re]

end Copositive.Paper10.Contour
