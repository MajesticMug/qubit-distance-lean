import Copositive.Paper10.ContourLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Weight comparison along the deformed contour

We differentiate in the angle. This avoids dividing by sin θ at either
endpoint. The input is precisely negativity of G in the unit-circle
coordinates of the finite sign certificate.
-/

noncomputable section

namespace Copositive.Paper10.Contour

open Complex Set
open scoped Real ComplexConjugate

variable {q : ℝ → ℝ} {P p : ℂ → ℂ} {θ : ℝ}

/-- The last clause of the certificate in unit-circle coordinates. -/
def NegativeG (q : ℝ → ℝ) (p : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 →
    let w := (1 - z.re) / 2
    ∃ x y : ℝ, X p (z * (radius q w : ℂ) ^ 2) = (x : ℂ) + I * z.im * y ∧
      2 * ((q w - x) * deriv q w / (q w * (1 - q w)) + y) < 0

theorem PolarBounds.polar_range (h : PolarBounds q) (θ : ℝ) :
    0 < radius q (polarW θ) ∧ radius q (polarW θ) ^ 2 < 1 := by
  obtain ⟨hl, hu⟩ := h.range _ (polarW_mem θ)
  constructor <;> nlinarith

theorem PolarBounds.radius_deriv (h : PolarBounds q)
    {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (hq : DifferentiableAt ℝ q w) :
    HasDerivAt (radius q) (radius q w * deriv q w / (q w * (1 - q w))) w := by
  have hq₀ : 0 < q w := by linarith [(h.q_bounds hw).1, delta_bounds.1]
  have hq₁ : 0 < 1 - q w := by linarith [(h.q_bounds hw).2]
  have hn : 3 - 3 * q w ≠ 0 := by linarith
  convert! hq.hasDerivAt.div ((hq.hasDerivAt.const_mul 3).const_sub 3) hn using 1
  unfold radius
  field_simp
  ring

theorem PolarBounds.arc_deriv (h : PolarBounds q)
    (hq : ∀ w ∈ Icc (0 : ℝ) 1, 0 < deriv q w) (θ : ℝ) :
    HasDerivAt (fun x => radius q (polarW x))
      (radius q (polarW θ) * (deriv q (polarW θ) / (q (polarW θ) * (1 - q (polarW θ)))) *
        Real.sin θ / 2) θ := by
  have hw := polarW_mem θ
  have hd := differentiableAt_of_deriv_ne_zero (hq _ hw).ne'
  convert! (h.radius_deriv hw hd).comp θ (polarW_deriv θ) using 1
  ring

theorem logW_on_ray (P : ℂ → ℂ) (l : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    logW P l (ray (r^2) θ) =
      (potential P l (ray (r^2) θ)).re + 6 * Real.log (1 + 3*r) - 2 * Real.log r := by
  rw [logW, ray_norm (sq_nonneg r), Real.sqrt_sq hr.le, Real.log_pow]
  norm_num

private theorem weight_deriv (hP : ∀ z, HasDerivAt P (p z) z)
    {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d θ) (hr : ∀ x, 0 < f x) (hu : f θ ^ 2 < 1) :
    HasDerivAt (fun x => logW P 1 (ray (f x ^ 2) x))
      (6 * d / f θ * (3 * f θ / (1 + 3 * f θ) - (X p (ray (f θ ^ 2) θ)).re) +
        3 * (X p (ray (f θ ^ 2) θ)).im) θ := by
  have hn := hr θ
  have hp := polar_deriv hP 1 (f := fun x => f x ^ 2) (hf.pow 2) (by positivity) hu
  have he := (((hf.const_mul 3).const_add 1).log (by dsimp; positivity)).const_mul 6
  have hl := (hf.log hn.ne').const_mul 2
  have hs : scaled p 1 = p := by funext z; simp [scaled]
  rw [hs] at hp
  simp_rw [logW_on_ray P 1 (hr _)]
  convert! (hp.add he).sub hl using 1
  norm_num
  field_simp
  ring

theorem PolarBounds.weight_arc_deriv (h : PolarBounds q)
    (hq : ∀ w ∈ Icc (0 : ℝ) 1, 0 < deriv q w)
    (hP : ∀ z, HasDerivAt P (p z) z) (hG : NegativeG q p) (θ : ℝ) :
    ∃ G : ℝ, G < 0 ∧
      HasDerivAt (fun x => logW P 1 (ray (radius q (polarW x) ^ 2) x))
        (3 * G * Real.sin θ / 2) θ := by
  have he := hG _ (norm_exp_ofReal_mul_I θ)
  rw [exp_ofReal_mul_I_re] at he
  change ∃ x y : ℝ, X p (exp ((θ : ℂ) * I) * (radius q (polarW θ) : ℂ) ^ 2) = _ ∧ _ at he
  obtain ⟨x, y, hxy, hneg⟩ := he
  refine ⟨_, hneg, ?_⟩
  rw [exp_ofReal_mul_I_im, mul_comm (exp _), ← ofReal_pow] at hxy
  change X p (ray (radius q (polarW θ) ^ 2) θ) = _ at hxy
  have hd := weight_deriv hP (h.arc_deriv hq θ) (fun x => (h.polar_range x).1)
    (h.polar_range θ).2
  rw [hxy, ← h.distance_eq (polarW_mem θ)] at hd
  convert! hd using 1
  have hn := (h.polar_range θ).1
  unfold polarW at hn ⊢
  simp only [add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
  field_simp
  ring

theorem PolarBounds.weight_strict (h : PolarBounds q)
    (hq : ∀ w ∈ Icc (0 : ℝ) 1, 0 < deriv q w)
    (hP : ∀ z, HasDerivAt P (p z) z) (hPr : ∀ z, conj (P z) = P (conj z))
    (hG : NegativeG q p) (hn : θ ≠ 0) (hθ : |θ| ≤ π) :
    logW P 1 (ray (radius q (polarW θ) ^ 2) θ) < logW P 1 ((ell : ℂ) ^ 2) := by
  let f := fun x => logW P 1 (ray (radius q (polarW x) ^ 2) x)
  have hanti : StrictAntiOn f (Icc 0 π) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro x _
      obtain ⟨G, -, hd⟩ := h.weight_arc_deriv hq hP hG x
      exact hd.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨G, hg, hd⟩ := h.weight_arc_deriv hq hP hG x
      unfold f
      rw [hd.deriv]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith)
        (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)) (by norm_num)
  have he := hanti ⟨le_rfl, Real.pi_pos.le⟩ ⟨abs_nonneg θ, hθ⟩ (abs_pos.mpr hn)
  have hw : polarW 0 = 0 := by simp [polarW]
  unfold f at he
  rw [polarW_abs, hw, h.at_zero, ray_zero, ofReal_pow] at he
  rcases ray_abs (radius q (polarW θ) ^ 2) θ with hz | hz
  · rwa [hz] at he
  · rw [hz, logW, potential_re_conj hPr, norm_conj] at he
    exact he

end Copositive.Paper10.Contour
