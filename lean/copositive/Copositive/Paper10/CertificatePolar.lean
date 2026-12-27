import Copositive.Paper10.CertificateData
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! The radial part of (A), including the removable quotient at the endpoint. -/

noncomputable section

namespace Copositive.Paper10.Fourier

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem slope_check : contour.slope.model.within 0 1 1 1 = true := by decide +kernel
theorem chord_check : contour.chord.model.within 0 1 1 10 = true := by decide +kernel
theorem radius_check : radius.model.within 13 100 22 100 = true := by decide +kernel
theorem geometry_check : geometry.model.within 0 1 1 2 = true := by decide +kernel

theorem jet_chord (cs : List ℤ) (w : ℝ) :
    (jet cs).value.val (1 - 2*w) - cs.sum / (10 ^ 36 : ℝ) =
      w * (jet cs).chord.val (1 - 2*w) := by
  induction cs with
  | nil => simp [jet]
  | cons a cs ih =>
    simp only [jet, List.sum_cons, Int.cast_add, Expr.add_val, Expr.number_val,
      Expr.mul_val, Expr.sub_val, Expr.cosine_val, Expr.two_val, Nat.cast_pow, Nat.cast_ofNat]
    linear_combination (1 - 2*w) * ih

theorem jet_slope (cs : List ℤ) (w : ℝ) :
    HasDerivAt (fun t => (jet cs).value.val (1 - 2*t)) ((jet cs).slope.val (1 - 2*w)) w := by
  induction cs with
  | nil => simpa [jet] using hasDerivAt_const w (0 : ℝ)
  | cons a cs ih =>
    have hc : HasDerivAt (fun t : ℝ => 1 - 2*t) (-2) w := by
      simpa using ((hasDerivAt_id' w).const_mul 2).const_sub 1
    have h := (hc.mul ih).const_add ((a : ℝ) / 10 ^ 36)
    simp only [jet, Expr.add_val, Expr.number_val, Expr.mul_val, Expr.sub_val,
      Expr.cosine_val, Expr.two_val, Nat.cast_pow, Nat.cast_ofNat]
    rw [show ∀ a b c : ℝ, c * b - 2 * a = -2 * a + c * b by intros; ring]
    exact h

theorem circle_point (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z.re = 1 - 2*w := by
  have h : 0 ≤ 1 - (1 - 2*w)^2 := by nlinarith [hw.1, hw.2]
  refine ⟨⟨1 - 2*w, Real.sqrt (1 - (1 - 2*w)^2)⟩, ?_, rfl⟩
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [← pow_two, Real.sq_sqrt h, add_sub_cancel]
  rw [Real.sqrt_one]

end Copositive.Paper10.Fourier

namespace Copositive.Paper10.Contour

open Fourier

def certifiedQ (w : ℝ) := q.val (1 - 2*w)

theorem certified_deriv (w : ℝ) :
    HasDerivAt certifiedQ (contour.slope.val (1 - 2*w)) w := by
  have he : certifiedQ = fun t => delta + contour.value.val (1 - 2*t) := by
    funext t
    rw [certifiedQ, q, Expr.add_val, δ_val]
  rw [he]
  exact (jet_slope contourCoeffs w).const_add delta

theorem certified_slope (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    0 < deriv certifiedQ w ∧ deriv certifiedQ w < 1 := by
  obtain ⟨z, hz, hr⟩ := circle_point w hw
  rw [(certified_deriv w).deriv]
  simpa [hr] using contour.slope.range hz slope_check

theorem certified_chord (w : ℝ) : certifiedQ w - delta = w * contour.chord.val (1 - 2*w) := by
  have h := jet_chord contourCoeffs w
  rw [endpoint_zero, Int.cast_zero, zero_div, sub_zero] at h
  unfold certifiedQ q contour
  rw [Expr.add_val, δ_val, add_sub_cancel_left, h]

@[simp] theorem radius_val (w : ℝ) :
    Fourier.radius.val (1 - 2*w) = radius certifiedQ w := by
  simp only [Fourier.radius, Expr.div_val, Expr.sub_val, Expr.mul_val,
    Expr.three_val, radius, certifiedQ]

@[simp] theorem ell_val (c : ℝ) : Fourier.ell.val c = ell := by
  norm_num [Fourier.ell, ell]

theorem certified_geometry (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    let a := contour.chord.val (1 - 2*w)
    0 < a ∧ a < 1/10 ∧
      0 < (1 + 54/100 * (radius certifiedQ w + ell)) * a / (certifiedQ w * (1 - delta)) ∧
      (1 + 54/100 * (radius certifiedQ w + ell)) * a / (certifiedQ w * (1 - delta)) < 1/2 := by
  obtain ⟨z, hz, hr⟩ := circle_point w hw
  have ha := contour.chord.range hz chord_check
  have hg := geometry.range hz geometry_check
  rw [hr] at ha hg
  simp only [geometry, Expr.add_val, Expr.mul_val, Expr.div_val, Expr.sub_val, Expr.one_val,
    Expr.number_val, radius_val, ell_val, δ_val] at hg
  norm_num at ha hg ⊢
  rw [show q.val (1 - 2*w) = certifiedQ w by rw [certifiedQ]] at hg
  exact ⟨ha.1, ha.2, hg⟩

theorem certifiedPolar : PolarBounds certifiedQ where
  range w hw := by
    obtain ⟨z, hz, hr⟩ := circle_point w hw
    have hs := Fourier.radius.range hz radius_check
    rw [hr, radius_val] at hs
    obtain ⟨ha, ha', -⟩ := certified_geometry w hw
    have he := certified_chord w
    have hl : delta ≤ certifiedQ w := by linarith [mul_nonneg hw.1 ha.le]
    have hu : certifiedQ w < 1 := by nlinarith [hw.2, delta_bounds.2]
    refine ⟨ell_bounds.1.trans_le ?_, by norm_num at hs ⊢; exact hs.2⟩
    unfold ell radius
    apply (div_le_div_iff₀ (by linarith [delta_bounds.2]) (by linarith)).mpr
    linarith
  slope w hw := by
    obtain ⟨ha, ha', -, hg⟩ := certified_geometry w hw
    exact ⟨_, certified_chord w, ha, ha', hg⟩

end Copositive.Paper10.Contour
