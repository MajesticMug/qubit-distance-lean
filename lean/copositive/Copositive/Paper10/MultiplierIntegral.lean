import Copositive.Paper10.MultiplierProduct
import Copositive.Paper10.ResidueLogPath

/-!
# Moving the two transforms through the residue

All transforms are finite. We keep the circle integrand entire in its
weight factor, and only introduce the square root on a parametrized contour.
-/

noncomputable section

namespace Copositive.Paper10.Multiplier

open Complex Residue Metric

variable {n m : ℕ} {E : ℂ → ℂ} {r : ℝ}

def atoms (t : ℂ) (x : Word n) : ℂ := atom (wt x) t

theorem atoms_entire (x : Word n) : Differentiable ℂ (fun t => atoms t x) := by
  unfold atoms atom
  split <;> fun_prop

theorem reflect_entire {F : ℂ → Word n → ℂ}
    (hF : ∀ x, Differentiable ℂ (fun t => F t x)) (x : Word n) :
    Differentiable ℂ (fun t => reflect (F t) x) := by
  unfold reflect
  apply Differentiable.fun_sum
  intro y _
  exact ((hF y).const_mul _).div_const _

theorem conjugate_entire (c : ℝ) (x : Word n) :
    Differentiable ℂ (fun t => conjugate c (atoms t) x) :=
  reflect_entire (F := fun t y => (c : ℂ) ^ wt y * reflect (atoms t) y)
    (fun y => (reflect_entire atoms_entire y).const_mul _) x

def sample (m : ℕ) (E : ℂ → ℂ) (r : ℝ) (F : ℂ → Word n → ℂ) (x : Word n) : ℝ :=
  ((2 * Real.pi * I)⁻¹ * ∮ t in C(0, r), kernel m E t * F t x).re

private theorem sample_transform (m : ℕ) (hE : Differentiable ℂ E) (hr : 0 < r) (hr1 : r < 1)
    {F : ℂ → Word n → ℂ} (hF : ∀ x, Differentiable ℂ (fun t => F t x)) (c : ℝ) :
    U (diagonal c (sample m E r F)) =
      sample m E r (fun t => reflect (fun y => (c : ℂ) ^ wt y * F t y)) := by
  funext x
  let coeff (y : Word n) : ℝ := chi x y * c ^ wt y / 2 ^ n
  let summand (y : Word n) (t : ℂ) := (coeff y : ℂ) * (kernel m E t * F t y)
  have hf (y : Word n) (_ : y ∈ Finset.univ) : CircleIntegrable (summand y) 0 r := by
    apply ContinuousOn.circleIntegrable hr.le
    intro t ht
    have hn := regular hr hr1 ht
    have hV := (hasDerivAt_residueV hn).continuousAt
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_const.mul
    apply ContinuousAt.mul _ (hF y t).continuousAt
    apply ContinuousAt.mul _ (hE.continuous.continuousAt.comp hV)
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero _ hn)
  have he : (fun t => kernel m E t * reflect (fun y => (c : ℂ) ^ wt y * F t y) x) =
      (fun t => ∑ y, summand y t) := by
    funext t
    rw [reflect, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    unfold summand coeff
    push_cast
    ring
  unfold sample
  rw [he, circleIntegral.integral_fun_sum hf, Finset.mul_sum, Complex.re_sum, U, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  unfold summand
  rw [circleIntegral.integral_const_mul, mul_left_comm, Complex.re_ofReal_mul, diagonal]
  unfold coeff
  ring

theorem ordinary_integral (m : ℕ) (hE : Differentiable ℂ E) (hr : 0 < r) (hr1 : r < 1)
    (c : ℝ) (x : Word (6 * m)) :
    ordinary c (residueH m E r) x =
      ((2 * Real.pi * I)⁻¹ * ∮ t in C(0, r), kernel m E t * conjugate c (atoms t) x).re := by
  have hu : U (residueH m E r) =
      sample m E r (n := 6 * m) (fun t => reflect (atoms t)) := by
    have hd : diagonal 1 (sample (n := 6 * m) m E r atoms) = residueH m E r := by
      funext y
      simp [diagonal, sample, residueH, residueLayer, atoms]
    have ht := sample_transform (n := 6 * m) m hE hr hr1 atoms_entire 1
    simpa only [hd, ofReal_one, one_pow, one_mul] using ht
  rw [ordinary, hu, sample_transform m hE hr hr1 (reflect_entire atoms_entire) c]
  rfl

/-- A continuous choice of square root on the lifted contour. -/
def root (w : ℂ) : ℂ := exp (w / 2)

theorem root_sq (w : ℂ) : root w ^ 2 = exp w := by
  rw [root, ← exp_nat_mul]
  push_cast
  congr 1
  ring

theorem conjugate_lifted (c : ℝ) (x : Word n) (w : ℂ) :
    conjugate c (atoms (exp w)) x =
      root w ^ wt x / root w * oddAmplitude c n (wt x) (root w) := by
  have hs : root w ≠ 0 := exp_ne_zero _
  apply mul_left_cancel₀ hs
  unfold atoms
  rw [← root_sq w, conjugate_atom x c hs, ← mul_assoc, mul_div_cancel₀ _ hs]

theorem ordinary_logPath (m : ℕ) (hE : Differentiable ℂ E) (hr : 0 < r) (hr1 : r < 1)
    (c : ℝ) (x : Word (6 * m)) {w w' : ℝ → ℂ} (hw : LogPath w w') :
    ordinary c (residueH m E r) x =
      ((2 * Real.pi * I)⁻¹ * ∫ θ in -Real.pi..Real.pi, w' θ * (exp (w θ) *
        (kernel m E (exp (w θ)) * (root (w θ) ^ wt x / root (w θ) *
        oddAmplitude c (6 * m) (wt x) (root (w θ)))))).re := by
  have hf (t : ℂ) (ht : 0 < ‖t‖) (ht1 : ‖t‖ < 1) :
      DifferentiableAt ℂ (fun z => kernel m E z * conjugate c (atoms z) x) t :=
    (kernel_differentiable m hE t ht ht1).mul (conjugate_entire c x t)
  rw [ordinary_integral m hE hr hr1, integral_logPath hf hr hr1 hw]
  simp only [conjugate_lifted]

end Copositive.Paper10.Multiplier
