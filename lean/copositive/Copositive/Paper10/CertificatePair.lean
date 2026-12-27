import Copositive.Paper10.CertificateData
import Copositive.Paper10.ContourCovariance

/-!
# Complex expressions with a divided imaginary part

A pair (a,b) represents a + i Im(z) b on the unit circle. The expression b
is evaluated even at the real endpoints. Division uses the norm square.
-/

noncomputable section

namespace Copositive.Paper10.Fourier

structure Pair where
  re : Expr
  im : Expr

namespace Pair

open Complex

def sin2 := 1 - Expr.cosine * Expr.cosine

def val (p : Pair) (z : ℂ) : ℂ := (p.re.val z.re : ℂ) + I * z.im * p.im.val z.re

def scalar (a : Expr) : Pair := ⟨a, 0⟩

instance (n : ℕ) : OfNat Pair n := ⟨scalar (OfNat.ofNat n)⟩

instance : Add Pair := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Sub Pair := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul Pair := ⟨fun a b =>
  ⟨a.re * b.re - a.im * b.im * sin2, a.re * b.im + a.im * b.re⟩⟩
instance : Inv Pair := ⟨fun a =>
  let d := a.re * a.re + a.im * a.im * sin2
  ⟨a.re / d, (-a.im) / d⟩⟩
instance : Div Pair := ⟨fun a b => a * b⁻¹⟩

variable {z : ℂ}

theorem sin2_val (hz : ‖z‖ = 1) : sin2.val z.re = z.im * z.im := by
  simp only [sin2, Expr.sub_val, Expr.one_val, Expr.mul_val, Expr.cosine_val]
  have h := Complex.sq_norm_sub_sq_re z
  rw [hz] at h
  nlinarith

@[simp] theorem val_re (a : Pair) : (a.val z).re = a.re.val z.re := by simp [val]
@[simp] theorem val_im (a : Pair) : (a.val z).im = z.im * a.im.val z.re := by simp [val]
@[simp] theorem scalar_val (a : Expr) : (scalar a).val z = (a.val z.re : ℂ) := by
  simp only [val, scalar, Expr.zero_val, ofReal_zero, mul_zero, add_zero]

@[simp] theorem one_val : (1 : Pair).val z = 1 := by
  change (scalar 1).val z = 1
  simp
@[simp] theorem three_val : (3 : Pair).val z = 3 := by
  change (scalar 3).val z = 3
  simp
@[simp] theorem nine_val : (9 : Pair).val z = 9 := by
  change (scalar 9).val z = 9
  simp

@[simp] theorem add_val (a b : Pair) : (a+b).val z = a.val z + b.val z := by
  apply Complex.ext
  · rw [val_re, add_re, val_re, val_re]; rfl
  · rw [val_im, add_im, val_im, val_im, ← mul_add]; rfl

@[simp] theorem sub_val (a b : Pair) : (a-b).val z = a.val z - b.val z := by
  apply Complex.ext
  · rw [val_re, sub_re, val_re, val_re]; rfl
  · rw [val_im, sub_im, val_im, val_im, ← mul_sub]; rfl

theorem mul_val (a b : Pair) (hz : ‖z‖ = 1) : (a*b).val z = a.val z * b.val z := by
  apply Complex.ext
  · rw [val_re, mul_re, val_re, val_re, val_im, val_im]
    change a.re.val z.re * b.re.val z.re - a.im.val z.re * b.im.val z.re * sin2.val z.re = _
    rw [sin2_val hz]
    ring
  · rw [val_im, mul_im, val_re, val_re, val_im, val_im]
    change z.im * (a.re.val z.re * b.im.val z.re + a.im.val z.re * b.re.val z.re) = _
    ring

theorem inv_val (a : Pair) (hz : ‖z‖ = 1) : (a⁻¹).val z = (a.val z)⁻¹ := by
  let d := a.re * a.re + a.im * a.im * sin2
  have hd : d.val z.re = normSq (a.val z) := by
    simp only [d, Expr.add_val, Expr.mul_val, sin2_val hz, normSq_apply, val_re, val_im]
    ring
  apply Complex.ext
  · rw [val_re, inv_re, val_re]
    change a.re.val z.re / d.val z.re = _
    rw [hd]
  · rw [val_im, inv_im, val_im]
    change z.im * (-a.im.val z.re / d.val z.re) = _
    rw [hd]
    ring

theorem div_val (a b : Pair) (hz : ‖z‖ = 1) : (a/b).val z = a.val z / b.val z := by
  change (a*b⁻¹).val z = _
  rw [mul_val _ _ hz, inv_val _ hz, div_eq_mul_inv]

end Pair
