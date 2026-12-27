import Copositive.Paper10.CertificateSigns
import Copositive.Paper10.Center

/-!
# Concrete data for the contour proof

The derivative polynomial is integrated coefficient by coefficient. This
gives the entire primitive vanishing at zero and fixes its real symmetry.
The final theorem supplies all the finite data without sign hypotheses.
-/

noncomputable section

namespace Copositive.Paper10.Fourier

open ComplexConjugate

def primitive (t : ℂ) (k : ℕ) : List ℤ → ℂ
  | [] => 0
  | a :: cs => (a / (10^36 : ℂ) / (k+1)) * t^(k+1) + primitive t (k+1) cs

theorem primitive_zero (k : ℕ) (cs : List ℤ) : primitive 0 k cs = 0 := by
  induction cs generalizing k with
  | nil => rfl
  | cons a cs ih => simp [primitive, ih]

theorem primitive_conj (t : ℂ) (k : ℕ) (cs : List ℤ) :
    conj (primitive t k cs) = primitive (conj t) k cs := by
  induction cs generalizing k with
  | nil => simp [primitive]
  | cons a cs ih => simp [primitive, ih, map_ofNat]

theorem primitive_hasDerivAt (t : ℂ) (k : ℕ) (cs : List ℤ) :
    HasDerivAt (fun z => primitive z k cs) (t^k * horner t cs) t := by
  induction cs generalizing k with
  | nil => simpa [primitive, horner] using (hasDerivAt_const t (0 : ℂ))
  | cons a cs ih =>
    have hc := (hasDerivAt_pow (k+1) t).const_mul ((a : ℂ) / 10^36 / (k+1))
    have hd := hc.add (ih (k+1))
    have hn : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [horner]
    rw [show t^k * (a / (10^36 : ℂ) + t * horner t cs) =
        (a / (10^36 : ℂ) / (k+1)) * (((k+1 : ℕ) : ℂ) * t^(k+1-1)) +
          t^(k+1) * horner t cs by
      rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
      field_simp
      ring]
    exact hd

theorem jet_continuous (cs : List ℤ) :
    Continuous (jet cs).value.val ∧ Continuous (jet cs).slope.val := by
  induction cs with
  | nil =>
    constructor
    · exact continuous_const
    · exact continuous_const
  | cons a cs ih =>
    constructor
    · exact continuous_const.add (continuous_id.mul ih.1)
    · exact (continuous_id.mul ih.2).sub (continuous_const.mul ih.1)

end Copositive.Paper10.Fourier

namespace Copositive.Paper10.Contour

open Fourier Complex ComplexConjugate

def certifiedPrimitive (t : ℂ) := (multiplier.val 0 : ℂ) * primitive t 0 derivative

theorem certifiedPrimitive_zero : certifiedPrimitive 0 = 0 := by
  rw [certifiedPrimitive, primitive_zero, mul_zero]

theorem certifiedPrimitive_conj (t : ℂ) : conj (certifiedPrimitive t) = certifiedPrimitive (conj t) := by
  rw [certifiedPrimitive, map_mul, conj_ofReal, primitive_conj, certifiedPrimitive]

theorem certifiedPrimitive_deriv (t : ℂ) : HasDerivAt certifiedPrimitive (certifiedP t) t := by
  have h := (primitive_hasDerivAt t 0 derivative).const_mul (multiplier.val 0 : ℂ)
  rw [pow_zero, one_mul] at h
  exact h

theorem certified_smooth : Continuous (deriv certifiedQ) := by
  have he : deriv certifiedQ = fun w => contour.slope.val (1 - 2*w) := by
    funext w
    exact (certified_deriv w).deriv
  have hc (cs : List ℤ) : Continuous (fun w : ℝ => (jet cs).slope.val (1 - 2*w)) :=
    (jet_continuous cs).2.comp (show Continuous (fun w : ℝ => 1 - 2*w) by fun_prop)
  rw [he]
  unfold contour
  exact hc contourCoeffs

theorem certifiedData : Data certifiedQ certifiedPrimitive certifiedP where
  angular := certifiedAngular
  negative := certifiedNegativeG
  curve := continuous_iff_continuousAt.mpr fun w => (certified_deriv w).continuousAt
  smooth := certified_smooth
  slope w hw := (certified_slope w hw).1
  entire := certifiedP_differentiable
  real := certifiedP_conj
  primitive := certifiedPrimitive_deriv
  symmetry := certifiedPrimitive_conj
  endpoint := by rw [realX, ofReal_pow, certified_endpoint, ofReal_re]

theorem certified : ∃ q P p, Data q P p :=
  ⟨certifiedQ, certifiedPrimitive, certifiedP, certifiedData⟩

end Copositive.Paper10.Contour
