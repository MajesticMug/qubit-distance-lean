import Copositive.Paper10.ResidueTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Exactness on the punctured plane

The test integrand is the derivative of a single-valued primitive away from
0 and 1. The primitive is entire in the invariant variable, allowing an
essential singularity of the original integrand at either puncture.
-/

noncomputable section

namespace Copositive.Paper10

open Complex Metric

theorem hasDerivAt_residueV {t : ℂ} (ht : t * (1 - t) ^ 2 ≠ 0) :
    HasDerivAt residueV ((1 + 3 * t) ^ 2 * (1 - t) * (9 * t - 1) / (t * (1 - t) ^ 2) ^ 2) t := by
  have hn := (((hasDerivAt_id' t).const_mul 3).const_add 1).pow 3
  have hd := (hasDerivAt_id' t).mul (((hasDerivAt_id' t).const_sub 1).pow 2)
  convert! hn.div hd ht using 1
  simp only [Pi.mul_apply, Pi.pow_apply]
  ring

namespace Residue

def kernel (m : ℕ) (E : ℂ → ℂ) (t : ℂ) : ℂ :=
  (1 + 3 * t) ^ 2 / (t * (1 - t) ^ 2) ^ (m + 1) * E (residueV t)

variable {m : ℕ} {E : ℂ → ℂ} {r : ℝ}

private lemma factor_test (x : Word (6 * m)) (hx : Odd (wt x)) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ t : ℂ, t * (1 - t) ^ 2 ≠ 0 →
      test x t = (1 - t) * (1 - 9 * t) * (t * (1 - t) ^ 2) ^ (m - 1) * q (residueV t) := by
  obtain ⟨i, hi⟩ := hx
  have hle : wt x ≤ 6 * m := by
    simpa [wt] using (Finset.card_filter_le Finset.univ (fun a => x a ≠ 0))
  obtain ⟨j, hj⟩ : Odd (6 * m - wt x) := Nat.odd_iff.mpr (by omega)
  obtain ⟨q, hq, eq⟩ := moment_entire m i j (by omega)
  refine ⟨q, hq, fun t ht => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s : ℂ, s ^ 2 = t := ⟨_, Complex.cpow_nat_inv_pow t (n := 2) (by decide)⟩
  have hs : s ≠ 0 := by
    intro hz
    simp [hz] at ht
  apply mul_left_cancel₀ hs
  rw [test_moment x i j hi hj, eq s ht]
  unfold disc Y
  ring

theorem primitive (hE : Differentiable ℂ E) (x : Word (6 * m)) (hx : Odd (wt x)) :
    ∃ g : ℂ → ℂ, ∀ t : ℂ, t * (1 - t) ^ 2 ≠ 0 →
      HasDerivAt g (kernel m E t * test x t) t := by
  obtain ⟨q, hq, eq⟩ := factor_test x hx
  obtain ⟨g, hg⟩ := (hE.neg.mul hq).isExactOn_univ
  have hm : m ≥ 1 := by
    have hle : wt x ≤ 6 * m := by
      simpa [wt] using (Finset.card_filter_le Finset.univ (fun a => x a ≠ 0))
    obtain ⟨_, h⟩ := hx
    omega
  refine ⟨g ∘ residueV, fun t ht => ?_⟩
  convert! (hg (residueV t) (Set.mem_univ _)).comp t (hasDerivAt_residueV ht) using 1
  simp only [Pi.mul_apply, Pi.neg_apply]
  rw [kernel, eq t ht, show m + 1 = m - 1 + 2 by omega, pow_add]
  field_simp
  ring

lemma regular (hr : 0 < r) (hr1 : r < 1) {t : ℂ} (ht : t ∈ sphere (0 : ℂ) r) :
    t * (1 - t) ^ 2 ≠ 0 := by
  rw [mem_sphere_zero_iff_norm] at ht
  have h0 : t ≠ 0 := norm_pos_iff.mp (ht ▸ hr)
  have h1 : 1 - t ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, norm_one] at ht
    exact hr1.ne ht.symm
  exact mul_ne_zero h0 (pow_ne_zero _ h1)

theorem integral_zero (hE : Differentiable ℂ E) (hr : 0 < r) (hr1 : r < 1)
    (x : Word (6 * m)) (hx : Odd (wt x)) :
    (∮ t in C(0, r), kernel m E t * test x t) = 0 := by
  obtain ⟨g, hg⟩ := primitive hE x hx
  exact circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := g) hr.le
    (fun t ht => (hg t (regular hr hr1 ht)).hasDerivWithinAt)

lemma integrable (m k : ℕ) (hE : Differentiable ℂ E) (hr : 0 < r) (hr1 : r < 1) :
    CircleIntegrable (fun t => kernel m E t * atom k t) 0 r := by
  apply ContinuousOn.circleIntegrable hr.le
  intro t ht
  have hn := regular hr hr1 ht
  have hV := (hasDerivAt_residueV hn).continuousAt
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.mul
  · apply ContinuousAt.mul _ (hE.continuous.continuousAt.comp hV)
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero _ hn)
  · unfold atom
    split <;> fun_prop

end Residue

end Copositive.Paper10
