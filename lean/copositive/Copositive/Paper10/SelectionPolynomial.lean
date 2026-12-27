import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-!
# Selecting a polynomial in the exponential of the weight fraction

Interpolate on the exponential axis between three disjoint closed
intervals. The polynomial is selected once, independently of block length.
-/

noncomputable section

namespace Copositive.Paper10.Selection

open Real Set

variable {a b z u d ρ ε : ℝ}

/-- Real form of the conjugated symbol on the two square-root branches. -/
def sample (t s : ℝ) : ℝ := (3 - 2 * t - (3 * (1 - t) * s + t / s)) / 4

/-- The two outer intervals are sampled by the conjugated multipliers.
The inner interval is sampled by the original diagonal multiplier. -/
structure Fits (Q : Polynomial ℝ) (u d ρ ε : ℝ) : Prop where
  left : ∀ y ∈ Icc (-10 : ℝ) u, |Q.eval (exp y) - 1| ≤ ε
  right : ∀ y ∈ Icc (1 / 2 : ℝ) 10, |Q.eval (exp y) - 1| ≤ ε
  middle : ∀ y ∈ Icc (u + d) (u + ρ), |Q.eval (exp y) - (-8)| ≤ ε

private def ramp (a b z : ℝ) : ℝ := min 1 (max 0 ((z - a) / (b - a)))

private theorem ramp_zero (hab : a < b) (hz : z ≤ a) : ramp a b z = 0 := by
  rw [ramp, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz)
    (sub_nonneg.mpr hab.le)), min_eq_right zero_le_one]

private theorem ramp_one (hab : a < b) (hz : b ≤ z) : ramp a b z = 1 := by
  unfold ramp
  refine min_eq_left (le_max_of_le_right ?_)
  rw [le_div_iff₀ (sub_pos.mpr hab), one_mul]
  linarith

theorem select (hu : 0 ≤ u) (hd : 0 < d) (hdρ : d ≤ ρ) (huρ : u + ρ < 1 / 2)
    (hε : 0 < ε) : ∃ Q : Polynomial ℝ, Fits Q u d ρ ε := by
  let target (z : ℝ) := 1 - 9 * (ramp (exp u) (exp (u + d)) z -
    ramp (exp (u + ρ)) (exp (1 / 2)) z)
  have hc : Continuous target := by
    unfold target ramp
    fun_prop
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn (exp (-10)) (exp 10) target
    hc.continuousOn ε hε
  have hclose (y : ℝ) (hy : -10 ≤ y) (hy' : y ≤ 10) :
      |Q.eval (exp y) - target (exp y)| ≤ ε :=
    (hQ _ ⟨exp_le_exp.mpr hy, exp_le_exp.mpr hy'⟩).le
  have h₁ := exp_lt_exp.mpr (show u < u + d by linarith)
  have h₂ := exp_lt_exp.mpr huρ
  refine ⟨Q, ?_, ?_, ?_⟩
  · rintro y ⟨hy, hy'⟩
    have e := hclose y hy (by linarith)
    simpa only [target, ramp_zero h₁ (exp_le_exp.mpr hy'),
      ramp_zero h₂ (exp_le_exp.mpr (by linarith : y ≤ u + ρ)), sub_self, mul_zero, sub_zero] using e
  · rintro y ⟨hy, hy'⟩
    have e := hclose y (by linarith) hy'
    simpa only [target, ramp_one h₁ (exp_le_exp.mpr (by linarith : u + d ≤ y)),
      ramp_one h₂ (exp_le_exp.mpr hy), sub_self, mul_zero, sub_zero] using e
  · rintro y ⟨hy, hy'⟩
    have e := hclose y (by linarith) (by linarith)
    norm_num [target, ramp_one h₁ (exp_le_exp.mpr hy), ramp_zero h₂ (exp_le_exp.mpr hy')] at e ⊢
    exact e

end Copositive.Paper10.Selection
