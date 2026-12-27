import Copositive.Paper10.ContourGeometry
import Copositive.Paper10.ResidueMoments

/-!
# Covariance of the saddle function

The deformation enters through an arbitrary function p of u. In the application
p = λ P′. The algebra works without any regularity assumption on p.
-/

noncomputable section

namespace Copositive.Paper10.Contour

open Complex

def u (t : ℂ) : ℂ := (residueV t - 223/10) / 38

def X (p : ℂ → ℂ) (t : ℂ) : ℂ :=
  (1 - 3 * t) / (3 * (1 - t)) +
  (1 - 9 * t) * (1 + 3 * t) ^ 2 / (114 * t * (1 - t) ^ 3) * p (u t)

variable {s : ℂ}

theorem tau_den_ne (hs : 0 ≤ s.re) : 1 + 3 * s ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp at hh
  linarith

theorem tau_involutive (hd : 1 + 3 * s ≠ 0) : tau (tau s) = s := by
  have hh : 1 + 3 * tau s = 4 / (1 + 3 * s) := by
    unfold tau
    field_simp
    ring
  change (1 - tau s) / (1 + 3 * tau s) = s
  rw [hh, tau]
  generalize he : (1 + 3 * s) = d at hd ⊢
  field_simp
  rw [← he]
  ring

private theorem tau_factors (hd : 1 + 3 * s ≠ 0) :
    1 - tau s ^ 2 = 8 * s * (1 + s) / (1 + 3 * s) ^ 2 ∧
    1 + 3 * tau s ^ 2 = 4 * (1 + 3 * s ^ 2) / (1 + 3 * s) ^ 2 ∧
    1 - 9 * tau s ^ 2 = -8 * (1 - 3 * s) / (1 + 3 * s) ^ 2 := by
  unfold tau
  generalize he : (1 + 3 * s) = d at hd ⊢
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> rw [← he] <;> ring

theorem tau_invariant (hs : s ≠ 0) (hp : 1 - s ≠ 0) (hm : 1 + s ≠ 0) (hd : 1 + 3 * s ≠ 0) :
    residueV (tau s ^ 2) = residueV (s ^ 2) := by
  obtain ⟨h₁, h₂, -⟩ := tau_factors hd
  unfold residueV
  rw [h₁, h₂, tau, show 1 - s ^ 2 = (1 - s) * (1 + s) by ring]
  field_simp
  ring

set_option maxHeartbeats 600000 in
/-- Identity (C), expressed in the square-root variable. -/
theorem covariance (p : ℂ → ℂ) (hs : s ≠ 0) (hp : 1 - s ≠ 0) (hm : 1 + s ≠ 0)
    (hd : 1 + 3 * s ≠ 0) :
    4 * X p (tau s ^ 2) = 3 - 2 * X p (s ^ 2) - 3 * (1 - X p (s ^ 2)) * s - X p (s ^ 2) / s := by
  obtain ⟨h₁, h₂, h₃⟩ := tau_factors hd
  have hu : u (tau s ^ 2) = u (s ^ 2) := by rw [u, u, tau_invariant hs hp hm hd]
  unfold X
  rw [hu, h₁, h₂, h₃, tau, show 1 - s ^ 2 = (1 - s) * (1 + s) by ring]
  field_simp
  ring

/-- A saddle is sent to a zero at the transformed radius. -/
theorem transformed_zero (p : ℂ → ℂ) (hs : s ≠ 0) (hp : 1 - s ≠ 0) (hm : 1 + s ≠ 0)
    (hd : 1 + 3 * s ≠ 0) (h : X p (s ^ 2) = 3 * s / (1 + 3 * s)) :
    X p (tau s ^ 2) = 0 := by
  have e := covariance p hs hp hm hd
  rw [h] at e
  have hz : 4 * X p (tau s ^ 2) = 0 := by
    rw [e]
    field_simp
    ring
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

end Copositive.Paper10.Contour
