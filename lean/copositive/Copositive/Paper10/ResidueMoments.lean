import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Three alternating moments

Writing the odd part of the word transform as a cyclic sum makes the cubic relation
for the three squared coordinates available. Two initial moments vanish. The third
supplies exactly the factor needed to differentiate the invariant `residueV`.
-/

noncomputable section

namespace Copositive.Paper10

def residueV (t : ℂ) : ℂ := (1 + 3 * t) ^ 3 / (t * (1 - t) ^ 2)

namespace Residue

def X (s : ℂ) := 1 + 3 * s ^ 2
def Y (s : ℂ) := s ^ 2 * (1 - s ^ 2) ^ 2
def disc (s : ℂ) := s * (1 - s ^ 2) * (1 - 9 * s ^ 2)

def b (s : ℂ) := (1 - s) / 2
def c (s : ℂ) := (-1 - s) / 2

def moment (i j : ℕ) (s : ℂ) : ℂ :=
  s * (s ^ 2) ^ i * (X s - 3 * s ^ 2) ^ j +
  b s * (c s - s) * (b s ^ 2) ^ i * (X s - 3 * b s ^ 2) ^ j +
  c s * (s - b s) * (c s ^ 2) ^ i * (X s - 3 * c s ^ 2) ^ j

private lemma moment_succ (i j : ℕ) (s : ℂ) :
    moment i (j + 1) s = X s * moment i j s - 3 * moment (i + 1) j s := by
  simp only [moment, pow_succ]
  ring

private lemma cubic_step (x y z : ℂ) (h : z * (x - 4 * z) ^ 2 = y) (i : ℕ) :
    16 * z ^ (i + 3) = y * z ^ i - x ^ 2 * z ^ (i + 1) + 8 * x * z ^ (i + 2) := by
  rw [← h]
  ring

private lemma moment_cubic (i : ℕ) (s : ℂ) :
    16 * moment (i + 3) 0 s =
      Y s * moment i 0 s - X s ^ 2 * moment (i + 1) 0 s + 8 * X s * moment (i + 2) 0 s := by
  have hs := cubic_step (X s) (Y s) (s ^ 2) (by unfold X Y; ring) i
  have hb := cubic_step (X s) (Y s) (b s ^ 2) (by unfold X Y b; ring) i
  have hc := cubic_step (X s) (Y s) (c s ^ 2) (by unfold X Y c; ring) i
  simp only [moment, pow_zero, mul_one]
  linear_combination s * hs + b s * (c s - s) * hb + c s * (s - b s) * hc

private lemma moment_zero (s : ℂ) : moment 0 0 s = 0 := by
  unfold moment b c
  ring

private lemma moment_one (s : ℂ) : moment 1 0 s = 0 := by
  unfold moment b c
  ring

private lemma moment_two (s : ℂ) : moment 2 0 s = disc s / 16 := by
  unfold moment b c disc
  ring

/-- Reducing a factor of `X - 3 y` or a cube of `y` preserves weighted degree.
The balance of exponents is what makes the final multiplier entire at `v = 0`. -/
private theorem reduceMoment (m i j k l : ℕ) (deg : i + j + k + 3 * l + 1 = 3 * m) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ s : ℂ, Y s ≠ 0 →
      X s ^ k * Y s ^ l * moment i j s = disc s * Y s ^ (m - 1) * q (residueV (s ^ 2)) := by
  match j, i with
  | 0, 0 =>
    refine ⟨fun _ => 0, differentiable_const _, fun s _ => ?_⟩
    rw [moment_zero, mul_zero, mul_zero]
  | 0, 1 =>
    refine ⟨fun _ => 0, differentiable_const _, fun s _ => ?_⟩
    rw [moment_one, mul_zero, mul_zero]
  | 0, 2 =>
    refine ⟨fun w => w ^ (k / 3) / 16, (differentiable_id.pow _).div_const _, fun s hs => ?_⟩
    have hx : X s ^ k = (X s ^ 3) ^ (k / 3) := by
      rw [← pow_mul, show 3 * (k / 3) = k by omega]
    have hv : residueV (s ^ 2) = X s ^ 3 / Y s := rfl
    dsimp only
    rw [moment_two, hx, hv, div_pow, show m - 1 = l + k / 3 by omega, pow_add]
    field_simp
  | 0, i + 3 =>
    obtain ⟨p, hp, ep⟩ := reduceMoment m i 0 k (l + 1) (by omega)
    obtain ⟨q, hq, eq⟩ := reduceMoment m (i + 1) 0 (k + 2) l (by omega)
    obtain ⟨r, hr, er⟩ := reduceMoment m (i + 2) 0 (k + 1) l (by omega)
    refine ⟨fun w => (p w - q w + 8 * r w) / 16,
      ((hp.sub hq).add ((differentiable_const _).mul hr)).div_const _, fun s hs => ?_⟩
    linear_combination
      X s ^ k * Y s ^ l / 16 * moment_cubic i s + (ep s hs - eq s hs) / 16 + er s hs / 2
  | j + 1, i =>
    obtain ⟨p, hp, ep⟩ := reduceMoment m i j (k + 1) l (by omega)
    obtain ⟨q, hq, eq⟩ := reduceMoment m (i + 1) j k l (by omega)
    refine ⟨fun w => p w - 3 * q w, hp.sub ((differentiable_const _).mul hq), fun s hs => ?_⟩
    linear_combination X s ^ k * Y s ^ l * moment_succ i j s + ep s hs - 3 * eq s hs
termination_by i + 2 * j
decreasing_by all_goals omega

theorem moment_entire (m i j : ℕ) (deg : i + j + 1 = 3 * m) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ s : ℂ, Y s ≠ 0 →
      moment i j s = disc s * Y s ^ (m - 1) * q (residueV (s ^ 2)) := by
  simpa using reduceMoment m i j 0 0 (by omega)

end Residue

end Copositive.Paper10
