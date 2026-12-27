import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.LiminfLimsup

/-!
# Qubit words and the distance question

We keep one entry per word. Thus neither the Fourier pairing nor its sign
inequalities involve binomial weights. The symbol 0 is the identity.
-/

noncomputable section

namespace Copositive.Paper10

open Filter

abbrev Word (n : ℕ) := Fin n → Fin 4

variable {n : ℕ}

def wt (x : Word n) : ℕ := (Finset.univ.filter fun i => x i ≠ 0).card

/-- Commutation sign of two one-site Pauli labels. -/
def sign (i j : Fin 4) : ℝ := if i = 0 ∨ j = 0 ∨ i = j then 1 else -1

def chi (x y : Word n) : ℝ := ∏ i, sign (x i) (y i)

/-- The self-dual normalization divides by the square root of the alphabet size to power n. -/
def U (f : Word n → ℝ) (x : Word n) : ℝ := (∑ y, chi x y * f y) / 2 ^ n

def T (f : Word n → ℝ) (x : Word n) : ℝ := (-1 : ℝ) ^ wt x * f x

def J (f : Word n → ℝ) : Word n → ℝ := U (T (U f))

def delta : ℝ := 30157254215770082444752 / 10 ^ 23

/-- Relative distance is evaluated at the original block lengths. -/
def distanceBound (code : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ N L d : ℕ → ℕ, Tendsto N atTop atTop →
    (∀ k, 2 ≤ L k) → (∀ k, code (N k) (L k) (d k)) →
    limsup (fun k => (d k : ℝ) / N k) atTop ≤ delta

end Copositive.Paper10
