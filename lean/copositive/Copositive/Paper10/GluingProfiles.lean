import Copositive.Paper10.Basic
import Mathlib.Analysis.Complex.Exponential

/-!
# Individual hypotheses for assembling a qubit dual test

The length `n` is the original length. Padding, where used, is already contracted
out. Each pair is measured with the same positive weight per word. No bound on
how soon the estimates hold is needed uniformly in the chosen critical point,
transition width or rate tolerance.
-/

noncomputable section

namespace Copositive.Paper10

open Filter Real

/-- A single pair works for all words, including both multiplier signs below γ. -/
def HasTest (n L : ℕ) (γ : ℝ) : Prop :=
  ∃ f h : Word n → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ h x) ∧
    ∀ x, γ ≤ (wt x : ℝ) / n → U f x + J h x + f x / L < 0

def tailThreshold : ℝ := 3168 / 10000

abbrev DualPair (n : ℕ) := (Word n → ℝ) × (Word n → ℝ)

inductive SignedEntry
  | first
  | second
  | margin

variable {n : ℕ}

/-- The margin has its sign reversed so that all three targets are lower bounds. -/
def weightedEntry (v : Word n → ℝ) (L : ℕ) (p : DualPair n) (x : Word n) : SignedEntry → ℝ
  | .first => v x * p.1 x
  | .second => v x * p.2 x
  | .margin => v x * (-(U p.1 x + J p.2 x + p.1 x / L))

/-- Bounds for one critical point u. The loss η in exponential rates can absorb
constant factors and polynomial powers of n. Only adverse signs need bounds. -/
def LocalProfile (v : Word n → ℝ) (L : ℕ) (u d ρ σ C η : ℝ) (p : DualPair n) : Prop :=
  ∀ x j,
    let t := (wt x : ℝ) / n
    let e := weightedEntry v L p x j
    (-exp (n * η) ≤ e) ∧
    (u + ρ < t → -exp (n * (-σ)) ≤ e) ∧
    (t ≤ u + ρ → j ≠ .margin → 0 ≤ e) ∧
    (u + d ≤ t → t ≤ u + ρ → exp (n * (-(C * (t - u)^2) - η)) ≤ e)

/-- Bounds for one far-tail pair. No padding is required for this pair. -/
def TailProfile (v : Word n → ℝ) (L : ℕ) (η : ℝ) (p : DualPair n) : Prop :=
  ∀ x j,
    let e := weightedEntry v L p x j
    (-exp (n * η) ≤ e) ∧
    (j ≠ .margin → 0 ≤ e) ∧
    (tailThreshold ≤ (wt x : ℝ) / n → exp (n * (-η)) ≤ e)

/-- Only the radius, tail gap and quadratic constant are common to all critical points. -/
def LocalProfiles (v : ∀ n, Word n → ℝ) : Prop :=
  ∃ b ρ σ C : ℝ, tailThreshold < b ∧ 0 < ρ ∧ 0 < σ ∧ 0 < C ∧
    ∀ u ∈ Set.Icc delta b, ∀ d ∈ Set.Ioo 0 ρ, ∀ η : ℝ, 0 < η →
      ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, 2 ≤ L → ∃ p, LocalProfile (v n) L u d ρ σ C η p

def TailProfiles (v : ∀ n, Word n → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, 2 ≤ L → ∃ p, TailProfile (v n) L η p

def Profiles : Prop :=
  ∃ v : ∀ n, Word n → ℝ, (∀ n x, 0 < v n x) ∧ LocalProfiles v ∧ TailProfiles v

end Copositive.Paper10
