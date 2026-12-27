import Copositive.Paper10.Basic
import Copositive.Paper10.ResidueMoments
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# The odd part of the Fourier transform

The variable on a coefficient circle is `t`. We take either square root `s` of
`t` only to prove a pointwise polynomial identity. No choice of branch is needed
on the contour.
-/

noncomputable section

namespace Copositive.Paper10.Residue

def atom (k : ℕ) (t : ℂ) : ℂ := if k % 2 = 1 then t ^ (k / 2) else 0

private lemma atom_sq (k : ℕ) (s : ℂ) : 2 * s * atom k (s ^ 2) = s ^ k - (-s) ^ k := by
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_pow, sub_self, atom, if_neg (by have := Nat.even_iff.mp he; omega), mul_zero]
  · rw [ho.neg_pow, atom, if_pos (Nat.odd_iff.mp ho), ← pow_mul]
    conv_rhs => rw [show k = 2 * (k / 2) + 1 by have := Nat.odd_iff.mp ho; omega, pow_succ]
    ring

private lemma symbol_transform (x : Fin 4) (s : ℂ) :
    (∑ y : Fin 4, (sign x y : ℂ) * (if y ≠ 0 then s else 1) / 2) =
      if x ≠ 0 then (1 - s) / 2 else (1 + 3 * s) / 2 := by
  fin_cases x <;> simp +decide [Fin.sum_univ_four, sign] <;> ring

variable {n : ℕ}

private lemma counts (x : Word n) :
    (Finset.univ.filter fun i => ¬x i ≠ 0).card = n - wt x := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => x i ≠ 0)
  rw [Finset.card_univ, Fintype.card_fin] at h
  unfold wt
  omega

theorem transform (x : Word n) (s : ℂ) :
    (∑ y : Word n, (chi x y : ℂ) * s ^ wt y / 2 ^ n) =
      ((1 - s) / 2) ^ wt x * ((1 + 3 * s) / 2) ^ (n - wt x) := by
  let f (i : Fin n) (a : Fin 4) := (sign (x i) a : ℂ) * (if a ≠ 0 then s else 1) / 2
  calc
    _ = ∑ y : Word n, ∏ i, f i (y i) := by
      apply Finset.sum_congr rfl
      intro y _
      simp only [f, Finset.prod_div_distrib, Finset.prod_mul_distrib, ← Finset.prod_filter,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, chi, Complex.ofReal_prod, wt]
    _ = ∏ i, ∑ a, f i a := (Fintype.prod_sum f).symm
    _ = _ := by
      simp only [f, symbol_transform]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, counts]
      rfl

/-- The obstruction on an odd layer is the coefficient for `I - 2 U`. -/
def test (x : Word n) (t : ℂ) : ℂ :=
  atom (wt x) t - ∑ y : Word n, ((2 * chi x y / 2 ^ n : ℝ) : ℂ) * atom (wt y) t

private lemma test_sq (x : Word n) (s : ℂ) :
    s * test x (s ^ 2) = s * atom (wt x) (s ^ 2) -
      (((1 - s) / 2) ^ wt x * ((1 + 3 * s) / 2) ^ (n - wt x) -
      ((1 - -s) / 2) ^ wt x * ((1 + 3 * -s) / 2) ^ (n - wt x)) := by
  rw [test, mul_sub, Finset.mul_sum, ← transform x s, ← transform x (-s), ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  push_cast
  linear_combination (chi x y : ℂ) / 2 ^ n * atom_sq (wt y) s

theorem test_moment (x : Word n) (i j : ℕ) (hi : wt x = 2 * i + 1)
    (hj : n - wt x = 2 * j + 1) (s : ℂ) :
    s * test x (s ^ 2) = moment i j s := by
  have ha : atom (wt x) (s ^ 2) = (s ^ 2) ^ i := by
    rw [atom, if_pos (by omega), show wt x / 2 = i by omega]
  have hs : X s - 3 * s ^ 2 = 1 := by unfold X; ring
  have hb : X s - 3 * b s ^ 2 = ((1 + 3 * s) / 2) ^ 2 := by unfold X b; ring
  have hc : X s - 3 * c s ^ 2 = ((1 + 3 * -s) / 2) ^ 2 := by unfold X c; ring
  have hb' : c s - s = -((1 + 3 * s) / 2) := by unfold c; ring
  have hc' : s - b s = -((1 + 3 * -s) / 2) := by unfold b; ring
  have hc'' : c s = -((1 - -s) / 2) := by unfold c; ring
  rw [test_sq, ha, hj, hi, moment, hs, hb, hc, hb', hc', hc'', neg_sq, one_pow]
  unfold b
  simp only [← pow_mul]
  ring

end Copositive.Paper10.Residue
