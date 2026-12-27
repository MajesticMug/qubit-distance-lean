import Copositive.Paper10.Residue

/-!
# Conjugating an exponential weight by the quaternary transform

The two one-site coordinates of a product vector are the value at a nonzero
letter and the value at zero. Conjugating a diagonal multiplier by the
transform changes these two coordinates independently at every site.
-/

noncomputable section

namespace Copositive.Paper10.Multiplier

open Complex Residue

variable {n : ℕ}

def diagonal (c : ℝ) (f : Word n → ℝ) (x : Word n) : ℝ := c ^ wt x * f x

def ordinary (c : ℝ) (f : Word n → ℝ) : Word n → ℝ := U (diagonal c (U f))

def shadow (c : ℝ) (f : Word n → ℝ) : Word n → ℝ := -T (ordinary c f)

private theorem T_T (f : Word n → ℝ) : T (T f) = f := by
  funext x
  rw [T, T, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

private theorem U_neg (f : Word n → ℝ) : U (-f) = - U f := by
  funext x
  simp [U, Finset.sum_neg_distrib, neg_div]

theorem dual (hn : Even n) (f : Word n → ℝ) (ho : T f = -f)
    (hf : U f + J f = f) (c : ℝ) :
    U (ordinary c f) + J (shadow c f) = diagonal c f := by
  funext x
  have hp (g : Word n → ℝ) : T (-g) = -T g := by funext y; simp [T]
  have hx := congrFun hf x
  rw [Pi.add_apply, J_eq, hn.neg_one_pow, one_mul, ho, U_neg, hp, Pi.neg_apply] at hx
  rw [Pi.add_apply, J_eq, hn.neg_one_pow, one_mul, shadow, hp, T_T, U_neg, hp,
    Pi.neg_apply, ordinary, U_U, diagonal, T, diagonal]
  rw [diagonal, ← hx, T]
  ring

theorem residue_dual (m : ℕ) (E : ℂ → ℂ) (hE : Differentiable ℂ E)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (c : ℝ) :
    U (ordinary c (residueH m E r)) + J (shadow c (residueH m E r)) =
      diagonal c (residueH m E r) := by
  refine dual (Nat.even_iff.mpr (by omega)) _ ?_ (residueH_identity m E hE r hr hr1) c
  funext x
  rw [T, Pi.neg_apply]
  rcases Nat.even_or_odd (wt x) with he | ho
  · rw [residueH, residueLayer_even m E r he, mul_zero, neg_zero]
  · rw [ho.neg_one_pow, neg_one_mul]

def reflect (f : Word n → ℂ) (x : Word n) : ℂ :=
  ∑ y, (chi x y : ℂ) * f y / 2 ^ n

private lemma letter (x : Fin 4) (a b : ℂ) :
    (∑ y : Fin 4, (sign x y : ℂ) * (if y ≠ 0 then a else b) / 2) =
      if x ≠ 0 then (b - a) / 2 else (b + 3 * a) / 2 := by
  fin_cases x <;> simp +decide [Fin.sum_univ_four, sign] <;> ring

private lemma count_zero (x : Word n) :
    (Finset.univ.filter fun i => ¬x i ≠ 0).card = n - wt x := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => x i ≠ 0)
  rw [Finset.card_univ, Fintype.card_fin] at h
  unfold wt
  omega

private lemma tensor (x : Word n) (a b : ℂ) :
    (∏ i, if x i ≠ 0 then a else b) = a ^ wt x * b ^ (n - wt x) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, count_zero]
  rfl

theorem reflect_product (x : Word n) (a b : ℂ) :
    reflect (fun y => a ^ wt y * b ^ (n - wt y)) x =
      ((b - a) / 2) ^ wt x * ((b + 3 * a) / 2) ^ (n - wt x) := by
  let f (i : Fin n) (w : Fin 4) := (sign (x i) w : ℂ) * (if w ≠ 0 then a else b) / 2
  calc
    _ = ∑ y : Word n, ∏ i, f i (y i) := by
      apply Finset.sum_congr rfl
      intro y _
      simp only [f, Finset.prod_div_distrib, Finset.prod_mul_distrib, tensor,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, chi, Complex.ofReal_prod]
    _ = ∏ i, ∑ w, f i w := (Fintype.prod_sum f).symm
    _ = _ := by simp only [f, letter, tensor]

def conjugate (c : ℝ) (f : Word n → ℂ) : Word n → ℂ :=
  reflect (fun y => (c : ℂ) ^ wt y * reflect f y)

def occupied (s : ℂ) : ℂ := (1 - 1 / s) / 4

def vacant (s : ℂ) : ℂ := 3 * (1 - s) / 4

/-- After factoring out the original power of the square root. -/
def amplitude (c : ℝ) (n k : ℕ) (s : ℂ) : ℂ :=
  (1 + ((c : ℂ) - 1) * occupied s) ^ k * (1 + ((c : ℂ) - 1) * vacant s) ^ (n - k)

theorem conjugate_power (x : Word n) (c : ℝ) {s : ℂ} (hs : s ≠ 0) :
    conjugate c (fun y => s ^ wt y) x = s ^ wt x * amplitude c n (wt x) s := by
  have h (y : Word n) : (c : ℂ) ^ wt y * reflect (fun z => s ^ wt z) y =
      ((c : ℂ) * ((1 - s) / 2)) ^ wt y * ((1 + 3 * s) / 2) ^ (n - wt y) := by
    rw [reflect, transform, mul_pow, mul_assoc]
  rw [conjugate, funext h, reflect_product, amplitude, ← mul_assoc (s ^ wt x), ← mul_pow]
  have ha : ((1 + 3 * s) / 2 - c * ((1 - s) / 2)) / 2 =
      s * (1 + ((c : ℂ) - 1) * occupied s) := by
    unfold occupied
    field_simp
    ring
  have hb : ((1 + 3 * s) / 2 + 3 * c * ((1 - s) / 2)) / 2 =
      1 + ((c : ℂ) - 1) * vacant s := by unfold vacant; ring
  rw [ha, ← mul_assoc 3 (c : ℂ), hb]

def oddAmplitude (c : ℝ) (n k : ℕ) (s : ℂ) : ℂ :=
  (amplitude c n k s - (-1 : ℂ) ^ k * amplitude c n k (-s)) / 2

private lemma atom_power (k : ℕ) (s : ℂ) :
    2 * s * atom k (s ^ 2) = s ^ k - (-s) ^ k := by
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_pow, sub_self, atom, if_neg (by have := Nat.even_iff.mp he; omega), mul_zero]
  · rw [ho.neg_pow, atom, if_pos (Nat.odd_iff.mp ho), ← pow_mul]
    conv_rhs => rw [show k = 2 * (k / 2) + 1 by have := Nat.odd_iff.mp ho; omega, pow_succ]
    ring

private lemma reflect_difference (f g h : Word n → ℂ) (d : ℂ) (he : ∀ y, d * f y = g y - h y)
    (x : Word n) : d * reflect f x = reflect g x - reflect h x := by
  rw [reflect, reflect, reflect, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rw [← mul_div_assoc, mul_left_comm, he]
  ring

theorem conjugate_atom (x : Word n) (c : ℝ) {s : ℂ} (hs : s ≠ 0) :
    s * conjugate c (fun y => atom (wt y) (s ^ 2)) x =
      s ^ wt x * oddAmplitude c n (wt x) s := by
  have h : 2 * s * conjugate c (fun y => atom (wt y) (s ^ 2)) x =
      conjugate c (fun y => s ^ wt y) x - conjugate c (fun y => (-s) ^ wt y) x := by
    apply reflect_difference
    intro y
    rw [mul_left_comm, ← mul_sub]
    exact congrArg _ (reflect_difference _ _ _ _ (fun z => atom_power (wt z) s) y)
  rw [conjugate_power x c hs, conjugate_power x c (neg_ne_zero.mpr hs),
    show -s = -1 * s by ring, mul_pow, neg_one_mul] at h
  unfold oddAmplitude
  linear_combination h / 2

end Copositive.Paper10.Multiplier
