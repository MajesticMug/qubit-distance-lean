import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A checked integer encoding of Fourier arithmetic

A polynomial has two simultaneous evaluations, one at the large integer radix
and one at a point of the unit circle. A small coefficient mass makes the
first evaluation injective. This lets us check a whole convolution with
one kernel integer multiplication.

A proposed absolute mass is accepted only via two unsigned expansions.
No correctness property of the algorithm proposing the digits is needed.
-/

set_option exponentiation.threshold 512

namespace Copositive.Paper10.Fourier

def radix : ℕ := 2 ^ 496
def headroom : ℕ := 2 ^ 470
def scale : ℕ := 2 ^ 180
def limit : ℕ := 2 ^ 220
def shift : ℕ := radix ^ 150

theorem radix_pos : 0 < radix := by decide +kernel
theorem scale_pos : 0 < scale := by decide +kernel

/-- The third index is the sum of the absolute values of the coefficients. -/
inductive Expansion (z : ℂ) : ℤ → ℂ → ℕ → Prop
  | nil : Expansion z 0 0 0
  | digit (a : ℤ) {u p m} : Expansion z u p m →
      Expansion z (a + radix * u) (a + z * p) (a.natAbs + m)

namespace Expansion

variable {z p q : ℂ} {u v : ℤ} {m n : ℕ}

theorem single (z : ℂ) (a : ℤ) : Expansion z a a a.natAbs := by
  simpa using digit a (.nil (z := z))

theorem offset (h : Expansion z u p m) : Expansion z (radix * u) (z * p) m := by
  simpa using digit 0 h

theorem mono (z : ℂ) (a : ℤ) (k : ℕ) :
    Expansion z ((radix : ℤ) ^ k * a) (z ^ k * a) a.natAbs := by
  induction k with
  | zero => simpa using single z a
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
    exact ih.offset

theorem neg (h : Expansion z u p m) : Expansion z (-u) (-p) m := by
  induction h with
  | nil => simpa using (Expansion.nil (z := z))
  | digit a _ ih => simpa [neg_add, add_comm] using digit (-a) ih

theorem add (h : Expansion z u p m) (g : Expansion z v q n) :
    ∃ r ≤ m + n, Expansion z (u + v) (p + q) r := by
  induction h generalizing v q n with
  | nil => exact ⟨n, by simp, by simpa using g⟩
  | @digit a u p m h ih =>
    cases g with
    | nil => exact ⟨a.natAbs + m, by simp, by simpa using digit a h⟩
    | @digit b v q n g =>
      obtain ⟨r, hr, h'⟩ := ih g
      refine ⟨(a + b).natAbs + r, ?_, ?_⟩
      · exact (Nat.add_le_add (Int.natAbs_add_le a b) hr).trans_eq (by omega)
      · simpa only [Int.cast_add, mul_add, add_assoc, add_comm, add_left_comm] using
          digit (a + b) h'

theorem smul (a : ℤ) (h : Expansion z u p m) :
    Expansion z (a * u) (a * p) (a.natAbs * m) := by
  induction h with
  | nil => simpa using (Expansion.nil (z := z))
  | digit b _ ih =>
    simpa only [Int.natAbs_mul, Int.cast_mul, mul_add, mul_assoc, mul_comm, mul_left_comm] using
      digit (a * b) ih

theorem mul (h : Expansion z u p m) (g : Expansion z v q n) :
    ∃ r ≤ m * n, Expansion z (u * v) (p * q) r := by
  induction h with
  | nil => exact ⟨0, by simp, by simpa using (Expansion.nil (z := z))⟩
  | @digit a u p m _ ih =>
    obtain ⟨r, hr, h'⟩ := ih
    obtain ⟨s, hs, h''⟩ := (g.smul a).add h'.offset
    refine ⟨s, ?_, ?_⟩
    · rw [add_mul]
      exact hs.trans (Nat.add_le_add_left hr _)
    · simpa only [add_mul, mul_assoc] using h''

theorem norm_le (hz : ‖z‖ = 1) (h : Expansion z u p m) : ‖p‖ ≤ m := by
  induction h with
  | nil => simp
  | digit a _ ih =>
    apply (norm_add_le _ _).trans
    rw [Complex.norm_mul, hz, one_mul, Nat.cast_add]
    exact add_le_add (by simp) ih

theorem zero_of_small (h : Expansion z u p m) (hu : u = 0) (hm : m < radix) : p = 0 := by
  induction h with
  | nil => rfl
  | @digit a u p m _ ih =>
    have hu' : u = 0 := by
      by_contra hn
      have hpos : 1 ≤ u.natAbs := by omega
      have he : a = -(radix * u) := eq_neg_of_add_eq_zero_left hu
      rw [he, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] at hm
      have := Nat.mul_le_mul_left radix hpos
      omega
    have ha : a = 0 := by simpa [hu'] using hu
    simp [ha, ih hu' (by omega)]

theorem unique (h : Expansion z u p m) (g : Expansion z u q n) (hm : m + n < radix) : p = q := by
  obtain ⟨r, hr, h'⟩ := h.add g.neg
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h'.zero_of_small (by simp) (hr.trans_lt hm))

end Expansion

/-- A mask with one low bit per coefficient. -/
def ones (n : ℕ) : ℕ := (radix ^ n - 1) / (radix - 1)

private theorem ones_spec (n : ℕ) : ones n * (radix - 1) + 1 = radix ^ n := by
  have hr := radix_pos
  have hr' : 0 < radix - 1 := by decide +kernel
  have he : ∃ k, radix ^ n = k * (radix - 1) + 1 := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k * radix + 1, ?_⟩
      rw [pow_succ, hk]
      generalize radix = b at *
      cases b with
      | zero => omega
      | succ b => simp; ring
  obtain ⟨k, hk⟩ := he
  simp [ones, hk, Nat.mul_div_cancel _ hr']

private theorem ones_succ (n : ℕ) : ones (n+1) = 1 + radix * ones n := by
  have hr := radix_pos
  have hr' : 0 < radix - 1 := by decide +kernel
  apply mul_right_cancel₀ hr'.ne'
  apply Nat.add_right_cancel (m := 1)
  rw [ones_spec, pow_succ', ← ones_spec n, add_mul, one_mul]
  rw [mul_assoc, mul_add, mul_one]
  omega

def mask (n : ℕ) := ones n * (2 * headroom - 1)

private theorem unsigned (z : ℂ) {n u : ℕ} (h : u &&& mask n = u) (hn : n ≤ 601) :
    ∃ p, Expansion z (u : ℤ) p (u % (radix - 1)) ∧ u % (radix - 1) ≤ n * (2 * headroom - 1) := by
    induction n generalizing u with
    | zero =>
      have : u = 0 := by simpa [mask, ones] using h.symm
      exact ⟨0, by simpa [this] using (Expansion.nil (z := z)), by simp [this]⟩
    | succ n ih =>
      have hr := radix_pos
      have hmax : 2 * headroom - 1 < radix := by decide +kernel
      have hm : mask (n+1) = (2 * headroom - 1) + radix * mask n := by
        simp [mask, ones_succ, add_mul, mul_assoc]
      rw [hm] at h
      have hq := congrArg (· / radix) h
      have hd := congrArg (· % radix) h
      rw [show ∀ a b, (a &&& b) / radix = a / radix &&& b / radix from
        fun _ _ => Nat.and_div_two_pow, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hmax, zero_add] at hq
      rw [show ∀ a b, (a &&& b) % radix = a % radix &&& b % radix from
        fun _ _ => Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmax] at hd
      have hsmall := Nat.and_le_right (n := u % radix) (m := 2 * headroom - 1)
      rw [hd] at hsmall
      obtain ⟨p, hp, hm'⟩ := ih hq (by omega)
      have hsum : u % radix + u / radix % (radix - 1) ≤ (n + 1) * (2 * headroom - 1) := by
        rw [Nat.succ_mul]
        omega
      have hcap : (n+1) * (2 * headroom - 1) < radix - 1 := by
        exact (Nat.mul_le_mul_right _ hn).trans_lt (by decide +kernel)
      have hmod : u % (radix-1) = u % radix + u / radix % (radix - 1) := by
        let a := u % radix
        let b := u / radix
        have he : u = a + b + (radix - 1) * b := by
          rw [add_assoc, show b + (radix - 1) * b = radix * b by
            rw [add_comm, ← Nat.succ_mul, show (radix - 1).succ = radix by omega]]
          exact (Nat.mod_add_div _ _).symm
        calc
          u % (radix-1) = (a + b + (radix - 1) * b) % (radix-1) := congrArg (fun c => c % (radix-1)) he
          _ = (a + b % (radix - 1)) % (radix-1) := by rw [Nat.add_mul_mod_self_left, Nat.add_mod_mod]
          _ = _ := Nat.mod_eq_of_lt (hsum.trans_lt hcap)
      refine ⟨(↑(u % radix) : ℂ) + z * p, ?_, by rw [hmod]; exact hsum⟩
      have h' := Expansion.digit ((u % radix : ℕ) : ℤ) hp
      rw [Int.natAbs_natCast, ← hmod, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div] at h'
      simpa only [Int.cast_natCast] using h'

/-- The signed digits are proposed by biasing each lane and reading its high bit.
The checker below is valid for any proposal that meets its three tests. -/
def splitDigits (n : ℕ) (x : ℤ) : ℕ × ℕ :=
  let bias := headroom * ones n
  let u := (x + bias).toNat
  let sign := u &&& bias
  let low := u - sign
  let negative := low &&& ((bias - sign) / headroom * (headroom - 1))
  (low - negative, bias - sign - negative)

/-- Return the radix as a failure sentinel. Every accepted mass is strictly smaller. -/
def mass (n : ℕ) (x : ℤ) : ℕ :=
  let (a, b) := splitDigits n x
  if (a &&& mask n) == a && (b &&& mask n) == b && (a : ℤ) - b == x then
    a % (radix - 1) + b % (radix - 1)
  else radix

theorem mass_sound (z : ℂ) {n : ℕ} (hn : n ≤ 601) {x : ℤ} (h : mass n x < radix) :
    ∃ p m, m ≤ mass n x ∧ Expansion z x p m := by
  unfold mass at h ⊢
  generalize hs : splitDigits n x = ab at h ⊢
  cases ab with
  | mk a b =>
    dsimp only at h ⊢
    split at h
    next hp =>
      rw [if_pos hp]
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨p, hp', -⟩ := unsigned z hp.1.1 hn
      obtain ⟨q, hq', -⟩ := unsigned z hp.1.2 hn
      obtain ⟨m, hm, he⟩ := hp'.add hq'.neg
      rw [← sub_eq_add_neg, hp.2] at he
      exact ⟨_, _, hm, he⟩
    next => omega

/-- A checked residual controls the actual analytic error by injectivity. -/
theorem Expansion.norm_le_mass {z p : ℂ} {x : ℤ} {r n : ℕ} (h : Expansion z x p r)
    (hz : ‖z‖ = 1) (hn : n ≤ 601) (hm : r + mass n x < radix) : ‖p‖ ≤ mass n x := by
  obtain ⟨q, s, hs, he⟩ := mass_sound z hn (show mass n x < radix by omega)
  rw [h.unique he (by omega)]
  exact (he.norm_le hz).trans (by exact_mod_cast hs)

end Copositive.Paper10.Fourier
