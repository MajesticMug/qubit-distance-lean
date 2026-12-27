import Copositive.Paper10.CertificatePacking
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Certified Laurent arithmetic on the unit circle

The model for x has error e when its integer polynomial differs from
scale × z^150 × x by at most e. Multiplication uses an untrusted rounded
middle block. Its entire residual (including both discarded tails) is
checked by the mass lemma. All error budgets are nonnegative integers.
-/

namespace Copositive.Paper10.Fourier

structure Model where
  code : ℤ
  error : ℕ
  ok : Bool
  deriving DecidableEq

namespace Model

def weight (a : Model) := mass 301 a.code

def checked (c : ℤ) (e : ℕ) (b : Bool) : Model :=
  ⟨c, e, b && decide (mass 301 c ≤ limit)⟩

def neg (a : Model) : Model := checked (-a.code) a.error a.ok
def add (a b : Model) : Model := checked (a.code + b.code) (a.error + b.error) (a.ok && b.ok)
def sub (a b : Model) := a.add b.neg

def crop (x : ℤ) : ℤ :=
  let u := (x + headroom * ones 601).toNat / shift
  let rounded := (u &&& (ones 301 * (2 * headroom - scale))) / scale
  (rounded : ℤ) - ((headroom * ones 301 / scale : ℕ) : ℤ)

/-- A small overestimate avoids a divisibility branch in every product. -/
def up (e d : ℕ) := e / d + 1

def loss (a b : Model) (c : ℤ) := mass 601 (a.code * b.code - shift * scale * c)

def mul (a b : Model) : Model :=
  let c := crop (a.code * b.code)
  let err := a.error * (b.weight + b.error) + a.weight * b.error + loss a b c
  checked c (up err scale) (a.ok && b.ok && decide (loss a b c ≤ limit ^ 2))

noncomputable section

def phase (z : ℂ) := z ^ 150 * (scale : ℂ)

/-- Failed computations cannot be used as enclosures. -/
def Covers (a : Model) (z x : ℂ) : Prop :=
  a.ok = true → a.weight ≤ limit ∧
    ∃ p m, Expansion z a.code p m ∧ m ≤ a.weight ∧ ‖p - phase z * x‖ ≤ a.error

variable {a b : Model} {z x y : ℂ}

theorem phase_norm (hz : ‖z‖ = 1) : ‖phase z‖ = (scale : ℝ) := by
  simp [phase, hz]

theorem scaled_bound {p x : ℂ} {m e : ℕ} (hp : ‖p‖ ≤ m) (h : ‖p - x‖ ≤ e) :
    ‖x‖ ≤ ((m + e : ℕ) : ℝ) := by
  rw [Nat.cast_add]
  calc
    ‖x‖ = ‖p + (x - p)‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hp (by rwa [norm_sub_rev]))

theorem Covers.norm (h : a.Covers z x) (hz : ‖z‖ = 1) (ha : a.ok = true) :
    (scale : ℝ) * ‖x‖ ≤ ((a.weight + a.error : ℕ) : ℝ) := by
  obtain ⟨-, p, m, hp, hm, he⟩ := h ha
  rw [← phase_norm hz, ← norm_mul]
  exact scaled_bound ((hp.norm_le hz).trans (by exact_mod_cast hm)) he

theorem Covers.of_expansion {c : ℤ} {b : Bool} {e : ℕ}
    (h : b = true → ∃ p m, Expansion z c p m ∧ m + limit < radix ∧ ‖p - phase z * x‖ ≤ e) :
    (checked c e b).Covers z x := by
  intro hc
  simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨p, m, hp, hm, he⟩ := h hc.1
  obtain ⟨q, n, hn, hq⟩ := mass_sound z (n := 301) (by decide) (by
    exact hc.2.trans_lt (by decide +kernel))
  rw [hp.unique hq (by omega)] at he
  exact ⟨hc.2, q, n, hq, hn, he⟩

theorem Covers.neg (h : a.Covers z x) : a.neg.Covers z (-x) := by
  apply Covers.of_expansion
  intro ha
  obtain ⟨h₁, p, m, hp, hm, he⟩ := h ha
  refine ⟨_, _, hp.neg, ?_, ?_⟩
  · exact (Nat.add_le_add_right (hm.trans h₁) limit).trans_lt (by decide +kernel)
  · simpa [sub_eq_add_neg, add_comm] using (norm_neg (p - phase z * x)).trans_le he

theorem Covers.add (h : a.Covers z x) (g : b.Covers z y) : (a.add b).Covers z (x+y) := by
  apply Covers.of_expansion
  intro hok
  obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp hok
  obtain ⟨h₁, p, m, hp, hm, he⟩ := h ha
  obtain ⟨h₂, q, n, hq, hn, hf⟩ := g hb
  obtain ⟨r, hr, hs⟩ := hp.add hq
  refine ⟨_, _, hs, ?_, ?_⟩
  · have cap : limit + limit + limit < radix := by decide +kernel
    omega
  · rw [show p + q - phase z * (x+y) = (p - phase z * x) + (q - phase z * y) by ring,
      Nat.cast_add]
    exact (norm_add_le _ _).trans (add_le_add he hf)

theorem Covers.sub (h : a.Covers z x) (g : b.Covers z y) : (a.sub b).Covers z (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem up_bound {d : ℕ} (hd : 0 < d) (e : ℕ) : e ≤ d * up e d := by
  unfold up
  exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _) |>.le.trans_eq (mul_comm _ _)

theorem Expansion.shiftScale {p : ℂ} {u : ℤ} {m : ℕ} (h : Expansion z u p m) :
    Expansion z (shift * scale * u) (phase z * p) (scale * m) := by
  have aux (k : ℕ) : Expansion z ((radix : ℤ) ^ k * (scale * u)) (z ^ k * (scale * p)) (scale * m) := by
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, one_mul, one_mul]
      simpa only [Int.cast_natCast, Int.natAbs_natCast] using h.smul scale
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      exact ih.offset
  unfold shift phase
  rw [Nat.cast_pow, mul_assoc, mul_assoc]
  exact aux 150

theorem Covers.mul (h : a.Covers z x) (g : b.Covers z y) (hz : ‖z‖ = 1) :
    (a.mul b).Covers z (x*y) := by
  let c := crop (a.code * b.code)
  intro hok
  change (a.ok && b.ok && decide (loss a b c ≤ limit ^ 2) && decide (mass 301 c ≤ limit)) = true at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨ha, hb⟩, hl⟩, hc⟩ := hok
  obtain ⟨h₁, p, m, hp, hm, he⟩ := h ha
  obtain ⟨h₂, q, n, hq, hn, hf⟩ := g hb
  obtain ⟨t, r, hr, ht⟩ := mass_sound z (n := 301) (by decide) (hc.trans_lt (by decide +kernel))
  refine ⟨hc, t, r, ht, hr, ?_⟩
  obtain ⟨j, hj, hprod⟩ := hp.mul hq
  obtain ⟨k, hk, hres⟩ := hprod.add (Expansion.shiftScale ht).neg
  rw [← sub_eq_add_neg, ← sub_eq_add_neg] at hres
  have hcap : k + loss a b c < radix := by
    have hmn := hj.trans (Nat.mul_le_mul (hm.trans h₁) (hn.trans h₂))
    have hsr := Nat.mul_le_mul_left scale (hr.trans hc)
    exact (Nat.add_le_add (hk.trans (Nat.add_le_add hmn hsr)) hl).trans_lt (by decide +kernel)
  have hres' : ‖p*q - phase z * t‖ ≤ loss a b c := hres.norm_le_mass hz (by decide) hcap
  have hq' : ‖phase z * y‖ ≤ ((b.weight + b.error : ℕ) : ℝ) :=
    scaled_bound ((hq.norm_le hz).trans (by exact_mod_cast hn)) hf
  have hp' : ‖p‖ ≤ (a.weight : ℝ) := (hp.norm_le hz).trans (by exact_mod_cast hm)
  let err := a.error * (b.weight + b.error) + a.weight * b.error + loss a b c
  change ‖t - phase z * (x*y)‖ ≤ (up err scale : ℝ)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < scale by exact_mod_cast scale_pos)
  refine le_trans ?_ (show (err : ℝ) ≤ scale * (up err scale : ℝ) by exact_mod_cast up_bound scale_pos err)
  rw [← phase_norm hz, ← norm_mul, show phase z * (t - phase z * (x*y)) =
      (p - phase z * x) * (phase z * y) + p * (q - phase z * y) - (p*q - phase z * t) by ring]
  simp only [err, Nat.cast_add, Nat.cast_mul] at hq' ⊢
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) hres')
  rw [norm_mul, norm_mul p]
  exact add_le_add (mul_le_mul he hq' (norm_nonneg _) (by positivity))
    (mul_le_mul hp' hf (norm_nonneg _) (by positivity))

end

end Model

end Copositive.Paper10.Fourier
