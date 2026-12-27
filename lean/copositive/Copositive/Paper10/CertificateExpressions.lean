import Copositive.Paper10.CertificateInverse

/-!
# Reading ranges and composing scalar enclosures

The center of a range is a proposed constant Fourier coefficient. The
residual is checked independently. Each scalar expression carries its
ordinary real interpretation and its certified computational model.
-/

namespace Copositive.Paper10.Fourier

open ComplexConjugate

namespace Model

def center (a : Model) : ℤ :=
  let u := (a.code + headroom * ones 301).toNat
  ((u / shift % radix : ℕ) : ℤ) - headroom

def deviation (a : Model) := mass 301 (a.code - shift * a.center)

def within (a : Model) (l : ℤ) (d : ℕ) (u : ℤ) (v : ℕ) : Bool :=
  let r := a.deviation + a.error
  a.ok && decide (a.center.natAbs ≤ limit ∧ a.deviation ≤ limit ∧
    0 < d ∧ 0 < v ∧ l * scale < (a.center - r) * d ∧ (a.center + r) * v < u * scale)

def cosine : Model :=
  let h : ℤ := scale / 2
  checked ((radix : ℤ) ^ 149 * h + (radix : ℤ) ^ 151 * h) 0 true

variable {a : Model} {z : ℂ} {x : ℝ}

theorem cosine_covers (hz : ‖z‖ = 1) : cosine.Covers z (z.re : ℂ) := by
  apply Covers.of_expansion
  intro _
  let h : ℤ := scale / 2
  obtain ⟨r, hr, he⟩ := (Expansion.mono z h 149).add (Expansion.mono z h 151)
  refine ⟨_, _, he, (Nat.add_le_add_right hr _).trans_lt (by decide +kernel), ?_⟩
  have hh : (h : ℂ) * 2 = scale := by exact_mod_cast (show h * 2 = scale by decide +kernel)
  have hu : z * (conj z) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  have hc : z ^ 149 * h + z ^ 151 * h = phase z * (z.re : ℂ) := by
    unfold phase
    rw [← hh, ← mul_assoc, mul_assoc _ (2 : ℂ), ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.add_conj]
    calc
      _ = z ^ 149 * h * (z * conj z) + z ^ 151 * h := by rw [hu, mul_one]
      _ = _ := by ring
  rw [hc, sub_self, norm_zero, Nat.cast_zero]

theorem Covers.range {l u : ℤ} {d v : ℕ}
    (h : a.Covers z (x : ℂ)) (hz : ‖z‖ = 1) (hb : a.within l d u v = true) :
    (l : ℝ) / d < x ∧ x < (u : ℝ) / v := by
  simp only [within, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨ha, hc, hd, hd', hv, hl, hu⟩ := hb
  obtain ⟨hw, p, m, hp, hm, he⟩ := h ha
  have em := Expansion.mono z a.center 150
  rw [show (radix : ℤ) ^ 150 = (shift : ℤ) by rw [shift, Nat.cast_pow]] at em
  obtain ⟨n, hn, hsum⟩ := hp.add em.neg
  rw [← sub_eq_add_neg, ← sub_eq_add_neg] at hsum
  have hc' : n + a.deviation < radix := by
    exact (Nat.add_le_add (hn.trans (Nat.add_le_add (hm.trans hw) hc)) hd).trans_lt (by decide +kernel)
  have hr : ‖p - z ^ 150 * a.center‖ ≤ (a.deviation : ℝ) := hsum.norm_le_mass hz (by decide) hc'
  have hdev : |scale * x - a.center| ≤ ((a.deviation + a.error : ℕ) : ℝ) := by
    have he' := (norm_sub_le (p - z ^ 150 * a.center) (p - phase z * x)).trans (add_le_add hr he)
    rw [show p - z ^ 150 * a.center - (p - phase z * x) =
        z ^ 150 * ((scale * x - a.center : ℝ) : ℂ) by push_cast; unfold phase; ring,
      norm_mul, norm_pow, hz, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs] at he'
    rwa [Nat.cast_add]
  let r := ((a.deviation + a.error : ℕ) : ℝ)
  have hl' : (l : ℝ) * scale < (a.center - r) * (d : ℝ) := by unfold r; exact_mod_cast hl
  have hu' : ((a.center : ℝ) + r) * v < u * (scale : ℝ) := by unfold r; exact_mod_cast hu
  obtain ⟨h₁, h₂⟩ := abs_le.mp hdev
  have hs : 0 < (scale : ℝ) := by exact_mod_cast scale_pos
  have hd'' : 0 < (d : ℝ) := by exact_mod_cast hd'
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  rw [div_lt_iff₀ hd'', lt_div_iff₀ hv']
  constructor
  · apply lt_of_mul_lt_mul_right _ hs.le
    have heq : (a.center : ℝ) - r ≤ scale * x := by unfold r; linarith
    exact (hl'.trans_le (mul_le_mul_of_nonneg_right heq hd''.le)).trans_eq (by ring)
  · apply lt_of_mul_lt_mul_right _ hs.le
    have heq : scale * x ≤ (a.center : ℝ) + r := by unfold r; linarith
    exact lt_of_eq_of_lt (by ring) ((mul_le_mul_of_nonneg_right heq hv'.le).trans_lt hu')

end Model

noncomputable section

structure Expr where
  model : Model
  val : ℝ → ℝ
  covers : ∀ z : ℂ, ‖z‖ = 1 → model.Covers z (val z.re : ℂ)

namespace Expr

def number (n : ℤ) (d : ℕ) : Expr :=
  ⟨Model.constant n d, fun _ => n / (d : ℝ), fun _ hz => by
    push_cast
    exact Model.constant_covers hz _ _⟩

def cosine : Expr := ⟨Model.cosine, id, fun _ hz => Model.cosine_covers hz⟩

instance : Add Expr := ⟨fun a b =>
  ⟨a.model.add b.model, fun c => a.val c + b.val c, fun z hz => by
    rw [Complex.ofReal_add]
    exact (a.covers z hz).add (b.covers z hz)⟩⟩
instance : Sub Expr := ⟨fun a b =>
  ⟨a.model.sub b.model, fun c => a.val c - b.val c, fun z hz => by
    rw [Complex.ofReal_sub]
    exact (a.covers z hz).sub (b.covers z hz)⟩⟩
instance : Neg Expr := ⟨fun a =>
  ⟨a.model.neg, fun c => -a.val c, fun z hz => by
    rw [Complex.ofReal_neg]
    exact (a.covers z hz).neg⟩⟩
instance : Mul Expr := ⟨fun a b =>
  ⟨a.model.mul b.model, fun c => a.val c * b.val c, fun z hz => by
    rw [Complex.ofReal_mul]
    exact (a.covers z hz).mul (b.covers z hz) hz⟩⟩
instance : Div Expr := ⟨fun a b =>
  ⟨a.model.div b.model, fun c => a.val c / b.val c, fun z hz => by
    rw [Complex.ofReal_div]
    exact (a.covers z hz).div (b.covers z hz) hz⟩⟩
instance (n : ℕ) : OfNat Expr n := ⟨number n 1⟩

variable (a b : Expr) (c : ℝ)

@[simp] theorem number_val (n : ℤ) (d : ℕ) : (number n d).val c = n / (d : ℝ) := rfl
@[simp] theorem numeral_val (n : ℕ) :
    (OfNat.ofNat n : Expr).val c = (n : ℝ) := by
  change ((↑n : ℤ) : ℝ) / (↑(1 : ℕ) : ℝ) = _
  simp
@[simp] theorem zero_val : (0 : Expr).val c = 0 := by
  rw [numeral_val, Nat.cast_zero]
@[simp] theorem one_val : (1 : Expr).val c = 1 := by
  rw [numeral_val, Nat.cast_one]
@[simp] theorem two_val : (2 : Expr).val c = 2 := by
  rw [numeral_val]; rfl
@[simp] theorem three_val : (3 : Expr).val c = 3 := by
  rw [numeral_val]; rfl
@[simp] theorem nine_val : (9 : Expr).val c = 9 := by
  rw [numeral_val]; rfl
@[simp] theorem cosine_val : cosine.val c = c := rfl
@[simp] theorem add_val : (a + b).val c = a.val c + b.val c := rfl
@[simp] theorem sub_val : (a - b).val c = a.val c - b.val c := rfl
@[simp] theorem neg_val : (-a).val c = -a.val c := rfl
@[simp] theorem mul_val : (a * b).val c = a.val c * b.val c := rfl
@[simp] theorem div_val : (a / b).val c = a.val c / b.val c := rfl

theorem range {z : ℂ} {l u : ℤ} {d v : ℕ} (hz : ‖z‖ = 1)
    (h : a.model.within l d u v = true) :
    (l : ℝ) / d < a.val z.re ∧ a.val z.re < (u : ℝ) / v :=
  (a.covers z hz).range hz h

end Expr

end

end Copositive.Paper10.Fourier
