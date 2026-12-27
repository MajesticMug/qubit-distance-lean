import Copositive.Paper10.CertificateModel

/-!
# Reciprocal and scalar enclosures

The numerical Newton iteration supplies only a candidate. Its multiplication
defect certifies both nonvanishing and the final reciprocal error.
-/

namespace Copositive.Paper10.Fourier.Model

def constant (n : ℤ) (d : ℕ) : Model :=
  let a : ℤ := n * scale / d
  checked (shift * a) 1 (decide (a.natAbs ≤ limit ∧ 0 < d))

def unit : Model := checked (shift * scale) 0 true

def candidate (a : Model) : Model :=
  let start := ((shift * (scale ^ 2 / a.weight) : ℕ) : ℤ)
  let step := fun r : ℤ => crop (r * (2 * shift * scale - crop (a.code * r)))
  checked ((step^[10]) start) 0 true

def defect (a t : Model) := unit.sub (a.mul t)

def inverse (a : Model) : Model :=
  let t := a.candidate
  let r := a.defect t
  let e := r.weight + r.error
  ⟨t.code, up (t.weight * e) (scale - e), a.ok && t.ok && r.ok && decide (e < scale)⟩

def div (a b : Model) := a.mul b.inverse

noncomputable section

variable {a b : Model} {x y z : ℂ}

theorem phase_ne (hz : ‖z‖ = 1) : phase z ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [phase_norm hz]; exact_mod_cast scale_pos.ne')

theorem unit_covers (z : ℂ) : unit.Covers z 1 := by
  apply Covers.of_expansion
  intro _
  have h := Expansion.mono z (scale : ℤ) 150
  rw [show (radix : ℤ) ^ 150 = (shift : ℤ) by rw [shift, Nat.cast_pow],
    Int.cast_natCast, Int.natAbs_natCast] at h
  refine ⟨_, _, h, by decide +kernel, ?_⟩
  rw [mul_one, show phase z = z ^ 150 * scale from rfl, sub_self, norm_zero, Nat.cast_zero]

theorem constant_covers (hz : ‖z‖ = 1) (n : ℤ) (d : ℕ) :
    (constant n d).Covers z ((n : ℂ) / d) := by
  apply Covers.of_expansion
  intro hok
  obtain ⟨hm, hd⟩ := of_decide_eq_true hok
  let k : ℤ := n * scale / d
  have hk := Expansion.mono z k 150
  rw [show (radix : ℤ) ^ 150 = (shift : ℤ) by rw [shift, Nat.cast_pow]] at hk
  refine ⟨_, _, hk, (Nat.add_le_add_right hm limit).trans_lt (by decide +kernel), ?_⟩
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hd'' : (0 : ℝ) < d := by exact_mod_cast hd
  have he : (k : ℂ) - scale * ((n : ℂ) / d) = -(↑(n * (scale : ℤ) % d) : ℂ) / d := by
    have hq : (↑(n * (scale : ℤ) % d) : ℂ) + d * (k : ℂ) = n * (scale : ℂ) := by
      exact_mod_cast Int.emod_add_mul_ediv (n * scale) d
    have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
    linear_combination hq
  rw [phase, mul_assoc, ← mul_sub, he, norm_mul, norm_pow, hz, one_pow, one_mul, norm_div,
    norm_neg, Complex.norm_intCast, Complex.norm_natCast, Nat.cast_one]
  apply (div_le_iff₀ hd'').mpr
  rw [one_mul]
  have hm : |n * (scale : ℤ) % d| ≤ d := by
    rw [abs_of_nonneg (Int.emod_nonneg _ hd'.ne')]
    exact (Int.emod_lt_of_pos _ hd').le
  exact_mod_cast hm

private theorem candidate_covers (a : Model) (hz : ‖z‖ = 1) (ht : a.candidate.ok = true) :
    ∃ r, a.candidate.Covers z r ∧ (scale : ℝ) * ‖r‖ ≤ a.candidate.weight := by
  have hc : a.candidate.weight ≤ limit := by
    simp only [candidate, checked, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ht.2
  obtain ⟨p, m, hm, hp⟩ := mass_sound z (n := 301) (by decide) (show a.candidate.weight < radix from
    hc.trans_lt (by decide +kernel))
  let r := p / phase z
  have he : phase z * r = p := mul_div_cancel₀ _ (phase_ne hz)
  refine ⟨r, fun _ => ⟨hc, p, m, hp, hm, ?_⟩, ?_⟩
  · rw [he, sub_self, norm_zero]
    positivity
  · rw [← phase_norm hz, ← norm_mul, he]
    exact (hp.norm_le hz).trans (by exact_mod_cast hm)

private theorem inverse_error {S e w : ℝ} {x t : ℂ} (hs : 0 < S) (he : e < S)
    (ht : S * ‖t‖ ≤ w) (hd : S * ‖1 - x*t‖ ≤ e) :
    x ≠ 0 ∧ (S-e) * (S * ‖t-x⁻¹‖) ≤ w * e := by
  have hx : x ≠ 0 := by
    intro h
    rw [h, zero_mul, sub_zero, norm_one, mul_one] at hd
    exact he.not_ge hd
  have hgap : S-e ≤ S * ‖x*t‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (x*t)
    rw [norm_one] at h
    nlinarith [mul_le_mul_of_nonneg_left h hs.le]
  refine ⟨hx, ?_⟩
  calc
    _ ≤ (S * ‖x*t‖) * (S * ‖t-x⁻¹‖) :=
      mul_le_mul_of_nonneg_right hgap (by positivity)
    _ = (S * ‖t‖) * (S * ‖1-x*t‖) := by
      rw [mul_mul_mul_comm, ← norm_mul, show x*t*(t-x⁻¹) = t * -(1-x*t) by field_simp; ring,
        norm_mul, norm_neg]
      ring
    _ ≤ w * e := mul_le_mul ht hd (by positivity) ((by positivity : 0 ≤ S * ‖t‖).trans ht)

theorem Covers.inverse (h : a.Covers z x) (hz : ‖z‖ = 1) :
    a.inverse.Covers z x⁻¹ ∧ (a.inverse.ok = true → x ≠ 0) := by
  suffices ∀ _ : a.inverse.ok = true, x ≠ 0 ∧ a.inverse.Covers z x⁻¹ from
    ⟨fun hok => (this hok).2 hok, fun hok => (this hok).1⟩
  intro hok
  let t := a.candidate
  let d := a.defect t
  let e := d.weight + d.error
  change (a.ok && t.ok && d.ok && decide (e < scale)) = true at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨_, ht⟩, hd⟩, he⟩ := hok
  obtain ⟨r, hr, hw⟩ := candidate_covers a hz ht
  have hd' : d.Covers z (1-x*r) := (unit_covers z).sub (h.mul hr hz)
  obtain ⟨hx, hb⟩ := inverse_error (show (0 : ℝ) < scale by exact_mod_cast scale_pos)
    (show (e : ℝ) < scale by exact_mod_cast he) hw (hd'.norm hz hd)
  obtain ⟨hc, p, m, hp, hm, hn⟩ := hr ht
  have hp' : p = phase z * r := sub_eq_zero.mp (norm_le_zero_iff.mp (by
    exact hn.trans_eq (show (t.error : ℝ) = 0 by change ((0 : ℕ) : ℝ) = 0; simp)))
  refine ⟨hx, fun _ => ⟨hc, p, m, hp, hm, ?_⟩⟩
  change ‖p - phase z * x⁻¹‖ ≤ (up (t.weight * e) (scale - e) : ℝ)
  rw [hp', ← mul_sub, norm_mul, phase_norm hz]
  apply le_of_mul_le_mul_left _ (show 0 < (scale : ℝ) - e by exact sub_pos.mpr (by exact_mod_cast he))
  refine hb.trans ?_
  rw [← Nat.cast_sub he.le]
  exact_mod_cast up_bound (Nat.sub_pos_of_lt he) (t.weight * e)

theorem Covers.div (h : a.Covers z x) (g : b.Covers z y) (hz : ‖z‖ = 1) :
    (a.div b).Covers z (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul (g.inverse hz).1 hz

end

end Copositive.Paper10.Fourier.Model
