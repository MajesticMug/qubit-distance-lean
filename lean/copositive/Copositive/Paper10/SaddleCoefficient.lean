import Copositive.Paper10.SaddleTransfer
import Copositive.Paper10.ResidueSaddle

/-!
# The Laurent coefficient and its common positive scale

The coefficient at an odd shifted weight uses the saddle of the original
weight. Its dependence on the shift lies entirely in a bounded amplitude,
leaving a single normalization at each original weight.
-/

noncomputable section

namespace Copositive.Paper10.SaddleContour
open Filter Topology Real Set Residue

variable {ι : Type*} [TopologicalSpace ι] (C : SaddleContour ι)

/-- The continuous square root on the lifted contour. -/
def root (i : ι) (θ : ℝ) := Complex.exp (C.logLift i θ / 2)

theorem root_eq (i : ι) (θ : ℝ) :
    C.root i θ = (√(C.t i) : ℂ) * Complex.exp (C.step i θ / 2) := by
  rw [root, logLift_eq, add_div, Complex.exp_add]
  congr 1
  rw [← Real.exp_log (Real.sqrt_pos_of_pos (C.pos i)), Real.log_sqrt (C.pos i).le,
    Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_ofNat]

@[simp] theorem root_zero (i : ι) : C.root i 0 = √(C.t i) := by simp [C.root_eq]

theorem root_sq (i : ι) (θ : ℝ) : C.root i θ ^ 2 = C.zeta i θ := by
  rw [root, ← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)]
  exact C.exp_logLift i θ

theorem root_ne (i : ι) (θ : ℝ) : C.root i θ ≠ 0 := Complex.exp_ne_zero _

theorem continuous_root : Continuous (fun p : ι × ℝ => C.root p.1 p.2) := by
  simp_rw [C.root_eq]
  exact (Complex.continuous_ofReal.comp (C.ht.comp continuous_fst).sqrt).mul
    (Complex.continuous_exp.comp (C.continuous_step.div_const _))

/-- The generating function has the indicated logarithm on the path, real on the ray.
All radii are inside the unit disk and the radial arc closes up. -/
structure Generating (F : ι → ℂ → ℂ) (E : ι → ℂ → ℂ) : Prop where
  lt_one : ∀ i, C.t i < 1
  arc_lt_one : ∀ θ, C.b θ < 1
  closed : C.b π = C.b (-π)
  entire : ∀ i, Differentiable ℂ (E i)
  real_axis : ∀ i, ((F i (C.t i)).re : ℂ) = F i (C.t i)
  onContour : ∀ i θ, deformation (E i) (C.zeta i θ) = Complex.exp (F i (C.zeta i θ))

def rayFactor (F : ι → ℂ → ℂ) (i : ι) := exp (F i (C.t i)).re

def rayAmplitude (i : ι) := (1 + 3 * C.t i) ^ 2 / (1 - C.t i) ^ 2

def shiftedAmplitude (j : ℤ) (i : ι) (θ : ℝ) :=
  amplitude (C.zeta i θ) / C.rayAmplitude i * C.root i θ ^ j / Complex.exp (C.step i θ / 2)

/-- The factor outside the normalized integral, before the Gaussian normalization. -/
def prefactor (F : ι → ℂ → ℂ) (m k : ℕ) (i : ι) :=
  (C.rayFactor F i / C.t i) ^ m * √(C.t i) ^ k * C.rayAmplitude i / √(C.t i)

def scale (F : ι → ℂ → ℂ) (a : ι → ℝ) (m k : ℕ) (i : ι) :=
  C.prefactor F m k i / (2 * π * (√(a i / π) * √m))

variable {C} {F dF ddF E : ι → ℂ → ℂ} {a x : ι → ℝ}

theorem Generating.amplitude_pos (h : C.Generating F E) (i : ι) : 0 < C.rayAmplitude i := by
  have ht := C.pos i
  have hu := sub_pos.mpr (h.lt_one i)
  unfold rayAmplitude
  positivity

theorem Generating.scale_pos (h : C.Generating F E) (i : ι) (ha : 0 < a i) {m : ℕ}
    (hm : 0 < m) (k : ℕ) : 0 < C.scale F a m k i := by
  have ht := C.pos i
  have hA := h.amplitude_pos i
  unfold scale prefactor rayFactor
  positivity

theorem Generating.shiftedAmplitude_zero (h : C.Generating F E) (j : ℤ) (i : ι) :
    C.shiftedAmplitude j i 0 = ((√(C.t i) ^ j : ℝ) : ℂ) := by
  have hA : amplitude (C.t i) = C.rayAmplitude i := by
    simp [amplitude, rayAmplitude]
  simp [shiftedAmplitude, hA, div_self (Complex.ofReal_ne_zero.mpr (h.amplitude_pos i).ne')]

theorem Generating.continuous_amplitude (h : C.Generating F E) (j : ℤ) :
    Continuous (fun p : ι × ℝ => C.shiftedAmplitude j p.1 p.2) := by
  have hne : ∀ p : ι × ℝ, 1 - C.zeta p.1 p.2 ≠ 0 := by
    intro p he
    have hlt : C.radius p.1 p.2 < 1 :=
      max_lt (h.lt_one _) ((sub_le_self _ (le_max_right _ 0)).trans_lt (h.arc_lt_one _))
    rw [← C.norm_zeta, ← sub_eq_zero.mp he, norm_one] at hlt
    exact lt_irrefl _ hlt
  have hz := C.continuous_zeta
  have hA : Continuous (fun p : ι × ℝ => amplitude (C.zeta p.1 p.2)) :=
    ((continuous_const.add (continuous_const.mul hz)).pow 2).div
      ((continuous_const.sub hz).pow 2) (fun p => pow_ne_zero _ (hne p))
  have ha : Continuous (fun p : ι × ℝ => C.rayAmplitude p.1) :=
    ((continuous_const.add (continuous_const.mul (C.ht.comp continuous_fst))).pow 2).div
      ((continuous_const.sub (C.ht.comp continuous_fst)).pow 2)
      (fun p => pow_ne_zero _ (sub_pos.mpr (h.lt_one p.1)).ne')
  have hr := C.continuous_root.zpow₀ j (fun p => Or.inl (C.root_ne p.1 p.2))
  exact ((hA.div (Complex.continuous_ofReal.comp ha)
    (fun p => Complex.ofReal_ne_zero.mpr (h.amplitude_pos p.1).ne')).mul hr).div
      (Complex.continuous_exp.comp (C.continuous_step.div_const _)) (fun _ => Complex.exp_ne_zero _)

private theorem scale_phase (m k : ℕ) (z f b w : ℂ) (x : ℝ)
    (he : (6 * m : ℝ) * x = k) :
    (Complex.exp z / (b * Complex.exp w)) ^ m * Complex.exp (w / 2) ^ k =
      (Complex.exp f / b) ^ m * Complex.exp (z - f - ((1 - 3 * x : ℝ) : ℂ) * w) ^ m := by
  have he' : (6 * m : ℂ) * x = k := by exact_mod_cast he
  rw [mul_comm b, ← div_div, ← Complex.exp_sub, div_pow, div_pow,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  rw [← he']
  ring

theorem Generating.phase_factor (h : C.Generating F E) {m k : ℕ} (i : ι) (θ : ℝ)
    (he : (6 * m : ℝ) * x i = k) :
    (deformation (E i) (C.zeta i θ) / C.zeta i θ) ^ m * C.root i θ ^ k =
      (((C.rayFactor F i / C.t i) ^ m * √(C.t i) ^ k : ℝ) : ℂ) *
      Complex.exp (C.phase F x i (C.step i θ)) ^ m := by
  have hD : (C.rayFactor F i : ℂ) = Complex.exp (F i (C.t i)) := by
    rw [rayFactor, Complex.ofReal_exp, h.real_axis]
  rw [h.onContour, C.root_eq, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
    hD, Complex.ofReal_pow, mul_left_comm]
  unfold zeta phase point
  rw [scale_phase m k _ (F i (C.t i)) (C.t i) (C.step i θ) (x i) he]
  ring

theorem Generating.integrand (h : C.Generating F E) {m k : ℕ} {j : ℤ} (i : ι) (θ : ℝ)
    (he : (6 * m : ℝ) * x i = k) :
    (deformation (E i) (C.zeta i θ) / C.zeta i θ) ^ m *
        (amplitude (C.zeta i θ) * (C.root i θ ^ k * C.root i θ ^ j / C.root i θ) * C.jacobian i θ) =
      (C.prefactor F m k i : ℂ) * (Complex.exp (C.phase F x i (C.step i θ)) ^ m *
        (C.jacobian i θ * C.shiftedAmplitude j i θ)) := by
  have hA : (C.rayAmplitude i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.amplitude_pos i).ne'
  rw [prefactor, Complex.ofReal_div, Complex.ofReal_mul, shiftedAmplitude]
  have hp := h.phase_factor i θ he
  have hr := C.root_eq i θ
  let U := (((C.rayFactor F i / C.t i) ^ m * √(C.t i) ^ k : ℝ) : ℂ)
  let V := Complex.exp (C.phase F x i (C.step i θ)) ^ m
  calc
    _ = U * V * (amplitude (C.zeta i θ) * C.root i θ ^ j / C.root i θ * C.jacobian i θ) := by
      rw [show U * V = _ from hp.symm]
      ring
    _ = _ := by
      rw [hr]
      unfold U V
      field_simp

theorem Generating.odd_integral (h : C.Generating F E) {m k n : ℕ} {j : ℤ} (i : ι)
    (he : (6 * m : ℝ) * x i = k) (hj : (2 * n + 1 : ℤ) = k + j)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    residueLayer m (fun z => E i z ^ m) r (2 * n + 1) =
      C.prefactor F m k i * (∫ θ in -π..π, Complex.exp (C.phase F x i (C.step i θ)) ^ m *
        (C.jacobian i θ * C.shiftedAmplitude j i θ)).re / (2 * π) := by
  have hw := C.logPath i (h.lt_one i) (fun θ _ => h.arc_lt_one θ) h.closed
  rw [odd_contour m n (h.entire i) hr hr1 hw, ← Complex.re_ofReal_mul,
    ← intervalIntegral.integral_const_mul]
  congr 2
  apply intervalIntegral.integral_congr
  intro θ _
  have hz : Complex.exp (C.logLift i θ) = C.zeta i θ := C.exp_logLift i θ
  have hshift : C.zeta i θ ^ n = C.root i θ ^ k * C.root i θ ^ j / C.root i θ := by
    apply (eq_div_iff (C.root_ne i θ)).mpr
    rw [← C.root_sq i θ, ← pow_mul, ← pow_succ, ← zpow_natCast, ← zpow_natCast (C.root i θ) k]
    push_cast
    rw [hj, zpow_add₀ (C.root_ne i θ)]
  dsimp only
  rw [hz, hshift, ← mul_assoc (-Complex.I), neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  exact h.integrand i θ he

variable [CompactSpace ι]

/-- Uniform shifted asymptotics, including the zero even layer. The assumed relation
`6 m x = k` refers to the unshifted weight and is exact. -/
theorem LogSaddle.uniform_layer (hs : C.LogSaddle F dF ddF x a) (h : C.Generating F E)
    (j : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ i, ∀ k n : ℕ, (6 * m : ℝ) * x i = k → (n : ℤ) = k + j →
      ∀ r : ℝ, 0 < r → r < 1 →
      |residueLayer m (fun z => E i z ^ m) r n / C.scale F a m k i -
        (if Odd n then √(C.t i) ^ j else 0)| < ε := by
  filter_upwards [hs.uniform (h.continuous_amplitude j) hε] with m hm i k n he hj r hr hr1
  rcases Nat.even_or_odd n with hEven | hOdd
  · rw [residueLayer_even _ _ _ hEven, if_neg (Nat.not_odd_iff_even.mpr hEven)]
    simpa using hε
  · rw [if_pos hOdd]
    obtain ⟨q, rfl⟩ := hOdd
    have hshift : (2 * q + 1 : ℤ) = k + j := by exact_mod_cast hj
    rw [h.odd_integral i he hshift hr hr1, scale]
    have hp : C.prefactor F m k i ≠ 0 := by
      have ht := C.pos i
      have hA := h.amplitude_pos i
      unfold prefactor rayFactor
      positivity
    have hu := hm i
    rw [h.shiftedAmplitude_zero, Complex.ofReal_re] at hu
    rw [div_div_eq_mul_div, mul_div_right_comm, div_mul_eq_mul_div]
    convert! hu using 3
    field_simp

end Copositive.Paper10.SaddleContour
