import Copositive.Paper10.MultiplierIntegral
import Copositive.Paper10.MultiplierSaddle
import Copositive.Paper10.SaddleCoefficient

/-!
# The shifted exponential multiplier on a moving saddle contour

The exact angular integrand factors into the common stationary phase, the
amplitude of the ordinary shifted coefficient, and the multiplier evaluated
at the two opposite square roots. A single positive scale serves all shifts.
-/

noncomputable section

namespace Copositive.Paper10.SaddleContour

open Filter Topology Real Set Residue

variable {ι : Type*} [TopologicalSpace ι] {C : SaddleContour ι}
  {F dF ddF E : ι → ℂ → ℂ} {a x : ι → ℝ}

theorem Generating.multiplier_integral (h : C.Generating F E) {m k b : ℕ} (i : ι)
    (he : (6 * m : ℝ) * x i = k) (v : Word (6*m)) (hv : wt v = k+b)
    (c : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Multiplier.ordinary c (residueH m (fun z => E i z ^ m) r) v =
      C.prefactor F m k i * (∫ θ in -π..π, Complex.exp (C.phase F x i (C.step i θ)) ^ m *
        ((C.jacobian i θ * C.shiftedAmplitude b i θ) *
        Multiplier.oddAmplitude c (6*m) (k+b) (C.root i θ))).re / (2 * π) := by
  have hw := C.logPath i (h.lt_one i) (fun θ _ => h.arc_lt_one θ) h.closed
  rw [Multiplier.ordinary_integral m (E := fun z => E i z ^ m) ((h.entire i).pow m) hr hr1,
    integral_contour m (h.entire i) (Multiplier.conjugate_entire c v) hr hr1 hw,
    ← Complex.re_ofReal_mul, ← intervalIntegral.integral_const_mul]
  congr 2
  apply intervalIntegral.integral_congr
  intro θ _
  have hz : Complex.exp (C.logLift i θ) = C.zeta i θ := C.exp_logLift i θ
  dsimp only
  rw [Multiplier.conjugate_lifted, hz, hv, ← mul_assoc (-Complex.I), neg_mul, Complex.I_mul_I,
    neg_neg, one_mul, pow_add]
  change (deformation (E i) (C.zeta i θ) / C.zeta i θ) ^ m * (amplitude (C.zeta i θ) *
    (C.root i θ ^ k * C.root i θ ^ b / C.root i θ *
      Multiplier.oddAmplitude c (6*m) (k+b) (C.root i θ)) * C.jacobian i θ) = _
  have hi := h.integrand (j := b) i θ he
  rw [zpow_natCast] at hi
  linear_combination Multiplier.oddAmplitude c (6*m) (k+b) (C.root i θ) * hi

variable [CompactSpace ι]

theorem multiplier_roots (C : SaddleContour ι) : ∃ l u, Multiplier.Roots C.root l u := by
  let J := Icc (-π) π
  let f := fun p : ι × J => C.root p.1 p.2
  have hf : Continuous f := C.continuous_root.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))
  obtain ⟨l, u, hl, hb⟩ := SaddleFamily.positive_bounds hf.norm
    (fun p => norm_pos_iff.mpr (C.root_ne p.1 p.2))
  refine ⟨l, u, hl, fun i θ hθ => hb (i, ⟨θ, abs_le.mp hθ⟩), ?_, ?_⟩
  · intro i
    exact (C.continuous_root.comp (show Continuous (fun θ : ℝ => (i, θ)) by fun_prop)).measurable
  · intro ε hε
    exact SaddleFamily.uniform_close_at_axis (f := C.root)
      (fun i => C.continuous_root.continuousAt) hε

theorem LogSaddle.uniform_multiplier (hs : C.LogSaddle F dF ddF x a) (h : C.Generating F E)
    (j : ℝ) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ i, ∀ k : ℕ, (6 * m : ℝ) * x i = k →
      ∀ v : Word (6*m), wt v = k+b → ∀ r : ℝ, 0 < r → r < 1 →
      |Multiplier.ordinary (exp (j / ↑(6*m))) (residueH m (fun z => E i z ^ m) r) v /
        C.scale F a m k i - √(C.t i)^b *
        (Multiplier.limitAmplitude j (x i) (k+b) (√(C.t i))).re| < ε := by
  obtain ⟨l, u, hroot⟩ := C.multiplier_roots
  have hf := hs.family (h.continuous_amplitude b)
  filter_upwards [Multiplier.saddle_amplitude hf hroot j b hε, eventually_gt_atTop 0]
    with m hm hm0 i k he v hv r hr hr1
  have hk : k+b ≤ 6*m := by
    rw [← hv]
    simpa [wt] using Finset.card_filter_le Finset.univ (fun a => v a ≠ 0)
  have hx : (k : ℝ) / ↑(6*m) = x i := by
    symm
    apply (eq_div_iff (by positivity : ((6*m : ℕ) : ℝ) ≠ 0)).mpr
    push_cast
    exact (mul_comm _ _).trans he
  have hu := hm i k b hk le_rfl
  rw [hx, C.root_zero, h.shiftedAmplitude_zero, zpow_natCast, C.jacobian_zero,
    one_mul, Complex.re_ofReal_mul] at hu
  rw [h.multiplier_integral i he v hv _ hr hr1, scale]
  have hp : C.prefactor F m k i ≠ 0 := by
    have ht := C.pos i
    have hA := h.amplitude_pos i
    unfold prefactor rayFactor
    positivity
  rw [div_div_eq_mul_div, mul_div_right_comm, div_mul_eq_mul_div]
  convert! hu using 3
  field_simp

end Copositive.Paper10.SaddleContour
