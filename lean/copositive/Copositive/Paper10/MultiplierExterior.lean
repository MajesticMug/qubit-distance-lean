import Copositive.Paper10.MultiplierMonomial
import Copositive.Paper10.MultiplierExteriorRate
import Copositive.Paper10.SelectionFamily

/-!
# Integrating the exterior estimate for every shifted multiplier

We keep the unshifted layer volume outside the integral. The remaining
factors are bounded on the critical contour even at the last layer.
-/

noncomputable section

namespace Copositive.Paper10.SaddleContour

open Filter Real Set Residue Local

variable {ι : Type*} [TopologicalSpace ι] {C : SaddleContour ι}
    {F E : ι → ℂ → ℂ} {r W u ρ σ : ℝ}

private theorem integral_bound {V M B : ℝ} (hV : 0 ≤ V) (hM : 0 < M) (g : ℝ → ℂ)
    (hb : ∀ θ ∈ Icc (-π) π, V * (‖g θ‖ / M) ≤ B) :
    V * |(∫ θ in -π..π, g θ).re / (2*π) / M| ≤ B := by
  have h : ‖∫ θ in -π..π, ((V / M : ℝ) : ℂ) * g θ‖ ≤ B * |π - (-π)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ hθ
    rw [uIoc_of_le (neg_le_self pi_pos.le)] at hθ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      mul_div_assoc]
    exact hb θ (Ioc_subset_Icc_self hθ)
  rw [intervalIntegral.integral_const_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)] at h
  rw [abs_div, abs_div, abs_of_pos hM, abs_of_pos (by positivity : 0 < 2 * π)]
  rw [div_right_comm, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  rw [← mul_div_assoc, ← div_mul_eq_mul_div]
  exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans h

private theorem root_norm (C : SaddleContour ι) (p : ι) (θ : ℝ) :
    ‖C.root p θ‖ = √(C.radius p θ) := by
  rw [← C.norm_zeta, ← C.root_sq, norm_pow, sqrt_sq (norm_nonneg _)]

private theorem Generating.radius_bound (h : C.Generating F E) (p : ι) (θ : ℝ) :
    C.radius p θ < 1 :=
  max_lt (h.lt_one p) ((sub_le_self _ (le_max_right _ 0)).trans_lt (h.arc_lt_one θ))

private theorem Generating.shape_bound (h : C.Generating F E) (p : ι) :
    ∃ B : ℝ, 0 < B ∧ ∀ θ ∈ Icc (-π) π,
      ‖amplitude (C.zeta p θ)‖ * ‖C.jacobian p θ‖ / ‖C.root p θ‖ ≤ B := by
  have hz : Continuous (C.zeta p) := C.continuous_zeta.comp
    (show Continuous (fun θ : ℝ => (p, θ)) by fun_prop)
  have hne (θ : ℝ) : 1 - C.zeta p θ ≠ 0 := by
    intro he
    have hlt := h.radius_bound p θ
    rw [← C.norm_zeta, ← sub_eq_zero.mp he, norm_one] at hlt
    exact lt_irrefl _ hlt
  have hA : Continuous (fun θ => amplitude (C.zeta p θ)) :=
    ((continuous_const.add (continuous_const.mul hz)).pow 2).div
      ((continuous_const.sub hz).pow 2) (fun θ => pow_ne_zero _ (hne θ))
  have hr : Continuous (C.radius p) := C.continuous_radius.comp
    (show Continuous (fun θ : ℝ => (p, θ)) by fun_prop)
  have hj : Continuous (fun θ => 1 + |C.db θ| / C.radius p θ) :=
    continuous_const.add (C.hdb.abs.div hr (fun θ => (C.pos_radius p θ).ne'))
  have hc := (hA.norm.mul hj).div hr.sqrt
    (fun θ => (sqrt_pos.mpr (C.pos_radius p θ)).ne')
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 1, one_pos.trans_le (le_max_right _ _), ?_⟩
  intro θ hθ
  rw [root_norm]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (C.jacobian_bound p θ) (norm_nonneg _)) (sqrt_nonneg _)).trans ?_
  exact (le_abs_self _).trans ((hB θ hθ).trans (le_max_left _ _))

private theorem Generating.factor_norm (h : C.Generating F E) (p : ι)
    (m i b : ℕ) (W : ℝ) (θ : ℝ) (v : ℂ) :
    ‖(deformation (E p) (C.zeta p θ) / C.zeta p θ)^m *
      (amplitude (C.zeta p θ) * (C.root p θ ^ (i+b) / C.root p θ * v) * C.jacobian p θ)‖ / W^m =
    (‖amplitude (C.zeta p θ)‖ * ‖C.jacobian p θ‖ / ‖C.root p θ‖) *
      ‖v‖ * ‖C.root p θ‖^b * Rate.core m i (C.radius p θ) (exp (F p (C.zeta p θ)).re) W := by
  rw [h.onContour, pow_add]
  simp only [norm_div, norm_pow, norm_mul, Complex.norm_exp, C.norm_zeta, root_norm]
  simp only [Rate.core, div_eq_mul_inv]
  ring

/-- Every layer outside the saddle region has exponentially small mass, even after
conjugation and padding. The polynomial order for this part can be zero. -/
theorem Generating.exterior (h : C.Generating F E) (p : ι) (hr : 0 < r) (hr1 : r < 1)
    (hW : 0 < W) (htail : C.ExteriorRate F p u ρ σ W) (j : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∃ k : ℕ, ∀ᶠ m : ℕ in atTop,
      Selection.ExteriorBound (6*m) (Multiplier.normalized (6*m) m (E p) r W)
        u ρ σ (B * (↑(6*m) : ℝ)^k) j := by
  obtain ⟨B, hB, hshape⟩ := h.shape_bound p
  have hl := sqrt_pos.mpr (C.pos p)
  obtain ⟨D, hD, hodd⟩ := Multiplier.oddAmplitude_bound (u := 1) j hl
  have ht : Tendsto (fun m : ℕ => 6*m) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ 6*m by omega) tendsto_id
  refine ⟨B * D, mul_pos hB hD, 0, ?_⟩
  filter_upwards [ht.eventually hodd, eventually_gt_atTop 0] with m hm hm0
  intro i b hk _ hfar z hz
  have hlen : 0 < 6*m := by omega
  have hfrac := Multiplier.fraction_mem hlen (show i ≤ 6*m by omega)
  have he : (↑(6*m) : ℝ) * (i / ↑(6*m)) = i := mul_div_cancel₀ _ (by positivity)
  let c := exp ((j : ℝ) / ↑(6*m))
  have hw := C.logPath p (h.lt_one p) (fun θ _ => h.arc_lt_one θ) h.closed
  rw [Multiplier.normalized_term, Multiplier.ordinary_integral m
    (E := fun y => E p y ^ m) ((h.entire p).pow m) hr hr1,
    integral_contour m (h.entire p) (Multiplier.conjugate_entire c z) hr hr1 hw,
    pow_zero, mul_one]
  have hV : 0 ≤ volume (6*m) i := by unfold volume; positivity
  apply integral_bound hV (pow_pos hW _)
  intro θ hθ
  have hZ : Complex.exp (C.logLift p θ) = C.zeta p θ := C.exp_logLift p θ
  rw [Multiplier.conjugate_lifted, hZ, hz, ← mul_assoc (-Complex.I), neg_mul, Complex.I_mul_I,
    neg_neg, one_mul]
  let v := Multiplier.oddAmplitude c (6*m) (i+b) (C.root p θ)
  change volume (6*m) i * (‖(deformation (E p) (C.zeta p θ) / C.zeta p θ)^m *
    (amplitude (C.zeta p θ) * (C.root p θ ^ (i+b) / C.root p θ * v) *
      C.jacobian p θ)‖ / W^m) ≤ _
  have hlo : √(C.t p) ≤ ‖C.root p θ‖ := by
    rw [root_norm]
    exact sqrt_le_sqrt (le_max_left _ _)
  have hhi : ‖C.root p θ‖ ≤ 1 := by
    rw [root_norm, sqrt_le_one]
    exact (h.radius_bound p θ).le
  have hv : ‖v‖ ≤ D := hm _ hk _ hlo hhi
  have ht' := htail θ hθ (6*m) m i rfl (by omega) _ hfrac.1 hfrac.2 he hfar.le
  have hcore := Rate.core_pos m i (C.pos_radius p θ) (exp_pos (F p (C.zeta p θ)).re) hW
  rw [h.factor_norm p m i b W θ v, mul_left_comm (volume (6*m) i)]
  refine mul_le_mul ?_ ht' (mul_nonneg hV hcore.le) (mul_pos hB hD).le
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hhi)).trans ?_
  exact mul_le_mul (hshape θ hθ) hv (norm_nonneg _) hB.le

end Copositive.Paper10.SaddleContour
