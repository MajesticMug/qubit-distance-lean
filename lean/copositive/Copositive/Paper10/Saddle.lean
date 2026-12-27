import Copositive.Paper10.SaddlePhase

/-!
# A uniform saddle integral

After rescaling by `√m`, subtract the Gaussian for the **current** parameter
before applying dominated convergence. The parameter runs through the top
filter, so the conclusion includes arbitrary changes of index with length.
-/

noncomputable section

namespace Copositive.Paper10.SaddleFamily
open Filter Topology Real Set MeasureTheory

variable {ι : Type*} {a : ι → ℝ} {Z A : ι → ℝ → ℂ}

private theorem pow_difference {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (m : ℕ) :
    ‖z ^ m - w ^ m‖ ≤ m * ‖z - w‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hw' : ‖w ^ m‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hw
    rw [show z ^ (m + 1) - w ^ (m + 1) =
      (z ^ m - w ^ m) * z + w ^ m * (z - w) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hz).trans ih)
      (mul_le_of_le_one_left (norm_nonneg _) hw')

private theorem scale_sq {m : ℕ} (hm : 0 < m) (x : ℝ) :
    (m : ℝ) * (x / √m) ^ 2 = x ^ 2 := by
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

private theorem gaussian_power {m : ℕ} (hm : 0 < m) (b x : ℝ) :
    exp (-b * (x / √m) ^ 2) ^ m = exp (-b * x ^ 2) := by
  rw [← Real.exp_nat_mul, mul_left_comm, scale_sq hm]

private def scaled (Z A : ι → ℝ → ℂ) (m : ℕ) (i : ι) (x : ℝ) : ℂ :=
  (Ioc (-π) π).indicator (fun θ => Z i θ ^ m * A i θ) (x / √m)

private def gaussian (a : ι → ℝ) (A : ι → ℝ → ℂ) (i : ι) (x : ℝ) : ℂ :=
  (exp (-a i * x ^ 2) : ℂ) * A i 0

private theorem abs_le_pi {θ : ℝ} (hθ : θ ∈ Ioc (-π) π) : |θ| ≤ π :=
  abs_le.mpr ⟨hθ.1.le, hθ.2⟩

/-- Integrability of each term, including a common integrable bound for the difference. -/
private theorem envelope (h : SaddleFamily a Z A) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ m : ℕ, 0 < m → ∀ i,
      Integrable (scaled Z A m i) ∧ Integrable (gaussian a A i) ∧
      ∀ x, ‖scaled Z A m i x - gaussian a A i x‖ ≤ g x := by
  obtain ⟨c, hc, hZ⟩ := h.gaussian_bound
  obtain ⟨B, hB, hA⟩ := h.bounded
  let b := fun x : ℝ => exp (-c * x ^ 2) * B
  have hb : Integrable b := (integrable_exp_neg_mul_sq hc).mul_const B
  refine ⟨fun x => b x + b x, hb.add hb, ?_⟩
  intro m hm i
  have hs : ∀ x, ‖scaled Z A m i x‖ ≤ b x := by
    intro x
    unfold scaled b
    by_cases hθ : x / √m ∈ Ioc (-π) π
    · rw [indicator_of_mem hθ, norm_mul, norm_pow, ← gaussian_power hm]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((hZ i).2 _ (abs_le_pi hθ)) _)
        (hA i _ (abs_le_pi hθ)) (norm_nonneg _) (by positivity)
    · rw [indicator_of_notMem hθ, norm_zero]
      positivity
  have hg : ∀ x, ‖gaussian a A i x‖ ≤ b x := by
    intro x
    unfold gaussian b
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hA i _ (by simp [pi_pos.le]))
      (norm_nonneg _) (exp_pos _).le
    exact mul_le_mul_of_nonneg_right (neg_le_neg (hZ i).1) (sq_nonneg _)
  refine ⟨hb.mono' ?_ (ae_of_all _ hs), hb.mono' ?_ (ae_of_all _ hg),
    fun x => norm_sub_le_of_le (hs x) (hg x)⟩
  · have hmZ := h.measurable_phase i
    have hmA := h.measurable_amplitude i
    exact (((hmZ.pow_const m).mul hmA).indicator measurableSet_Ioc |>.comp
      (show Measurable (fun x : ℝ => x / √m) by fun_prop)).aestronglyMeasurable
  · unfold gaussian
    fun_prop

private theorem local_error (h : SaddleFamily a Z A) {B : ℝ}
    (hA : ∀ i θ, |θ| ≤ π → ‖A i θ‖ ≤ B)
    {m : ℕ} (hm : 0 < m) {x : ℝ} (hθ : x / √m ∈ Ioc (-π) π)
    {ε : ℝ} (hε : 0 < ε) (i : ι)
    (hp : ‖Z i (x / √m) - (exp (-a i * (x / √m) ^ 2) : ℂ)‖ ≤ ε * (x / √m) ^ 2)
    (ha : ‖A i (x / √m) - A i 0‖ ≤ ε) :
    ‖scaled Z A m i x - gaussian a A i x‖ ≤ ε * (x ^ 2 * B + 1) := by
  obtain ⟨c, hc, hZ⟩ := h.gaussian_bound
  let θ := x / √m
  let w : ℂ := exp (-a i * θ ^ 2)
  have hz : ‖Z i θ‖ ≤ 1 :=
    ((hZ i).2 _ (abs_le_pi hθ)).trans (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _)))
  have hw : ‖w‖ ≤ 1 := by
    unfold w
    rw [Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hc.le.trans (hZ i).1)) (sq_nonneg _)
  have hpow : ‖Z i θ ^ m - w ^ m‖ ≤ ε * x ^ 2 := by
    refine (pow_difference hz hw m).trans ?_
    refine (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)).trans ?_
    rw [mul_left_comm, scale_sq hm]
  have hw' : ‖w ^ m‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hw
  have hid : (exp (-a i * x ^ 2) : ℂ) = w ^ m := by
    rw [← gaussian_power hm, Complex.ofReal_pow]
  unfold scaled gaussian
  rw [indicator_of_mem hθ, hid]
  change ‖Z i θ ^ m * A i θ - w ^ m * A i 0‖ ≤ _
  rw [show Z i θ ^ m * A i θ - w ^ m * A i 0 =
    (Z i θ ^ m - w ^ m) * A i θ + w ^ m * (A i θ - A i 0) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc
    _ ≤ ε * x ^ 2 * B + 1 * ε := by
      exact add_le_add (mul_le_mul hpow (hA i _ (abs_le_pi hθ)) (norm_nonneg _) (by positivity))
        (mul_le_mul hw' ha (norm_nonneg _) one_pos.le)
    _ = ε * (x ^ 2 * B + 1) := by ring

private theorem pointwise (h : SaddleFamily a Z A) (x : ℝ) :
    Tendsto (fun p : ℕ × ι => scaled Z A p.1 p.2 x - gaussian a A p.2 x)
      (atTop ×ˢ ⊤) (𝓝 0) := by
  obtain ⟨B, hB, hA⟩ := h.bounded
  have hm : Tendsto (@Prod.fst ℕ ι) (atTop ×ˢ ⊤) atTop := tendsto_fst
  have hsmall : Tendsto (fun p : ℕ × ι => x / √p.1) (atTop ×ˢ ⊤) (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)).const_div_atTop x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 2 / (x ^ 2 * B + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hm.eventually (eventually_gt_atTop 0),
    hsmall.eventually (Ioc_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos),
    hsmall.eventually (h.gaussian_approx hδ), hsmall.eventually (h.at_zero δ hδ)]
    with p hp hθ hZ ha
  rw [dist_zero_right]
  refine (local_error h hA hp hθ hδ p.2 (hZ p.2) (ha p.2)).trans_lt ?_
  unfold δ
  rw [div_mul_cancel₀ _ (by positivity)]
  exact half_lt_self hε

private theorem integral_difference (h : SaddleFamily a Z A) :
    Tendsto (fun p : ℕ × ι => (∫ x : ℝ, scaled Z A p.1 p.2 x) - (∫ x : ℝ, gaussian a A p.2 x))
      (atTop ×ˢ ⊤) (𝓝 0) := by
  obtain ⟨g, hg, hdom⟩ := envelope h
  have hpos : ∀ᶠ p : ℕ × ι in atTop ×ˢ ⊤, 0 < p.1 :=
    tendsto_fst.eventually (eventually_gt_atTop 0)
  have hdiff := tendsto_integral_filter_of_dominated_convergence
    (F := fun p : ℕ × ι => fun x => scaled Z A p.1 p.2 x - gaussian a A p.2 x)
    (f := fun _ => 0) g
    (hpos.mono fun p hp => ((hdom p.1 hp p.2).1.sub (hdom p.1 hp p.2).2.1).aestronglyMeasurable)
    (hpos.mono fun p hp => ae_of_all _ (hdom p.1 hp p.2).2.2) hg (ae_of_all _ (pointwise h))
  rw [integral_zero] at hdiff
  apply hdiff.congr'
  filter_upwards [hpos] with p hp
  exact integral_sub (hdom p.1 hp p.2).1 (hdom p.1 hp p.2).2.1

/-- Uniform in *all* parameters, including a moving saddle and any fixed finite set of shifts. -/
theorem uniform (h : SaddleFamily a Z A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ i,
      ‖(√m : ℂ) * (∫ θ in -π..π, Z i θ ^ m * A i θ) - (√(π / a i) : ℂ) * A i 0‖ < ε := by
  obtain ⟨_, hm, _, hi, hp⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp (integral_difference h) ε hε)
  filter_upwards [hm] with m hmi i
  have he := hp hmi (eventually_top.mp hi i)
  change dist ((∫ x : ℝ, scaled Z A m i x) - (∫ x : ℝ, gaussian a A i x)) 0 < ε at he
  unfold scaled gaussian at he
  rw [dist_zero_right, Measure.integral_comp_div, abs_of_nonneg (Real.sqrt_nonneg _),
    Complex.real_smul, integral_indicator measurableSet_Ioc, integral_mul_const,
    integral_complex_ofReal, integral_gaussian] at he
  rwa [intervalIntegral.integral_of_le (by linarith [pi_pos])]

/-- Real-part normalization for the coefficient formula. With `a = ν/2`, the prefactor is
`√(2πmν)/(2π)`, combining the inverse saddle scale with Cauchy's angular factor. -/
theorem uniform_normalized_re (h : SaddleFamily a Z A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ i,
      |√(a i / π) * √m * (∫ θ in -π..π, Z i θ ^ m * A i θ).re - (A i 0).re| < ε := by
  obtain ⟨l, u, hl, ha⟩ := h.curvature
  let B := √(u / π) + 1
  have hB : 0 < B := by unfold B; positivity
  filter_upwards [h.uniform (div_pos hε hB)] with m hm i
  have ha' : 0 < a i := hl.trans_le (ha i).1
  have hscale : √(a i / π) ≤ B :=
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (ha i).2 pi_pos.le)).trans (by unfold B; linarith)
  have hcancel : √(a i / π) * √(π / a i) = 1 := by
    rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ pi_pos.ne', div_self ha'.ne',
      Real.sqrt_one]
  have hreal := (Complex.abs_re_le_norm _).trans_lt (hm i)
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hreal
  let I := ∫ θ in -π..π, Z i θ ^ m * A i θ
  have heq : √(a i / π) * √m * I.re - (A i 0).re =
      √(a i / π) * (√m * I.re - √(π / a i) * (A i 0).re) := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hcancel, one_mul]
  change |√(a i / π) * √m * I.re - (A i 0).re| < ε
  rw [heq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_right hscale (abs_nonneg _)).trans_lt ((lt_div_iff₀' hB).mp hreal)

end Copositive.Paper10.SaddleFamily
