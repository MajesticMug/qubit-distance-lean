import Copositive.Paper10.ContourMaximum
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The derivative on the positive ray

At each interior point use the vertical tangent in the square-root plane
and take the right derivative. Analyticity then gives the same quantitative
estimate at both endpoints, even though the available vertical neighborhood
can shrink to zero.
-/

noncomputable section

namespace Copositive.Paper10.Contour

open Complex Filter Topology Set
open scoped ComplexConjugate

variable {q : ℝ → ℝ} {p : ℂ → ℂ} {s : ℂ}

theorem PolarBounds.exterior_of_lt (h : PolarBounds q) (hr : 0 ≤ s.re) (hi : 0 ≤ s.im)
    (hl : radius q (angleW s) ≤ ‖s‖) (hu : ‖s‖ < kappa) : s ∈ exterior q := by
  refine ⟨hr, hi, hl, ?_⟩
  by_contra! he
  have hτ := h.translated he.le
  rw [tau_involutive (tau_den_ne hr)] at hτ
  exact hu.not_ge hτ

theorem PolarBounds.exterior_of_le (h : PolarBounds q) (hc : Continuous q)
    (hr : 0 ≤ s.re) (hi : 0 ≤ s.im)
    (hl : radius q (angleW s) ≤ ‖s‖) (hu : ‖s‖ ≤ kappa) : s ∈ exterior q := by
  rcases hu.eq_or_lt with he | ht
  · let f := fun a : ℝ => (a : ℂ) * s
    have ht : Tendsto f (𝓝[<] 1) (𝓝 s) := by
      have hf : Continuous f := by unfold f; fun_prop
      simpa [f] using hf.continuousWithinAt (x := 1) (s := Iio 1) |>.tendsto
    apply (h.closed_exterior hc).mem_of_tendsto ht
    have hn : 22/100 < ‖s‖ := by linarith [kappa_bounds.1]
    filter_upwards [ht.norm.eventually (lt_mem_nhds hn),
      eventually_mem_nhdsWithin, (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
        (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))] with a ha hb hd
    apply h.exterior_of_lt
    · simpa [f] using mul_nonneg hd.le hr
    · simpa [f] using mul_nonneg hd.le hi
    · exact ((h.range _ (angleW_mem _)).2.trans ha).le
    · change a < 1 at hb
      unfold f
      rw [norm_mul, norm_real, Real.norm_of_nonneg hd.le, he]
      nlinarith [kappa_bounds.1]
  · exact h.exterior_of_lt hr hi hl ht

variable {a : ℝ}

private theorem vertical_exterior (h : PolarBounds q) (hc : Continuous q) (ha : a ∈ Ioo ell kappa) :
    ∀ᶠ y : ℝ in 𝓝[>] 0, (a : ℂ) + y * I ∈ exterior q := by
  have h₀ : 0 < a := by linarith [ha.1, ell_bounds.1]
  have hn : ‖(a : ℂ)‖ = a := by rw [norm_real, Real.norm_of_nonneg h₀.le]
  have hl : radius q (angleW a) < ‖(a : ℂ)‖ := by simpa [angleW, abs_of_pos h₀, h.at_zero] using ha.1
  have hu : ‖(a : ℂ)‖ < kappa := by rw [hn]; exact ha.2
  have hf : Tendsto (fun y : ℝ => (a : ℂ) + y * I) (𝓝[>] 0) (𝓝 a) := by
    have hg : Continuous (fun y : ℝ => (a : ℂ) + y * I) := by fun_prop
    simpa using hg.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have hz : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr h₀.ne'
  have hl' := ((h.radius_cont hc hz).tendsto.comp hf).eventually_lt hf.norm hl
  filter_upwards [hl', hf.norm.eventually (gt_mem_nhds hu), eventually_mem_nhdsWithin]
    with y hy hy' hy₀
  exact h.exterior_of_lt (by simpa using h₀.le) (by simpa using (show 0 < y from hy₀).le)
    hy.le hy'

private theorem radial_range (ha : a ∈ Icc ell kappa) : 0 < a ∧ a < 1 := by
  constructor
  · linarith [ha.1, ell_bounds.1]
  · linarith [ha.2, kappa_bounds.2]

private theorem radial_regular (ha : a ∈ Icc ell kappa) :
    (a : ℂ) ^ 2 ≠ 0 ∧ (a : ℂ) ^ 2 ≠ 1 := by
  obtain ⟨hl, hu⟩ := radial_range ha
  exact ⟨pow_ne_zero _ (ofReal_ne_zero.mpr hl.ne'), by exact_mod_cast (show a^2 ≠ 1 by nlinarith)⟩

private theorem vertical_deriv (f : ℂ → ℂ) (a : ℝ) (hf : DifferentiableAt ℂ f ((a : ℂ) ^ 2)) :
    HasDerivAt (fun y : ℝ => (f (((a : ℂ) + y * I) ^ 2)).im)
      (2 * a * (deriv f ((a : ℂ) ^ 2)).re) 0 := by
  let g := fun z : ℂ => ((a : ℂ) + z * I) ^ 2
  have hg : HasDerivAt g (2 * a * I) ((0 : ℝ) : ℂ) := by
    simpa [g] using! ((((hasDerivAt_id' (0 : ℂ)).mul_const I).const_add (a : ℂ)).pow 2)
  have hf' : HasDerivAt f (deriv f ((a : ℂ) ^ 2)) (g ((0 : ℝ) : ℂ)) := by
    simpa [g] using hf.hasDerivAt
  have hd := ((hf'.comp _ hg).const_mul (-I)).real_of_complex
  simpa [Function.comp_def, g, mul_re, mul_im, mul_comm, mul_left_comm, mul_assoc] using hd

private theorem interior_deriv (h : AngularBounds q p) (hc : Continuous q)
    (hd : Differentiable ℂ p) (hr : ∀ z, conj (p z) = p (conj z)) (ha : a ∈ Ioo ell kappa) :
    (deriv (corrected p) ((a : ℂ) ^ 2)).re ≤ 0 := by
  obtain ⟨h₀, h₁⟩ := radial_regular (Ioo_subset_Icc_self ha)
  have hpos := (radial_range (Ioo_subset_Icc_self ha)).1
  have hv := vertical_deriv _ a (corrected_differentiable hd h₀ h₁)
  apply nonpos_of_mul_nonpos_right _ (show 0 < 2 * a by positivity)
  apply le_of_tendsto hv.tendsto_slope_zero_right
  filter_upwards [vertical_exterior h.toPolarBounds hc ha, eventually_mem_nhdsWithin] with y hy hy'
  have hi := h.angular hc hd hr hy
  have hzero : (corrected p ((a : ℂ) ^ 2)).im = 0 := corrected_real hr (by simp [pow_two])
  simp only [zero_add, ofReal_zero, zero_mul, add_zero, hzero, sub_zero, smul_eq_mul]
  apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (show 0 < y from hy').le)
  rw [corrected_im]
  linarith

private theorem closed_deriv (h : AngularBounds q p) (hc : Continuous q)
    (hd : Differentiable ℂ p) (hr : ∀ z, conj (p z) = p (conj z)) (ha : a ∈ Icc ell kappa) :
    (deriv (corrected p) ((a : ℂ) ^ 2)).re ≤ 0 := by
  obtain ⟨h₀, h₁⟩ := radial_regular ha
  have han : AnalyticAt ℂ (corrected p) ((a : ℂ) ^ 2) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [eventually_ne_nhds h₀, eventually_ne_nhds h₁] with z hz hz'
    exact corrected_differentiable hd hz hz'
  have hf : ContinuousAt (fun b : ℝ => (deriv (corrected p) ((b : ℂ) ^ 2)).re) a :=
    continuous_re.continuousAt.comp (han.deriv.continuousAt.comp (f := fun b : ℝ => (b : ℂ) ^ 2)
      (show ContinuousAt (fun b : ℝ => (b : ℂ) ^ 2) a by fun_prop))
  have hne : ell ≠ kappa := by linarith [ell_bounds.2, kappa_bounds.1]
  have : NeBot (𝓝[Ioo ell kappa] a) := mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hne])
  apply le_of_tendsto (hf.continuousWithinAt (s := Ioo ell kappa)).tendsto
  filter_upwards [eventually_mem_nhdsWithin] with b hb
  exact interior_deriv h hc hd hr hb

/-- Real restriction of the saddle function. -/
def realX (p : ℂ → ℂ) (t : ℝ) : ℝ := (X p t).re

theorem AngularBounds.real_deriv (h : AngularBounds q p) (hc : Continuous q)
    (hd : Differentiable ℂ p) (hr : ∀ z, conj (p z) = p (conj z))
    {t : ℝ} (ht : t ∈ Icc (ell ^ 2) (kappa ^ 2)) :
    deriv (realX p) t ≤ -(margin / t ^ 2) ∧ deriv (realX p) t < 0 := by
  have ht₀ : 0 < t := by nlinarith [ht.1, ell_bounds.1]
  have ht₁ : t < 1 := by nlinarith [ht.2, kappa_bounds.1, kappa_bounds.2]
  have hz : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht₀.ne'
  have ho : (t : ℂ) ≠ 1 := by exact_mod_cast ht₁.ne
  have ha : Real.sqrt t ∈ Icc ell kappa := by
    have hsq := Real.sq_sqrt ht₀.le
    constructor <;> nlinarith [ht.1, ht.2, Real.sqrt_nonneg t, kappa_bounds.1]
  have hn := closed_deriv h hc hd hr ha
  rw [← ofReal_pow, Real.sq_sqrt ht₀.le] at hn
  have hX := (X_differentiable hd hz ho).hasDerivAt
  have hY := hX.sub ((hasDerivAt_inv hz).const_mul (margin : ℂ))
  rw [show deriv (corrected p) (t : ℂ) = _ from hY.deriv] at hn
  have he : deriv (realX p) t = (deriv (X p) (t : ℂ)).re := hX.real_of_complex.deriv
  rw [he]
  rw [← ofReal_pow, ← ofReal_inv] at hn
  simp only [sub_re, re_ofReal_mul, neg_re, ofReal_re] at hn
  have hm : 0 < margin / t ^ 2 := div_pos margin_pos (by positivity)
  rw [div_eq_mul_inv] at hm ⊢
  constructor <;> linarith

end Copositive.Paper10.Contour
