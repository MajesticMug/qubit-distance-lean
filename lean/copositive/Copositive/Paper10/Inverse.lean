import Copositive.Paper10.InverseGeometry
import Copositive.Paper10.RateUniform
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A common interval for the inverse saddle

The bound `X' ≤ -c` gives an inverse Lipschitz constant of `1/c`.
A common radial margin at every critical point ensures that the covariance
bounds the positive-branch sample even past the critical fraction.
-/

noncomputable section

namespace Copositive.Paper10.Contour

open Real Set

/-- All bounds are for an actual solution `t` of the saddle equation at `x`. -/
structure InverseBounds (s lo hi K t x : ℝ) : Prop where
  root : √t ∈ Ioo (14/100 : ℝ) (62/100)
  top : t ≤ realTau s ^ 2
  transformed : realTau (√t) ^ 2 ∈ Icc lo hi
  positive : Selection.sample x (√t) ∈ Icc (-10 : ℝ) (3 * s / (1 + 3 * s))
  negative : Selection.sample x (-√t) ∈ Icc (1/2 : ℝ) 10
  density : |x - Rate.density t| ≤ K * |x - 3 * s / (1 + 3 * s)|

/-- The closed graph of the inverse is parameterized by pairs `(x,t)`. -/
structure InverseControl (p : ℂ → ℂ) (s lo hi ρ K : ℝ) : Prop where
  cap : 3 * s / (1 + 3 * s) + ρ < 32/100
  criticalMem : s ^ 2 ∈ Icc lo hi
  zeroMem : realTau s ^ 2 ∈ Icc lo hi
  zero : realX p (realTau s ^ 2) = 0
  anti : StrictAntiOn (realX p) (Icc lo hi)
  solve : ∀ x ∈ Icc 0 (3 * s / (1 + 3 * s) + ρ), ∃ t ∈ Icc lo hi, realX p t = x
  bounds : ∀ t ∈ Icc lo hi, ∀ x ∈ Icc 0 (3 * s / (1 + 3 * s) + ρ),
    realX p t = x → InverseBounds s lo hi K t x

variable {s lo hi c a t x : ℝ} {p : ℂ → ℂ}

private lemma derivative_comparison {f : ℝ → ℝ} (hc : 0 < c)
    (hd : ∀ u ∈ Icc lo hi, deriv f u ≤ -c) :
    ContinuousOn f (Icc lo hi) ∧ StrictAntiOn f (Icc lo hi) ∧
      ∀ u ∈ Icc lo hi, ∀ v ∈ Icc lo hi, u ≤ v → c * (v - u) ≤ f u - f v := by
  have hneg (u : ℝ) (hu : u ∈ Icc lo hi) : deriv f u < 0 :=
    (hd u hu).trans_lt (neg_neg_of_pos hc)
  have hf : DifferentiableOn ℝ f (Icc lo hi) := fun u hu =>
    (differentiableAt_of_deriv_ne_zero (hneg u hu).ne).differentiableWithinAt
  have ha := strictAntiOn_of_deriv_neg (convex_Icc lo hi) hf.continuousOn
    (fun u hu => hneg u (interior_subset hu))
  refine ⟨hf.continuousOn, ha, ?_⟩
  intro u hu v hv huv
  have h := (convex_Icc lo hi).image_sub_le_mul_sub_of_deriv_le hf.continuousOn
    (hf.mono interior_subset) (fun y hy => hd y (interior_subset hy)) u hu v hv huv
  linarith

theorem inverse_lipschitz {f : ℝ → ℝ} (hc : 0 < c) (hd : ∀ u ∈ Icc lo hi, deriv f u ≤ -c)
    {u v : ℝ} (hu : u ∈ Icc lo hi) (hv : v ∈ Icc lo hi) :
    |u - v| ≤ (1 / c) * |f u - f v| := by
  obtain ⟨_, ha, h⟩ := derivative_comparison hc hd
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc, mul_comm]
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm u, abs_of_nonneg (sub_nonneg.mpr huv),
      abs_of_nonneg (sub_nonneg.mpr (ha.antitoneOn hu hv huv))]
    exact h u hu v hv huv
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu), abs_sub_comm (f u),
      abs_of_nonneg (sub_nonneg.mpr (ha.antitoneOn hv hu hvu))]
    exact h v hv u hu hvu

private lemma inverse_bounds (hc : 0 < c) (hd : ∀ u ∈ Icc lo hi, deriv (realX p) u ≤ -c)
    (hs : s ∈ Icc ell saddleRoot) (hsm : s ^ 2 ∈ Icc lo hi)
    (hcrit : realX p (s ^ 2) = 3 * s / (1 + 3 * s))
    (ha : 14/100 < a) (hat : realTau a ^ 2 < hi)
    (ht : t ∈ Icc lo hi) (hta : a ^ 2 ≤ t) (hts : t ≤ realTau s ^ 2)
    (hx : x ∈ Ico (0 : ℝ) (32/100)) (he : realX p t = x) :
    InverseBounds s lo hi (1 + 3 * (1 / c) / ell) t x := by
  have hepos : 0 < ell := by linarith [ell_bounds.1]
  have hspos := hepos.trans_le hs.1
  have hs1 : s < 1 := by linarith [hs.2, saddleRoot_bounds.2]
  have hapos : 0 < a := by linarith
  have htpos := (sq_pos_of_pos hapos).trans_le hta
  have hlow := (Real.le_sqrt hapos.le htpos.le).mpr hta
  have hupp := Real.sqrt_le_iff.mpr ⟨(realTau_pos hspos hs1).le, hts⟩
  have hroot : √t ∈ Ioo (14/100 : ℝ) (62/100) := by
    refine ⟨ha.trans_le hlow, hupp.trans_lt ?_⟩
    have hu : realTau s ≤ kappa := realTau_anti hepos hs.1
    linarith [kappa_bounds.2]
  have h0 := hapos.trans_le hlow
  have h1 : √t < 1 := by linarith [hroot.2]
  have hright : s ^ 2 ≤ realTau (√t) ^ 2 := by
    have h := realTau_anti h0 hupp
    rw [realTau_twice hspos] at h
    exact pow_le_pow_left₀ hspos.le h 2
  have hmem : realTau (√t) ^ 2 ∈ Icc lo hi :=
    ⟨hsm.1.trans hright, (pow_le_pow_left₀ (realTau_pos h0 h1).le
      (realTau_anti hapos hlow) 2).trans hat.le⟩
  obtain ⟨hl, hr⟩ := sample_size hroot hx
  refine ⟨hroot, hts, hmem, ⟨hl, ?_⟩, hr, ?_⟩
  · have h := real_covariance p h0 h1
    rw [Real.sq_sqrt htpos.le, he] at h
    rw [h, ← hcrit]
    exact (derivative_comparison hc hd).2.1.antitoneOn hsm hmem hright
  · have h := inverse_lipschitz hc hd ht hsm
    have hr : Rate.density (s ^ 2) = 3 * s / (1 + 3 * s) := by
      rw [Rate.density, Real.sqrt_sq hspos.le]
    rw [he, hcrit, ← hr] at h
    rw [← hr]
    exact Rate.density_close hepos htpos (by rw [Real.sqrt_sq hspos.le]; exact hs.1) h

/-- A single choice of `ρ` and `K` covers all deformations with the common derivative bound. -/
theorem uniform_inverse (hlo : lo < ell ^ 2) (hhi : kappa ^ 2 < hi) (hc : 0 < c) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧ ∀ (p : ℂ → ℂ) (s : ℝ), s ∈ Icc ell saddleRoot →
      realX p (s ^ 2) = 3 * s / (1 + 3 * s) →
      (∀ t ∈ Icc lo hi, deriv (realX p) t ≤ -c) → InverseControl p s lo hi ρ K := by
  obtain ⟨a, ha, ha', hl, hu⟩ := inverse_collar hlo hhi
  have he : 0 < ell := by linarith [ell_bounds.1]
  have ha0 : 0 < a := by linarith
  have hsq : a ^ 2 < ell ^ 2 := (sq_lt_sq₀ ha0.le he.le).mpr ha'
  let ρ := min (1/1000 : ℝ) (c * (ell ^ 2 - a ^ 2))
  have hρ : 0 < ρ := lt_min (by norm_num) (mul_pos hc (sub_pos.mpr hsq))
  refine ⟨ρ, 1 + 3 * (1 / c) / ell, hρ, by positivity, ?_⟩
  intro p s hs hcrit hd
  have hspos := he.trans_le hs.1
  have hs1 : s < 1 := by linarith [hs.2, saddleRoot_bounds.2]
  have hcap : 3 * s / (1 + 3 * s) + ρ < 32/100 := by
    have h : 3 * s / (1 + 3 * s) < 319/1000 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [hs.2, saddleRoot_bounds.2]
    linarith [show ρ ≤ 1/1000 from min_le_left _ _]
  have hz := real_transformed_zero p hspos hs1 hcrit
  have hτ := realTau_saddle hs
  have hmin : ell ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ he.le hs.1 2
  have hmax : s ^ 2 ≤ realTau s ^ 2 := by
    have hs' : s < 155/1000 := hs.2.trans_lt saddleRoot_bounds.2
    nlinarith [hτ.1]
  have hsm : s ^ 2 ∈ Icc lo hi := ⟨hlo.le.trans hmin, hmax.trans (hτ.2.trans hhi.le)⟩
  have hzm : realTau s ^ 2 ∈ Icc lo hi := ⟨hsm.1.trans hmax, hτ.2.trans hhi.le⟩
  have ham : a ^ 2 ∈ Icc lo hi := ⟨hl.le, hsq.le.trans (hmin.trans hsm.2)⟩
  obtain ⟨hcont, hanti, hdiff⟩ := derivative_comparison hc hd
  have hab : 3 * s / (1 + 3 * s) + ρ ≤ realX p (a ^ 2) := by
    have h := hdiff _ ham _ hsm (hsq.le.trans hmin)
    have hρ' : ρ ≤ c * (ell ^ 2 - a ^ 2) := min_le_right _ _
    linarith [mul_le_mul_of_nonneg_left hmin hc.le]
  refine ⟨hcap, hsm, hzm, hz, hanti, ?_, ?_⟩
  · intro x hx
    have hsub : Icc (a ^ 2) (realTau s ^ 2) ⊆ Icc lo hi := Icc_subset_Icc ham.1 hzm.2
    obtain ⟨t, ht, heq⟩ := intermediate_value_Icc' (hsq.le.trans (hmin.trans hmax))
      (hcont.mono hsub) (show x ∈ Icc _ _ from ⟨hz.le.trans hx.1, hx.2.trans hab⟩)
    exact ⟨t, hsub ht, heq⟩
  · intro t ht x hx heq
    have hta := (hanti.le_iff_ge ht ham).mp (heq.le.trans (hx.2.trans hab))
    have hts := (hanti.le_iff_ge hzm ht).mp (hz.le.trans (hx.1.trans heq.ge))
    exact inverse_bounds hc hd hs hsm hcrit ha hu ht hta hts ⟨hx.1, hx.2.trans_lt hcap⟩ heq

variable {ρ K : ℝ}

theorem InverseControl.solve_unique (h : InverseControl p s lo hi ρ K)
    (hx : x ∈ Icc 0 (3 * s / (1 + 3 * s) + ρ)) :
    ∃! t, t ∈ Icc lo hi ∧ realX p t = x := by
  obtain ⟨t, ht, he⟩ := h.solve x hx
  exact ⟨t, ⟨ht, he⟩, fun _ hv => h.anti.injOn hv.1 ht (hv.2.trans he.symm)⟩

theorem InverseControl.sample_zero (h : InverseControl p s lo hi ρ K)
    (hs : s ∈ Icc ell saddleRoot) (ht : t ∈ Icc lo hi) (hx : realX p t = 0) :
    Selection.sample 0 (√t) = 3 * s / (1 + 3 * s) := by
  have hs0 : 0 < s := by linarith [hs.1, ell_bounds.1]
  have hs1 : s < 1 := by linarith [hs.2, saddleRoot_bounds.2]
  have hz := realTau_pos hs0 hs1
  rw [h.anti.injOn ht h.zeroMem (hx.trans h.zero.symm), Real.sqrt_sq hz.le, Selection.sample]
  simp only [mul_zero, sub_zero, zero_div, add_zero]
  unfold realTau
  field_simp
  ring

theorem InverseControl.shrink (h : InverseControl p s lo hi ρ K) {η : ℝ} (hη : η ≤ ρ) :
    InverseControl p s lo hi η K := by
  have hsub : Icc 0 (3 * s / (1 + 3 * s) + η) ⊆ Icc 0 (3 * s / (1 + 3 * s) + ρ) :=
    Icc_subset_Icc le_rfl (by linarith)
  exact ⟨by linarith [h.cap], h.criticalMem, h.zeroMem, h.zero, h.anti,
    fun x hx => h.solve x (hsub hx), fun t ht x hx => h.bounds t ht x (hsub hx)⟩

theorem InverseBounds.tpos (h : InverseBounds s lo hi K t x) : 0 < t :=
  Real.sqrt_pos.mp (by linarith [h.root.1])

theorem InverseControl.sample_strict (h : InverseControl p s lo hi ρ K)
    {v y : ℝ} (ht : t ∈ Icc lo hi) (hv : v ∈ Icc lo hi)
    (hx : x ∈ Icc 0 (3 * s / (1 + 3 * s) + ρ)) (hy : y ∈ Icc 0 (3 * s / (1 + 3 * s) + ρ))
    (he : realX p t = x) (he' : realX p v = y) (hxy : x < y) :
    Selection.sample y (√v) < Selection.sample x (√t) := by
  have bt := h.bounds t ht x hx he
  have bv := h.bounds v hv y hy he'
  have htv := (h.anti.lt_iff_gt ht hv).mp (by rwa [he, he'])
  have hroot := Real.sqrt_lt_sqrt bv.tpos.le htv
  have hp := Real.sqrt_pos.mpr bv.tpos
  have hp' := Real.sqrt_pos.mpr bt.tpos
  have hu : √t < 1 := by linarith [bt.root.2]
  have hu' : √v < 1 := hroot.trans hu
  have hτ : realTau (√t) < realTau (√v) := by
    unfold realTau
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h₁ := real_covariance p hp' hu
  have h₂ := real_covariance p hp hu'
  rw [Real.sq_sqrt bt.tpos.le, he] at h₁
  rw [Real.sq_sqrt bv.tpos.le, he'] at h₂
  rw [h₁, h₂]
  exact h.anti bt.transformed bv.transformed
    ((sq_lt_sq₀ (realTau_pos hp' hu).le (realTau_pos hp hu').le).mpr hτ)

/-- The density stays a fixed distance from the binomial endpoints. -/
theorem InverseBounds.variance (h : InverseBounds s lo hi K t x) :
    1 / 16 ≤ Rate.density t * (1 - Rate.density t) := by
  have hd : 0 < 1 + 3 * √t := by positivity
  have h₁ : 1 / 4 ≤ Rate.density t := (le_div_iff₀ hd).mpr (by linarith [h.root.1])
  have h₂ : 1 / 4 ≤ 1 - Rate.density t := by
    have hu : Rate.density t ≤ 3 / 4 := (div_le_iff₀ hd).mpr (by linarith [h.root.2])
    linarith
  have hprod := mul_le_mul h₁ h₂ (by norm_num) (by linarith)
  linarith

end Copositive.Paper10.Contour
