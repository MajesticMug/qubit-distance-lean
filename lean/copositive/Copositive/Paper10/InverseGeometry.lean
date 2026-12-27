import Copositive.Paper10.ContourDerivative
import Copositive.Paper10.ContourWeight
import Copositive.Paper10.SelectionPolynomial

/-!
# Real covariance and the two sample points

The real part of the covariance formula suffices even when the deformation
is not assumed real on the real axis. A short extension below the smallest
critical radius keeps both square-root charts in the derivative interval.
-/

noncomputable section

namespace Copositive.Paper10.Contour

open Set Filter Topology

def realTau (s : ℝ) : ℝ := (1 - s) / (1 + 3 * s)

variable {s t x lo hi : ℝ}

theorem realTau_pos (hs : 0 < s) (hs1 : s < 1) : 0 < realTau s :=
  div_pos (sub_pos.mpr hs1) (by positivity)

theorem realTau_anti (hs : 0 < s) (hst : s ≤ t) : realTau t ≤ realTau s := by
  have ht := hs.trans_le hst
  unfold realTau
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem realTau_twice (hs : 0 < s) : realTau (realTau s) = s := by
  have hd : 1 + 3 * realTau s = 4 / (1 + 3 * s) := by
    unfold realTau
    field_simp
    ring
  rw [realTau, hd, realTau]
  field_simp
  ring

theorem realTau_saddle (hs : s ∈ Icc ell saddleRoot) :
    realTau s ^ 2 ∈ Icc (1/3 : ℝ) (kappa ^ 2) := by
  have hpos : 0 < s := by linarith [hs.1, ell_bounds.1]
  have hu : s < 1 := by linarith [hs.2, saddleRoot_bounds.2]
  constructor
  · unfold realTau
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h : s ^ 2 ≤ saddleRoot ^ 2 := pow_le_pow_left₀ hpos.le hs.2 2
    linarith [hs.2, saddleRoot_eq]
  · exact pow_le_pow_left₀ (realTau_pos hpos hu).le
      (realTau_anti (by linarith [ell_bounds.1]) hs.1) 2

theorem real_covariance (p : ℂ → ℂ) (hs : 0 < s) (hu : s < 1) :
    Selection.sample (realX p (s ^ 2)) s = realX p (realTau s ^ 2) := by
  have h0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have h1 : 1 - (s : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hu.ne')
  have hm : 1 + (s : ℂ) ≠ 0 := by exact_mod_cast (show 1 + s ≠ 0 by positivity)
  have h := congrArg Complex.re (covariance p h0 h1 hm (tau_den_ne (by simpa using hs.le)))
  have ht : (realTau s : ℂ) = tau s := by
    unfold realTau tau
    push_cast
    rfl
  rw [← ht, ← Complex.ofReal_pow, ← Complex.ofReal_pow] at h
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.ofReal_im,
    Complex.ofReal_re, Complex.div_ofReal_re, Complex.one_re] at h
  norm_num at h
  simp only [Selection.sample, realX, Complex.ofReal_pow]
  linarith

theorem real_transformed_zero (p : ℂ → ℂ) (hs : 0 < s) (hu : s < 1)
    (h : realX p (s ^ 2) = 3 * s / (1 + 3 * s)) :
    realX p (realTau s ^ 2) = 0 := by
  rw [← real_covariance p hs hu, h, Selection.sample]
  field_simp
  ring

theorem sample_size (hs : s ∈ Ioo (14/100 : ℝ) (62/100)) (hx : x ∈ Ico (0 : ℝ) (32/100)) :
    -10 ≤ Selection.sample x s ∧ Selection.sample x (-s) ∈ Icc (1/2 : ℝ) 10 := by
  have hpos : 0 < s := by linarith [hs.1]
  have hdiv : x / s ≤ 3 := (div_le_iff₀ hpos).mpr (by linarith [hs.1, hx.2])
  have hlo : 0 ≤ 3 * (1 - x) * s + x / s :=
    add_nonneg (mul_nonneg (by linarith [hx.2]) hpos.le) (div_nonneg hx.1 hpos.le)
  have hhi : 3 * (1 - x) * s + x / s ≤ 5 := by
    linarith [hs.2, mul_nonneg hx.1 hpos.le]
  simp only [Selection.sample, mul_neg, div_neg, mem_Icc]
  constructor
  · linarith [hx.2]
  · constructor <;> linarith [hx.1, hx.2]

theorem inverse_collar (hlo : lo < ell ^ 2) (hhi : kappa ^ 2 < hi) :
    ∃ a : ℝ, 14 / 100 < a ∧ a < ell ∧ lo < a ^ 2 ∧ realTau a ^ 2 < hi := by
  have hpos : 0 < ell := by linarith [ell_bounds.1]
  have ht : ContinuousAt (fun z => realTau z ^ 2) ell := by
    unfold realTau
    exact ((continuousAt_const.sub continuousAt_id).div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
        (show 1 + 3 * ell ≠ 0 by positivity)).pow 2
  have hs : ContinuousAt (fun z : ℝ => z ^ 2) ell := continuousAt_id.pow _
  have h : ∀ᶠ a : ℝ in 𝓝[<] ell, 14 / 100 < a ∧ a < ell ∧ lo < a ^ 2 ∧ realTau a ^ 2 < hi := by
    filter_upwards [eventually_mem_nhdsWithin,
      (lt_mem_nhds ell_bounds.1).filter_mono nhdsWithin_le_nhds,
      hs.continuousWithinAt.preimage_mem_nhdsWithin (lt_mem_nhds hlo),
      ht.continuousWithinAt.preimage_mem_nhdsWithin (gt_mem_nhds hhi)]
      with a hu hl h₁ h₂
    exact ⟨hl, hu, h₁, h₂⟩
  exact h.exists

end Copositive.Paper10.Contour
