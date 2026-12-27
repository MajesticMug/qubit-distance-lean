import Copositive.Paper10.ContourLog
import Copositive.Paper10.Rate
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Two minima on the positive ray

For the saddle phase the logarithmic derivative has the sign of x − X.
For the layer weight it has the sign of density − X. The same interval
argument gives both minima, including endpoint critical points.
-/

noncomputable section

namespace Copositive.Paper10.Contour

open Real Set Filter

variable {P p : ℂ → ℂ} {l x s t q r lo hi : ℝ}

theorem density_strict {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Rate.density a < Rate.density b := by
  unfold Rate.density
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [sqrt_lt_sqrt ha.le hab]

private theorem correction_deriv (x : ℝ) (ht : 0 < t) :
    HasDerivAt (fun q => 3*x*log q - 6*log (1+3*√q)) (3 * (x - Rate.density t) / t) t := by
  have hs := ((hasDerivAt_sqrt ht.ne').const_mul 3).const_add 1
  have h := ((hasDerivAt_log ht.ne').const_mul (3*x)).sub
    ((hs.log (by positivity)).const_mul 6)
  refine h.congr_deriv ?_
  unfold Rate.density
  have ht' := sqrt_pos.mpr ht
  field_simp
  linarith only [sq_sqrt ht.le]

/-- Once the density catches up to x, the logarithmic correction
strictly decreases even if the initial derivative is zero. -/
theorem correction_strict (ht : 0 < t) (hx : x ≤ Rate.density t) (hq : t < q) :
    3*x*log q - 6*log (1+3*√q) < 3*x*log t - 6*log (1+3*√t) := by
  have ha : StrictAntiOn (fun u => 3*x*log u - 6*log (1+3*√u)) (Icc t q) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun u hu => (correction_deriv x (ht.trans_le hu.1)).continuousAt.continuousWithinAt
    intro u hu
    rw [interior_Icc] at hu
    have hp := ht.trans hu.1
    rw [(correction_deriv x hp).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num)
      (sub_neg.mpr (hx.trans_lt (density_strict ht hu.1)))) hp
  exact ha (left_mem_Icc.mpr hq.le) (right_mem_Icc.mpr hq.le) hq

theorem correction_le (hs : 0 < s) (hst : s^2 ≤ t) (hx : x ≤ 3*s / (1 + 3*s)) (hq : t ≤ q) :
    3*x*log q - 6*log (1+3*√q) ≤ 3*x*log t - 6*log (1+3*√t) := by
  rcases hq.eq_or_lt with he | h
  · rw [he]
  have hs' := sq_pos_of_pos hs
  refine (correction_strict (hs'.trans_le hst) ?_ h).le
  have h₀ : x ≤ Rate.density (s^2) := by rwa [Rate.density, sqrt_sq hs.le]
  rcases hst.eq_or_lt with he | hlt
  · rwa [← he]
  exact h₀.trans (density_strict hs' hlt).le

private theorem phase_deriv (hP : ∀ z, HasDerivAt P (p z) z) (l x : ℝ) (ht : 0 < t) (hu : t < 1) :
    HasDerivAt (fun q : ℝ => (potential P l q).re - (1-3*x)*log q)
      (3 * (x - realX (scaled p l) t) / t) t := by
  have hh : ‖(t : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hd := (potential_hasDerivAt hP l (Complex.ofReal_ne_zero.mpr ht.ne') hh).real_of_complex
  refine (hd.sub ((hasDerivAt_log ht.ne').const_mul (1-3*x))).congr_deriv ?_
  simp [Complex.div_ofReal_re, Complex.mul_re, realX]
  ring

theorem logW_real_deriv (hP : ∀ z, HasDerivAt P (p z) z) (l : ℝ) (ht : 0 < t) (hu : t < 1) :
    HasDerivAt (fun q : ℝ => logW P l q)
      (3 * (Rate.density t - realX (scaled p l) t) / t) t := by
  have hd := (phase_deriv hP l 0 ht hu).sub (correction_deriv 0 ht)
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [lt_mem_nhds ht] with y hy
  rw [logW, Complex.norm_real, Real.norm_of_nonneg (show 0 < y from hy).le, Pi.sub_apply]
  ring

private theorem minimum {f X Y : ℝ → ℝ} (hlo : 0 < lo)
    (hd : ∀ u ∈ Icc lo hi, HasDerivAt f (3 * (Y u - X u) / u) u)
    (ha : StrictAntiOn X (Icc lo hi)) (hm : MonotoneOn Y (Icc lo hi))
    (hr : r ∈ Icc lo hi) (hc : X r = Y r) (ht : t ∈ Icc lo hi) : f r ≤ f t := by
  have hf : ContinuousOn f (Icc lo hi) :=
    fun u hu => (hd u hu).continuousAt.continuousWithinAt
  rcases le_total t r with h | h
  · have hs : Icc t r ⊆ Icc lo hi := Icc_subset_Icc ht.1 hr.2
    have hdec : StrictAntiOn f (Icc t r) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hf.mono hs)
      intro u hu
      rw [interior_Icc] at hu
      have hu' := hs (Ioo_subset_Icc_self hu)
      have hlt : Y u < X u := (hm hu' hr hu.2.le).trans_lt (hc ▸ ha hu' hr hu.2)
      rw [(hd u hu').deriv]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hlt))
        (hlo.trans_le hu'.1)
    exact hdec.antitoneOn (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  have hs : Icc r t ⊆ Icc lo hi := Icc_subset_Icc hr.1 ht.2
  have hinc : StrictMonoOn f (Icc r t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hf.mono hs)
    intro u hu
    rw [interior_Icc] at hu
    have hu' := hs (Ioo_subset_Icc_self hu)
    have hlt : X u < Y u := (ha hr hu' hu.1).trans_le (hc ▸ hm hr hu' hu.1.le)
    rw [(hd u hu').deriv]
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hlt)) (hlo.trans_le hu'.1)
  exact hinc.monotoneOn (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

theorem logW_minimum (hP : ∀ z, HasDerivAt P (p z) z) (hlo : 0 < lo) (hhi : hi < 1)
    (ha : StrictAntiOn (realX (scaled p l)) (Icc lo hi)) (hr : r ∈ Icc lo hi)
    (hc : realX (scaled p l) r = Rate.density r) (ht : t ∈ Icc lo hi) :
    logW P l r ≤ logW P l t := by
  refine minimum (Y := Rate.density) (f := fun u : ℝ => logW P l u) hlo ?_ ha ?_ hr hc ht
  · exact fun u hu => logW_real_deriv hP l (hlo.trans_le hu.1) (hu.2.trans_lt hhi)
  intro u hu v _ huv
  rcases huv.eq_or_lt with he | hlt
  · rw [he]
  exact (density_strict (hlo.trans_le hu.1) hlt).le

theorem phase_minimum (hP : ∀ z, HasDerivAt P (p z) z) (hlo : 0 < lo) (hhi : hi < 1)
    (ha : StrictAntiOn (realX (scaled p l)) (Icc lo hi)) (ht : t ∈ Icc lo hi)
    (he : realX (scaled p l) t = x) (hr : r ∈ Icc lo hi) :
    Rate.phase x t (exp (potential P l t).re) ≤ Rate.phase x r (exp (potential P l r).re) := by
  rw [Rate.phase, Rate.phase, log_exp, log_exp]
  exact minimum (Y := fun _ => x) (f := fun u : ℝ => (potential P l u).re - (1-3*x)*log u) hlo
    (fun u hu => phase_deriv hP l x (hlo.trans_le hu.1) (hu.2.trans_lt hhi))
    ha (fun _ _ _ _ _ => le_rfl) ht he hr

end Copositive.Paper10.Contour
