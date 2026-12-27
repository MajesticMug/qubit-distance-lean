import Copositive.Paper10.ContourLog

/-!
# A common interval of strictly decreasing real functions

The tiny angular margin is uniform. Only the endpoint neighborhoods need
to be enlarged, and the undeformed derivative has a much larger margin.
-/

noncomputable section

namespace Copositive.Paper10.Contour

open Set Filter Topology
open scoped ComplexConjugate

variable {p : ℂ → ℂ} {q : ℝ → ℝ} {t : ℝ}

theorem realX_affine (p : ℂ → ℂ) (l t : ℝ) :
    realX (scaled p l) t = (1-l) * realX (fun _ => 0) t + l * realX p t := by
  simp [realX, X_affine, sub_mul]

theorem realX_base (t : ℝ) : realX (fun _ => 0) t = (1-3*t)/(3*(1-t)) := by
  have h : X (fun _ => 0) t = (((1-3*t)/(3*(1-t)) : ℝ) : ℂ) := by
    simp [X]
  rw [realX, h, Complex.ofReal_re]

theorem realX_base_deriv (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (realX (fun _ => 0)) (-2/(3*(1-t)^2)) t := by
  have hne : 3 * (1-t) ≠ 0 := by linarith [ht.2]
  rw [show realX (fun _ => 0) = (fun r : ℝ => (1-3*r)/(3*(1-r))) from funext realX_base]
  have h := (((hasDerivAt_id' t).const_mul 3).const_sub 1).div
    (((hasDerivAt_id' t).const_sub 1).const_mul 3) hne
  convert! h using 1
  have : 1 - t ≠ 0 := by linarith [ht.2]
  field_simp
  ring

theorem realX_differentiable (hp : Differentiable ℂ p) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (realX p) (deriv (X p) (t : ℂ)).re t := by
  have hz : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
  have ho : (t : ℂ) ≠ 1 := by exact_mod_cast ht.2.ne
  exact (X_differentiable hp hz ho).hasDerivAt.real_of_complex

theorem realX_deriv_continuous (hp : Differentiable ℂ p) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (deriv (realX p)) t := by
  let D := {z : ℂ | z ≠ 0 ∧ z ≠ 1}
  have hD : IsOpen D := (isOpen_ne_fun continuous_id continuous_const).inter
    (isOpen_ne_fun continuous_id continuous_const)
  have hx : DifferentiableOn ℂ (X p) D := fun _ hz =>
    (X_differentiable hp hz.1 hz.2).differentiableWithinAt
  have hm : (t : ℂ) ∈ D :=
    ⟨by exact_mod_cast ht.1.ne', by exact_mod_cast ht.2.ne⟩
  have hder := ((hx.deriv hD).differentiableAt (hD.mem_nhds hm)).continuousAt
  apply (Complex.continuous_re.continuousAt.comp (hder.comp (Complex.continuous_ofReal.continuousAt (x := t)))).congr
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact (realX_differentiable hp hr).deriv.symm

theorem radius_range : 0 < ell^2 ∧ ell^2 < kappa^2 ∧ kappa^2 < 1 := by
  obtain ⟨he, he'⟩ := ell_bounds
  obtain ⟨hk, hk'⟩ := kappa_bounds
  exact ⟨by positivity, by nlinarith, by nlinarith⟩

theorem AngularBounds.collar (h : AngularBounds q p) (hc : Continuous q)
    (hp : Differentiable ℂ p) (hr : ∀ z, conj (p z) = p (conj z)) :
    ∃ lo hi c : ℝ, 0 < lo ∧ lo < ell^2 ∧ kappa^2 < hi ∧ hi < 1 ∧ 0 < c ∧
      ∀ l ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc lo hi, deriv (realX (scaled p l)) t ≤ -c := by
  obtain ⟨ha, hab, hb⟩ := radius_range
  have core (t) (ht : t ∈ Icc (ell^2) (kappa^2)) : deriv (realX p) t < -(margin/2) := by
    have hd := (h.real_deriv hc hp hr ht).1
    have hm : margin/2 < margin/t^2 := by
      have hs : 0 < t := ha.trans_le ht.1
      exact div_lt_div_of_pos_left margin_pos (by positivity) (by nlinarith [ht.2])
    exact hd.trans_lt (neg_lt_neg hm)
  have near (t) (ht : t ∈ Icc (ell^2) (kappa^2)) :
      ∀ᶠ y in 𝓝 t, y ∈ Ioo (0 : ℝ) 1 ∧ deriv (realX p) y < -(margin/2) := by
    have hu := Icc_subset_Ioo ha hb ht
    exact (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hu)).and
      ((realX_deriv_continuous hp hu).eventually (gt_mem_nhds (core t ht)))
  obtain ⟨a,b,⟨hal,hbl⟩,hl⟩ := (near _ (left_mem_Icc.mpr hab.le)).exists_Ioo_subset
  obtain ⟨d,e,⟨hdr,her⟩,hu⟩ := (near _ (right_mem_Icc.mpr hab.le)).exists_Ioo_subset
  obtain ⟨lo,hlo,hlo'⟩ := exists_between hal
  obtain ⟨hi,hhi',hhi⟩ := exists_between her
  have h₀ := (hl (show lo ∈ Ioo a b from ⟨hlo,hlo'.trans hbl⟩)).1.1
  have h₁ := (hu (show hi ∈ Ioo d e from ⟨hdr.trans hhi',hhi⟩)).1.2
  refine ⟨lo, hi, margin/2, h₀, hlo', hhi', h₁, half_pos margin_pos, ?_⟩
  intro l hlam t ht
  have hw : deriv (realX p) t < -(margin/2) := by
    rcases lt_or_ge t (ell^2) with he | he
    · exact (hl ⟨hlo.trans_le ht.1, he.trans hbl⟩).2
    rcases lt_or_ge (kappa^2) t with hk | hk
    · exact (hu ⟨hdr.trans hk, ht.2.trans_lt hhi⟩).2
    exact core _ ⟨he,hk⟩

  have ht' := Icc_subset_Ioo h₀ h₁ ht
  have hb' : -2/(3*(1-t)^2) ≤ -(margin/2) := by
    rw [div_le_iff₀ (by nlinarith [sq_pos_of_pos (sub_pos.mpr ht'.2)] : 0 < 3*(1-t)^2)]
    unfold margin
    nlinarith [ht'.1, ht'.2]
  have hx := (realX_differentiable hp ht').differentiableAt.hasDerivAt
  have hsum := ((realX_base_deriv ht').const_mul (1-l)).fun_add (hx.const_mul l)
  rw [show realX (scaled p l) = _ from funext (realX_affine p l), hsum.deriv]
  nlinarith only [mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr hlam.2),
    mul_le_mul_of_nonneg_left hw.le hlam.1]

end Copositive.Paper10.Contour
