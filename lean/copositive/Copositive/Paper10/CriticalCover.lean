import Copositive.Paper10.SaddleGraph
import Copositive.Paper10.RealMinimumScale
import Copositive.Paper10.SelectionSaddle

/-!
# One critical normalization for every coefficient in a local interval

For each target u we first fix s, l and the critical point. Varying the
coefficient fraction y changes only the last coordinate of the graph.
In particular, the entire function and its normalizing constant stay fixed.
-/

noncomputable section

namespace Copositive.Paper10.Contour.Window

open Real Set

variable {q : ℝ → ℝ} {P p : ℂ → ℂ} {w : Window p} {ρ : ℝ}

def Point.normalizer (P : ℂ → ℂ) (z : w.Point ρ) : ℝ :=
  exp (potential P z.l (z.s^2 : ℝ)).re

theorem normalizer_continuous (h : Data q P p) :
    Continuous (Point.normalizer P : w.Point ρ → ℝ) := by
  let C := h.angular.toPolarBounds.family h.curve h.smooth h.slope
    (t := fun z : w.Point ρ => z.s^2) (Point.cs.pow 2) (fun z => sq_pos_of_pos z.spos)
  have hf := SaddleContour.potential_on_contour (C := C) h.primitive Point.cl
    (fun z => (root_mem z.smem).2.trans_lt radius_range.2.2) (fun θ => (h.angular.polar_range θ).2)
  have h0 : Continuous (fun z : w.Point ρ => potential P z.l (C.zeta z 0)) :=
    hf.comp (continuous_id.prodMk continuous_const)
  simp only [SaddleContour.zeta_zero] at h0
  exact continuous_exp.comp (Complex.continuous_re.comp h0)

theorem upper_fraction (hρ : ρ ≤ w.width) : fraction saddleRoot + ρ < 1/2 := by
  have hc := w.inverse saddleRoot (right_mem_Icc.mpr root_interval.1.le) 0
    (left_mem_Icc.mpr zero_le_one) (realX_base_root p)
  exact (hc.shrink hρ).cap.trans (by norm_num)

private theorem same_deformation (h : Data q P p) (hρ : 0 < ρ) (hw : ρ ≤ w.width)
    (u : ℝ) (hu : u ∈ Icc delta (fraction saddleRoot)) :
    ∃ v : w.Point ρ, v.t = v.s^2 ∧ Rate.density (v.s^2) = u ∧
      ∀ y ∈ Icc 0 (u + ρ), ∃ z : w.Point ρ, z.x = y ∧ z.l = v.l ∧ z.s = v.s := by
  obtain ⟨s, hs, rfl⟩ := fraction_covers hu
  obtain ⟨l, hl, he⟩ := h.choose_center hs
  have ctrl := (w.inverse s hs l hl he).shrink hw
  have h0 : 0 ≤ fraction s := le_trans (by norm_num [delta]) hu.1
  have hm : realX (scaled p l) (s^2) ∈ Icc 0 (fraction s + ρ) := by
    rw [he]
    exact ⟨h0, le_add_of_nonneg_right hρ.le⟩
  let v : w.Point ρ := ⟨(⟨s, hs⟩, ⟨l, hl⟩, ⟨s^2, ctrl.criticalMem⟩), he, hm⟩
  refine ⟨v, rfl, fraction_sq v.spos.le, ?_⟩
  intro y hy
  obtain ⟨t, ht, ht'⟩ := ctrl.solve y hy
  have hmem : realX (scaled p l) t ∈ Icc 0 (fraction s + ρ) := by rwa [ht']
  exact ⟨⟨(⟨s, hs⟩, ⟨l, hl⟩, ⟨t, ht⟩), he, hmem⟩, ht', rfl, rfl⟩

theorem cover (h : Data q P p) (hρ : 0 < ρ) (hw : ρ ≤ w.width) :
    Selection.Cover (w.contour h ρ) (fun z => potential P z.l) (fun z => Residue.expFactor z.l P)
      Point.x (fun z => z.s^2) (Point.normalizer P) (fraction saddleRoot) ρ w.K := by
  have minima (z : w.Point ρ) := real_minima h.primitive w.pos w.bound (z.control hw).anti
    (z.control hw).criticalMem (z.center.trans (fraction_sq z.spos.le).symm) z.tmem (x := z.x) rfl
  have contacts (z : w.Point ρ) (he : (w.contour h ρ).t z = z.s^2) (θ : ℝ) (hθ : θ ∈ Icc (-π) π) :=
    OffAxis.contact (C := w.contour h ρ) (i := z) h (fun _ => rfl) z.lmem z.smem z.center
      (OffAxis.comparison h z.lmem z.smem z.center) he hθ
  refine ⟨Point.cs.pow 2, normalizer_continuous h, fun z => sq_pos_of_pos z.spos, fun z => exp_pos _,
    fun z => (minima z).1, fun z => (minima z).2, ?_, ?_, fun z => (z.bounds hw).negative,
    ?_, fun z he θ hθ => (contacts z he θ hθ).1, fun z he θ hθ => (contacts z he θ hθ).2⟩
  · intro z
    rw [fraction_sq z.spos.le]
    exact (z.bounds hw).density
  · intro z
    rw [fraction_sq z.spos.le]
    exact (z.bounds hw).positive
  · intro u hu
    obtain ⟨v, hv, hu', solve⟩ := same_deformation h hρ hw u hu
    refine ⟨v, hv, hu', ?_⟩
    intro y hy
    obtain ⟨z, hx, hl, hs⟩ := solve y hy
    refine ⟨z, hx, by rw [hl], by rw [hs], ?_⟩
    unfold Point.normalizer
    rw [hl, hs]

end Copositive.Paper10.Contour.Window
