import Copositive.Paper10.Graph
import Copositive.Paper10.PhaseGap
import Copositive.Paper10.ContourFamily
import Copositive.Paper10.SaddleUniform

/-!
# One family of actual coefficient contours

The scalar derivative is strictly negative throughout the inverse window.
Use this whole compact graph to obtain a common angular collar, then narrow
the graph once. The contour of an individual point stays the same.
-/

noncomputable section

namespace Copositive.Paper10.Contour.Window

open Filter Set
open scoped Real

variable {q : ℝ → ℝ} {P p : ℂ → ℂ} (w : Window p) (h : Data q P p)

def contour (ρ : ℝ) : SaddleContour (w.Point ρ) :=
  h.angular.toPolarBounds.family h.curve h.smooth h.slope Point.ct Point.tpos

theorem generating (ρ : ℝ) :
    (w.contour h ρ).Generating (fun z => potential P z.l) (fun z => Residue.expFactor z.l P) := by
  apply SaddleContour.generating_potential h.primitive h.symmetry Point.tlt
  · exact fun θ => (h.angular.polar_range θ).2
  · simp [contour, polarW]

theorem stationary (ρ : ℝ) :
    (w.contour h ρ).Stationary (fun z => potential P z.l)
      (fun z => SaddleContour.potentialD p z.l) (fun z => SaddleContour.potentialDD p z.l)
      Point.x ((w.contour h ρ).curvature p Point.l) := by
  exact SaddleContour.stationary_potential h.primitive h.entire h.real Point.cl Point.tlt
    (fun θ => (h.angular.polar_range θ).2) (fun _ => rfl)
    (fun z => w.decreasing z.l z.lmem z.t z.tmem)

private theorem strict_below (z : w.Point w.width) (hx : z.x ≤ fraction z.s)
    (θ : ℝ) (hne : θ ≠ 0) (hπ : |θ| ≤ π) :
    ((w.contour h w.width).phase (fun i => potential P i.l) Point.x z
      ((w.contour h w.width).step z θ)).re < 0 :=
  OffAxis.strict_of_inverse (C := w.contour h w.width) (L := Point.l) (x := Point.x)
    (i := z) h (fun _ => rfl) z.lmem z.smem z.center (z.control le_rfl)
    z.tmem rfl z.range.1 hx hne hπ

/-- The same contour, stationary equations and strictly negative nonzero angular
increments work simultaneously for the entire narrowed graph. -/
theorem saddle :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ w.width ∧
      (w.contour h ρ).LogSaddle (fun z => potential P z.l)
        (fun z => SaddleContour.potentialD p z.l) (fun z => SaddleContour.potentialDD p z.l)
        Point.x ((w.contour h ρ).curvature p Point.l) := by
  let _ : CompactSpace (w.Point w.width) := w.compact h.entire _
  obtain ⟨r, hr, hgap⟩ := (w.stationary h w.width).collar Point.cu (w.strict_below h)
  let ρ := min r w.width
  have hρ : ρ ≤ w.width := min_le_right _ _
  refine ⟨ρ, lt_min hr w.width_pos, hρ, w.stationary h ρ, ?_⟩
  intro z θ hne hπ
  let y : w.Point w.width := ⟨z.val, z.center, z.range.1, z.range.2.trans (add_le_add le_rfl hρ)⟩
  have hy : y.x ≤ fraction y.s + r := z.range.2.trans (add_le_add le_rfl (min_le_left r w.width))
  exact hgap y hy θ hne hπ

/-- The local coefficient formula from the contour data. The collar precedes both the
shift set and the tolerance. -/
theorem uniform_coefficients (h : Data q P p) :
    ∃ w : Window p, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ w.width ∧ ∀ J : Finset ℤ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ m : ℕ in atTop, ∀ j ∈ J, ∀ z : w.Point ρ, ∀ k n : ℕ,
        (6 * m : ℝ) * z.x = k → (n : ℤ) = k + j → ∀ r : ℝ, 0 < r → r < 1 →
        let C := w.contour h ρ
        let A := C.scale (fun i => potential P i.l) (C.curvature p Point.l) m k z
        0 < A ∧ |residueLayer m (residueExp m z.l P) r n / A -
          (if Odd n then √z.t ^ j else 0)| < ε := by
  obtain ⟨w⟩ := h.window
  obtain ⟨ρ, hρ, hρ', hs⟩ := w.saddle h
  let _ : CompactSpace (w.Point ρ) := w.compact h.entire ρ
  have hg := w.generating h ρ
  refine ⟨w, ρ, hρ, hρ', ?_⟩
  intro J ε hε
  apply (eventually_all_finset J).mpr
  intro j _
  filter_upwards [hs.uniform_layer hg j hε, eventually_gt_atTop 0] with m hm hm0 z k n he hj r hr hr1
  refine ⟨hg.scale_pos z (hs.positive z) hm0 k, ?_⟩
  rw [Residue.residueExp_eq]
  exact hm z k n he hj r hr hr1

end Copositive.Paper10.Contour.Window
