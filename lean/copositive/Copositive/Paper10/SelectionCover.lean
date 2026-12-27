import Copositive.Paper10.SelectionFamily
import Copositive.Paper10.RateScale
import Copositive.Paper10.MultiplierExteriorRate

/-!
# Common geometric data and a uniform exterior rate

A point of the compact family records one deformation and one saddle
location for that deformation. Each critical point has a full interval of
centers with the same entire factor and the same critical normalizer.
We only use the global contour estimate at critical points.
-/

noncomputable section

namespace Copositive.Paper10.Selection

open Real Set

variable {ι : Type*} [TopologicalSpace ι]

/-- The inputs are pointwise comparisons on the compact saddle family.
Here r is the critical squared radius and D the ray factor at that radius. -/
structure Cover (C : SaddleContour ι) (F E : ι → ℂ → ℂ) (x r D : ι → ℝ) (b ρ K : ℝ) : Prop where
  r_cont : Continuous r
  D_cont : Continuous D
  r_pos : ∀ z, 0 < r z
  D_pos : ∀ z, 0 < D z
  phase : ∀ z, Rate.phase (x z) (C.t z) (C.rayFactor F z) ≤ Rate.phase (x z) (r z) (D z)
  minimum : ∀ z, Rate.weight (r z) (D z) ≤ Rate.weight (C.t z) (C.rayFactor F z)
  close : ∀ z, |x z - Rate.density (C.t z)| ≤ K * |x z - Rate.density (r z)|
  positive : ∀ z, sample (x z) √(C.t z) ∈ Icc (-10) (Rate.density (r z))
  negative : ∀ z, sample (x z) (-√(C.t z)) ∈ Icc (1/2) 10
  cover : ∀ u ∈ Icc delta b, ∃ p, C.t p = r p ∧ Rate.density (r p) = u ∧
    ∀ y ∈ Icc 0 (u + ρ), ∃ z, x z = y ∧ E z = E p ∧ r z = r p ∧ D z = D p
  angular : ∀ p, C.t p = r p → ∀ θ ∈ Icc (-π) π,
    Rate.weight (C.radius p θ) (exp (F p (C.zeta p θ)).re) ≤ Rate.weight (r p) (D p)
  contact : ∀ p, C.t p = r p → ∀ θ ∈ Icc (-π) π,
    Rate.weight (C.radius p θ) (exp (F p (C.zeta p θ)).re) = Rate.weight (r p) (D p) →
      Rate.density (C.radius p θ) = Rate.density (r p)

variable [CompactSpace ι] {C : SaddleContour ι} {F dF ddF E : ι → ℂ → ℂ}
  {x a r D : ι → ℝ} {b ρ K : ℝ}

/-- On the compact set of critical points and contour angles a single
exponent works at every layer beyond the local window. -/
theorem Cover.exterior_rate (h : Cover C F E x r D b ρ K)
    (hs : C.LogSaddle F dF ddF x a) (hρ : 0 < ρ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ p, C.t p = r p →
      C.ExteriorRate F p (Rate.density (r p)) ρ σ (Rate.weight (r p) (D p)) := by
  let P := {p : ι | C.t p = r p}
  have hP : IsClosed P := isClosed_eq C.ht h.r_cont
  let : CompactSpace P := isCompact_iff_compactSpace.mp hP.isCompact
  let Critical := (↥P) × (↥(Icc (-π) π))
  let point : Critical → ι × ℝ := fun z => (z.1.val, z.2.val)
  have hp : Continuous point :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have hr := h.r_cont.comp (continuous_fst.comp hp)
  have hD := h.D_cont.comp (continuous_fst.comp hp)
  have hW : Continuous (fun z : Critical => Rate.weight (r z.1.val) (D z.1.val)) :=
    (hD.mul ((continuous_const.add (continuous_const.mul hr.sqrt)).pow 6)).div hr
      (fun z => (h.r_pos _).ne')
  have ht := C.continuous_radius.comp hp
  have hF := Real.continuous_exp.comp (Complex.continuous_re.comp (hs.onContour.comp hp))
  obtain ⟨σ, hσ, htail⟩ := Rate.uniform_tail ht hF hW (Rate.continuous_density.comp hr)
    (fun z => C.pos_radius _ _) (fun z => exp_pos _) (fun z => Rate.weight_pos (h.r_pos _) (h.D_pos _))
    (fun z => h.angular _ z.1.property _ z.2.property)
    (fun z => h.contact _ z.1.property _ z.2.property) hρ
  exact ⟨σ, hσ, fun p he θ hθ => htail (⟨p, he⟩, ⟨θ, hθ⟩)⟩

end Copositive.Paper10.Selection
