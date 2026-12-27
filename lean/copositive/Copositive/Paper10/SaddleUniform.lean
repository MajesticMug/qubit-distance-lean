import Copositive.Paper10.SaddlePotential

/-!
# Uniform coefficient estimate on a collar of the critical family

The collar is chosen before the finite collection of shifts or the error
tolerance. Each coefficient is taken on an arbitrary circle in the punctured
unit disk, using the full exponential deformation.
-/

noncomputable section

namespace Copositive.Paper10.SaddleContour
open Filter Topology Set Contour
open scoped Real ComplexConjugate

variable {ι : Type*} [TopologicalSpace ι] {κ : Type*} [TopologicalSpace κ]
  {C : SaddleContour ι} {F E dF ddF : ι → ℂ → ℂ} {x a u : ι → ℝ}

/-- Retain the same curved arc while restricting the family of saddle radii. -/
def reindex (C : SaddleContour ι) {f : κ → ι} (hf : Continuous f) : SaddleContour κ where
  t := C.t ∘ f
  b := C.b
  db := C.db
  ht := C.ht.comp hf
  pos := fun i => C.pos (f i)
  deriv := C.deriv
  hdb := C.hdb
  flat := C.flat

theorem Stationary.reindex (h : C.Stationary F dF ddF x a) {f : κ → ι} (hf : Continuous f) :
    (C.reindex hf).Stationary (F ∘ f) (dF ∘ f) (ddF ∘ f) (x ∘ f) (a ∘ f) := by
  let g := fun p : κ × ℂ => (f p.1, p.2)
  have hg : Continuous g := (hf.comp continuous_fst).prodMk continuous_snd
  refine ⟨h.weight.comp hf, h.curvature.comp hf, fun i => h.positive (f i),
    h.onContour.comp ((hf.comp continuous_fst).prodMk continuous_snd),
    fun i => ?_, fun i => ?_, fun i => ?_, fun i => h.stationary (f i), fun i => h.quadratic (f i)⟩
  · exact (hg.tendsto (i, (C.t (f i) : ℂ))).eventually (h.derivative (f i))
  · exact (h.first (f i)).comp (x := (i, (C.t (f i) : ℂ))) (f := g) hg.continuousAt
  · exact (h.second (f i)).comp (x := (i, (C.t (f i) : ℂ))) (f := g) hg.continuousAt

theorem Generating.reindex (h : C.Generating F E) {f : κ → ι} (hf : Continuous f) :
    (C.reindex hf).Generating (F ∘ f) (E ∘ f) :=
  ⟨fun i => h.lt_one (f i), h.arc_lt_one, h.closed, fun i => h.entire (f i),
    fun i => h.real_axis (f i), fun i => h.onContour (f i)⟩

variable [CompactSpace ι]

theorem Stationary.collar_family (h : C.Stationary F dF ddF x a) (hu : Continuous u)
    (hstrict : ∀ i, x i ≤ u i → ∀ θ, θ ≠ 0 → |θ| ≤ π → (C.phase F x i (C.step i θ)).re < 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ τ ≤ ρ,
      let S : Set ι := {i | x i ≤ u i + τ}
      IsCompact S ∧ (C.reindex (show Continuous (fun i : S => i.val) from continuous_subtype_val)).LogSaddle
        (F ∘ Subtype.val) (dF ∘ Subtype.val) (ddF ∘ Subtype.val) (x ∘ Subtype.val) (a ∘ Subtype.val) := by
  obtain ⟨ρ, hρ, hgap⟩ := h.collar hu hstrict
  refine ⟨ρ, hρ, ?_⟩
  intro τ hτ S
  refine ⟨(isClosed_le h.weight (hu.add continuous_const)).isCompact,
    h.reindex continuous_subtype_val, ?_⟩
  intro i
  exact hgap i.val (i.property.trans (add_le_add le_rfl hτ))

variable {P p : ℂ → ℂ} {l : ι → ℝ}

/-- Uniform version of the local coefficient formula. -/
theorem uniform_deformed_layers (hP : ∀ z, HasDerivAt P (p z) z)
    (hrP : ∀ z, conj (P z) = P (conj z))
    (hp : Differentiable ℂ p) (hrp : ∀ z, conj (p z) = p (conj z))
    (hl : Continuous l) (ht : ∀ i, C.t i < 1) (hb : ∀ θ, C.b θ < 1) (hend : C.b π = C.b (-π))
    (hx : ∀ i, realX (scaled p (l i)) (C.t i) = x i)
    (hd : ∀ i, _root_.deriv (realX (scaled p (l i))) (C.t i) < 0)
    (hu : Continuous u)
    (hstrict : ∀ i, x i ≤ u i → ∀ θ, θ ≠ 0 → |θ| ≤ π →
      (C.phase (fun z => potential P (l z)) x i (C.step i θ)).re < 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ J : Finset ℤ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ m : ℕ in atTop, ∀ j ∈ J, ∀ i, x i ≤ u i + ρ → ∀ k n : ℕ,
        (6 * m : ℝ) * x i = k → (n : ℤ) = k + j → ∀ r : ℝ, 0 < r → r < 1 →
        let A := C.scale (fun z => potential P (l z)) (C.curvature p l) m k i
        0 < A ∧ |residueLayer m (residueExp m (l i) P) r n / A -
          (if Odd n then √(C.t i) ^ j else 0)| < ε := by
  have hG := generating_potential hP hrP ht hb hend l
  have hS := stationary_potential hP hp hrp hl ht hb hx hd
  obtain ⟨ρ, hρ, hfamily⟩ := hS.collar_family hu hstrict
  let S : Set ι := {i | x i ≤ u i + ρ}
  obtain ⟨hc, hs⟩ := hfamily ρ le_rfl
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hc
  refine ⟨ρ, hρ, ?_⟩
  intro J ε hε
  apply (eventually_all_finset J).mpr
  intro j _
  have hGr := hG.reindex (show Continuous (fun i : S => i.val) from continuous_subtype_val)
  filter_upwards [hs.uniform_layer hGr j hε, eventually_gt_atTop 0] with m hm hm0 i hi k n he hj r hr hr1
  refine ⟨hG.scale_pos i (hS.positive i) hm0 k, ?_⟩
  rw [Residue.residueExp_eq]
  exact hm ⟨i, hi⟩ k n he hj r hr hr1

end Copositive.Paper10.SaddleContour
