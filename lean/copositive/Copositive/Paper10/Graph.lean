import Copositive.Paper10.Curve

/-!
# A compact parameter space for all local tests

An index consists of a critical square root s, deformation l, and coefficient
radius t. The observed fraction is X_l(t). The two defining conditions
are closed in a product of compact intervals. This avoids any choice of a
continuous inverse for the coefficient fraction.
-/

noncomputable section

namespace Copositive.Paper10.Contour

open Set

variable {q : ℝ → ℝ} {P p : ℂ → ℂ}

/-- The interval for the real derivative is slightly larger than the interval
of radii required at and below the critical fraction. -/
structure Window (p : ℂ → ℂ) where
  lo : ℝ
  hi : ℝ
  width : ℝ
  K : ℝ
  pos : 0 < lo
  bound : hi < 1
  width_pos : 0 < width
  K_pos : 0 < K
  decreasing : ∀ l ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc lo hi, deriv (realX (scaled p l)) t < 0
  inverse : ∀ s ∈ Icc ell saddleRoot, ∀ l ∈ Icc (0 : ℝ) 1,
    realX (scaled p l) (s^2) = fraction s → InverseControl (scaled p l) s lo hi width K

theorem Data.window (h : Data q P p) : Nonempty (Window p) := by
  obtain ⟨lo,hi,c,h₀,hlo,hhi,h₁,hc,hd⟩ := h.angular.collar h.curve h.entire h.real
  obtain ⟨ρ,K,hρ,hK,hsolve⟩ := uniform_inverse hlo hhi hc
  exact ⟨⟨lo,hi,ρ,K,h₀,h₁,hρ,hK,
    fun l hl t ht => (hd l hl t ht).trans_lt (neg_neg_of_pos hc),
    fun s hs l hl he => hsolve _ s hs he (hd l hl)⟩⟩

namespace Window

variable (w : Window p)

abbrev Box := ↥(Icc ell saddleRoot) × ↥(Icc (0 : ℝ) 1) × ↥(Icc w.lo w.hi)

def admissible (ρ : ℝ) : Set w.Box := {z |
  realX (scaled p z.2.1) ((z.1 : ℝ)^2) = fraction z.1 ∧
  realX (scaled p z.2.1) z.2.2 ∈ Icc 0 (fraction z.1 + ρ)}

abbrev Point (ρ : ℝ) := ↥(w.admissible ρ)

private theorem continuous_scaled {ι : Type*} [TopologicalSpace ι] {t l : ι → ℝ}
    (hp : Differentiable ℂ p) (ht : Continuous t) (hl : Continuous l)
    (hr : ∀ i, t i ∈ Ioo (0 : ℝ) 1) :
    Continuous (fun i => realX (scaled p (l i)) (t i)) := by
  have hc (f : ℂ → ℂ) (hf : Differentiable ℂ f) : Continuous (fun i => realX f (t i)) :=
    continuous_iff_continuousAt.mpr fun i => (realX_differentiable hf (hr i)).continuousAt.comp ht.continuousAt
  simp_rw [realX_affine]
  exact ((continuous_const.sub hl).mul (hc _ (differentiable_const _))).add (hl.mul (hc _ hp))

theorem continuous_fraction {ι : Type*} [TopologicalSpace ι] {s : ι → ℝ}
    (hs : Continuous s) (hp : ∀ i, 0 < s i) : Continuous (fun i => fraction (s i)) := by
  unfold fraction
  exact (continuous_const.mul hs).div (continuous_const.add (continuous_const.mul hs))
    (fun i => by have := hp i; positivity)

theorem compact (hp : Differentiable ℂ p) (ρ : ℝ) : CompactSpace (w.Point ρ) := by
  have hs : Continuous (fun z : w.Box => (z.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have hl : Continuous (fun z : w.Box => (z.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have ht : Continuous (fun z : w.Box => (z.2.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hu := continuous_fraction hs (fun z => lt_of_lt_of_le
    (show 0 < ell by linarith [ell_bounds.1]) z.1.property.1)
  have hc := continuous_scaled hp (hs.pow 2) hl
    (fun z => Icc_subset_Ioo radius_range.1 radius_range.2.2 (root_mem z.1.property))
  have hx := continuous_scaled hp ht hl (fun z => Icc_subset_Ioo w.pos w.bound z.2.2.property)
  have hclosed : IsClosed (w.admissible ρ) := (isClosed_eq hc hu).inter
    ((isClosed_le continuous_const hx).inter (isClosed_le hx (hu.add continuous_const)))
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

variable {w} {ρ : ℝ}

namespace Point

def s (z : w.Point ρ) : ℝ := z.val.1
def l (z : w.Point ρ) : ℝ := z.val.2.1
def t (z : w.Point ρ) : ℝ := z.val.2.2
def x (z : w.Point ρ) : ℝ := realX (scaled p z.l) z.t

theorem center (z : w.Point ρ) : realX (scaled p z.l) (z.s^2) = fraction z.s := z.property.1
theorem range (z : w.Point ρ) : z.x ∈ Icc 0 (fraction z.s + ρ) := z.property.2
theorem smem (z : w.Point ρ) : z.s ∈ Icc ell saddleRoot := z.val.1.property
theorem lmem (z : w.Point ρ) : z.l ∈ Icc (0 : ℝ) 1 := z.val.2.1.property
theorem tmem (z : w.Point ρ) : z.t ∈ Icc w.lo w.hi := z.val.2.2.property
theorem spos (z : w.Point ρ) : 0 < z.s := by linarith [z.smem.1, ell_bounds.1]
theorem tpos (z : w.Point ρ) : 0 < z.t := w.pos.trans_le z.tmem.1
theorem tlt (z : w.Point ρ) : z.t < 1 := z.tmem.2.trans_lt w.bound

theorem cs : Continuous (s : w.Point ρ → ℝ) := by unfold s; fun_prop
theorem cl : Continuous (l : w.Point ρ → ℝ) := by unfold l; fun_prop
theorem ct : Continuous (t : w.Point ρ → ℝ) := by unfold t; fun_prop
theorem cu : Continuous (fun z : w.Point ρ => fraction z.s) := continuous_fraction cs spos

theorem control (z : w.Point ρ) (hρ : ρ ≤ w.width) :
    InverseControl (scaled p z.l) z.s w.lo w.hi ρ w.K :=
  (w.inverse z.s z.smem z.l z.lmem z.center).shrink hρ

theorem bounds (z : w.Point ρ) (hρ : ρ ≤ w.width) :
    InverseBounds z.s w.lo w.hi w.K z.t z.x :=
  (z.control hρ).bounds _ z.tmem _ z.range rfl

end Point
end Window
end Copositive.Paper10.Contour
