import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The quadratic term at the positive real saddle

The index can include the contour, its positive radius and a bounded shift.
The coefficient `a` is half the positive curvature. The local hypotheses
allow a piecewise smooth contour with moving breakpoints.
-/

noncomputable section

namespace Copositive.Paper10
open Filter Topology Real Set

variable {ι : Type*} {a : ι → ℝ} {Z A : ι → ℝ → ℂ}

/-- A common neighborhood works for every index. -/
def UniformQuadratic (a : ι → ℝ) (Z : ι → ℝ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ θ : ℝ in 𝓝 0, ∀ i,
    ‖Z i θ - (1 + ((-a i * θ ^ 2 : ℝ) : ℂ))‖ ≤ ε * θ ^ 2

/-- Local expansion, away-from-zero gap, and amplitude estimates used by the saddle integral. -/
structure SaddleFamily (a : ι → ℝ) (Z A : ι → ℝ → ℂ) : Prop where
  measurable_phase : ∀ i, Measurable (Z i)
  measurable_amplitude : ∀ i, Measurable (A i)
  curvature : ∃ l u : ℝ, 0 < l ∧ ∀ i, l ≤ a i ∧ a i ≤ u
  expansion : UniformQuadratic a Z
  gap : ∀ r : ℝ, 0 < r → ∃ η : ℝ, 0 < η ∧ ∀ i θ, r ≤ |θ| → |θ| ≤ π →
    ‖Z i θ‖ ≤ exp (-η)
  bounded : ∃ B : ℝ, 0 < B ∧ ∀ i θ, |θ| ≤ π → ‖A i θ‖ ≤ B
  at_zero : ∀ ε : ℝ, 0 < ε → ∀ᶠ θ : ℝ in 𝓝 0, ∀ i, ‖A i θ - A i 0‖ ≤ ε

private theorem small_sq (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ θ : ℝ in 𝓝 0, b * θ ^ 2 ≤ ε := by
  have h : ContinuousAt (fun θ : ℝ => b * θ ^ 2) 0 := by fun_prop
  exact h.eventually (ge_mem_nhds (by simpa using hε))

private theorem triangle (x y z : ℂ) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

/-- The log phase may be chosen locally. No branch away from the saddle is needed. -/
theorem uniformQuadratic_of_log {f : ι → ℝ → ℂ} {u : ℝ}
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ u)
    (heq : ∀ᶠ θ : ℝ in 𝓝 0, ∀ i, Z i θ = Complex.exp (f i θ))
    (hlog : ∀ ε : ℝ, 0 < ε → ∀ᶠ θ : ℝ in 𝓝 0, ∀ i,
      ‖f i θ - ((-a i * θ ^ 2 : ℝ) : ℂ)‖ ≤ ε * θ ^ 2) :
    UniformQuadratic a Z := by
  intro ε hε
  have hhalf := half_pos hε
  filter_upwards [heq, hlog 1 one_pos, hlog (ε / 2) hhalf, small_sq (1 + u) one_pos,
    small_sq ((1 + u) ^ 2) hhalf] with θ hZ hone hsmall hunit hsq
  intro i
  let y : ℂ := ((-a i * θ ^ 2 : ℝ) : ℂ)
  have hy : ‖y‖ ≤ u * θ ^ 2 := by
    have hi := (ha i).1
    dsimp [y]
    rw [Complex.norm_real, Real.norm_eq_abs, neg_mul, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (ha i).2 (sq_nonneg θ)
  have hf : ‖f i θ‖ ≤ (1 + u) * θ ^ 2 := by
    simpa only [sub_zero, add_mul] using
      (triangle (f i θ) y 0).trans (add_le_add (hone i) (by simpa using hy : ‖y - 0‖ ≤ u * θ ^ 2))
  rw [hZ]
  refine (triangle _ (1 + f i θ) _).trans ?_
  rw [← sub_sub, add_sub_add_left_eq_sub]
  refine (add_le_add (Complex.norm_exp_sub_one_sub_id_le (hf.trans hunit)) (hsmall i)).trans ?_
  calc
    _ ≤ ((1 + u) * θ ^ 2) ^ 2 + ε / 2 * θ ^ 2 := by gcongr
    _ = ((1 + u) ^ 2 * θ ^ 2) * θ ^ 2 + ε / 2 * θ ^ 2 := by ring
    _ ≤ ε / 2 * θ ^ 2 + ε / 2 * θ ^ 2 := by gcongr
    _ = ε * θ ^ 2 := by ring

private theorem gaussian_expansion {u : ℝ} (ha : ∀ i, 0 ≤ a i ∧ a i ≤ u) :
    UniformQuadratic a (fun i θ => (exp (-a i * θ ^ 2) : ℂ)) := by
  apply uniformQuadratic_of_log (f := fun i θ => ((-a i * θ ^ 2 : ℝ) : ℂ)) ha
  · exact Eventually.of_forall fun _ _ => Complex.ofReal_exp _
  · intro ε hε
    filter_upwards with θ i
    simp only [sub_self, norm_zero]
    positivity

theorem SaddleFamily.gaussian_approx (h : SaddleFamily a Z A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ θ : ℝ in 𝓝 0, ∀ i, ‖Z i θ - (exp (-a i * θ ^ 2) : ℂ)‖ ≤ ε * θ ^ 2 := by
  obtain ⟨l, u, hl, ha⟩ := h.curvature
  have hg := gaussian_expansion (a := a) (u := u) fun i => ⟨hl.le.trans (ha i).1, (ha i).2⟩
  filter_upwards [h.expansion _ (half_pos hε), hg _ (half_pos hε)] with θ hZ hG i
  refine (triangle _ (1 + ((-a i * θ ^ 2 : ℝ) : ℂ)) _).trans ?_
  rw [norm_sub_rev (1 + _)]
  exact (add_le_add (hZ i) (hG i)).trans (by linarith)

/-- The local expansion and the exterior gap supply a single Gaussian majorant. -/
theorem SaddleFamily.gaussian_bound (h : SaddleFamily a Z A) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ a i ∧ ∀ θ : ℝ, |θ| ≤ π → ‖Z i θ‖ ≤ exp (-c * θ ^ 2) := by
  obtain ⟨l, u, hl, ha⟩ := h.curvature
  obtain ⟨r, hr, near⟩ := Metric.eventually_nhds_iff.mp
    ((h.expansion _ (half_pos hl)).and (small_sq u one_pos))
  obtain ⟨η, hη, far⟩ := h.gap r hr
  let c := min (l / 2) (η / π ^ 2)
  have hc : 0 < c := by unfold c; positivity
  have hcl : c ≤ l / 2 := min_le_left _ _
  have hcπ : c * π ^ 2 ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨c, hc, fun i => ⟨by linarith [(ha i).1], ?_⟩⟩
  intro θ hθ
  rcases lt_or_ge |θ| r with hsmall | hlarge
  · obtain ⟨hZ, hunit⟩ := near (by simpa [Real.dist_eq] using hsmall : dist θ 0 < r)
    have hnonneg : 0 ≤ 1 + -a i * θ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right (ha i).2 (sq_nonneg θ)]
    let y : ℂ := 1 + ((-a i * θ ^ 2 : ℝ) : ℂ)
    have hy : ‖y‖ = 1 + -a i * θ ^ 2 := by
      rw [show y = ((1 + -a i * θ ^ 2 : ℝ) : ℂ) by simp [y], Complex.norm_real,
        Real.norm_of_nonneg hnonneg]
    have hz := triangle (Z i θ) y 0
    rw [sub_zero, sub_zero, hy] at hz
    apply le_trans _ (Real.add_one_le_exp _)
    have hcoef : c + l / 2 ≤ a i := by linarith [(ha i).1]
    linarith only [hz, show ‖Z i θ - y‖ ≤ l / 2 * θ ^ 2 from hZ i,
      mul_le_mul_of_nonneg_right hcoef (sq_nonneg θ)]
  · refine (far i θ hlarge hθ).trans (Real.exp_le_exp.mpr ?_)
    have hs : θ ^ 2 ≤ π ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg θ) hθ 2
    linarith [mul_le_mul_of_nonneg_left hs hc.le]

end Copositive.Paper10
