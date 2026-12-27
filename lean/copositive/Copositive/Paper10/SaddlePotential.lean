import Copositive.Paper10.SaddleCoefficient
import Copositive.Paper10.SaddleCollar
import Copositive.Paper10.ContourLog

/-!
# The exponential deformation as a stationary family

The derivative of the potential is expressed using the scalar saddle
function X. The real and complex derivatives agree on the positive ray.
Affineness in the deformation parameter makes continuity of the second
derivative a consequence of complex analyticity at just two endpoints.
-/

noncomputable section

namespace Copositive.Paper10.SaddleContour
open Filter Topology Set Contour
open scoped Real ComplexConjugate

variable {P p : ℂ → ℂ} {t : ℝ} {z : ℂ}

private theorem analytic_X (hp : Differentiable ℂ p) (h0 : z ≠ 0) (h1 : z ≠ 1) :
    AnalyticAt ℂ (X p) z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [eventually_ne_nhds h0, eventually_ne_nhds h1] with w hw hw'
  exact X_differentiable hp hw hw'

private theorem scalar_X (hr : ∀ z, conj (p z) = p (conj z)) (t : ℝ) :
    (realX p t : ℂ) = X p t := Complex.conj_eq_iff_re.mp (by simp [X_conj hr])

private theorem scalar_deriv (hp : Differentiable ℂ p) (hr : ∀ z, conj (p z) = p (conj z))
    (h0 : (t : ℂ) ≠ 0) (h1 : (t : ℂ) ≠ 1) :
    ((_root_.deriv (realX p) t : ℝ) : ℂ) = _root_.deriv (X p) (t : ℂ) := by
  have hd := (X_differentiable hp h0 h1).hasDerivAt
  have he : HasDerivAt (realX p) (_root_.deriv (X p) (t : ℂ)).re t := hd.real_of_complex
  rw [he.deriv]
  apply HasDerivAt.unique _ hd.comp_ofReal
  simpa only [scalar_X hr] using he.ofReal_comp

private theorem scaled_conj (hr : ∀ z, conj (p z) = p (conj z)) (l : ℝ) :
    ∀ z, conj (scaled p l z) = scaled p l (conj z) := by simp [scaled, hr]

private theorem scaled_diff (hp : Differentiable ℂ p) (l : ℝ) :
    Differentiable ℂ (scaled p l) := differentiable_const _ |>.mul hp

def potentialD (p : ℂ → ℂ) (l : ℝ) (z : ℂ) :=
  (1 - 3 * X (scaled p l) z) / z

def potentialDD (p : ℂ → ℂ) (l : ℝ) (z : ℂ) :=
  (-3 * _root_.deriv (X (scaled p l)) z * z - (1 - 3 * X (scaled p l) z)) / z ^ 2

private theorem derivative_D (hp : Differentiable ℂ p) (l : ℝ) (h0 : z ≠ 0) (h1 : z ≠ 1) :
    HasDerivAt (potentialD p l) (potentialDD p l z) z := by
  have hX := (X_differentiable (scaled_diff hp l) h0 h1).hasDerivAt
  convert! (((hX.const_mul 3).const_sub 1).div (hasDerivAt_id' z) h0) using 1
  unfold potentialDD
  ring

private theorem derivative_affine (hp : Differentiable ℂ p) (l : ℝ) (h0 : z ≠ 0) (h1 : z ≠ 1) :
    _root_.deriv (X (scaled p l)) z =
      (1 - (l : ℂ)) * _root_.deriv (X (fun _ => 0)) z + l * _root_.deriv (X p) z := by
  have hbase := (X_differentiable (p := fun _ => 0) (differentiable_const _) h0 h1).hasDerivAt
  have hfull := (X_differentiable hp h0 h1).hasDerivAt
  rw [show X (scaled p l) = _ from funext (X_affine p l)]
  exact ((hbase.const_mul (1 - (l : ℂ))).add (hfull.const_mul (l : ℂ))).deriv

variable {ι : Type*} [TopologicalSpace ι] {l : ι → ℝ} {i : ι}

theorem continuousAt_X (hp : Differentiable ℂ p) (hl : Continuous l) (h0 : z ≠ 0) (h1 : z ≠ 1) :
    ContinuousAt (fun q : ι × ℂ => X (scaled p (l q.1)) q.2) (i, z) := by
  have hc : ContinuousAt (fun r : ι × ℂ => (l r.1 : ℂ)) (i, z) :=
    (Complex.continuous_ofReal.comp (hl.comp continuous_fst)).continuousAt
  have hb := (analytic_X (p := fun _ => 0) (differentiable_const _) h0 h1).continuousAt
  have hd := (analytic_X hp h0 h1).continuousAt
  have hb' := hb.comp (x := (i, z)) (f := Prod.snd) continuousAt_snd
  have hd' := hd.comp (x := (i, z)) (f := Prod.snd) continuousAt_snd
  apply (((continuousAt_const (y := (1 : ℂ))).sub hc).mul hb' |>.add (hc.mul hd')).congr
  exact Eventually.of_forall fun q => (X_affine p (l q.1) q.2).symm

theorem continuousAt_deriv_X (hp : Differentiable ℂ p) (hl : Continuous l)
    (h0 : z ≠ 0) (h1 : z ≠ 1) :
    ContinuousAt (fun q : ι × ℂ => _root_.deriv (X (scaled p (l q.1))) q.2) (i, z) := by
  have hc : ContinuousAt (fun r : ι × ℂ => (l r.1 : ℂ)) (i, z) :=
    (Complex.continuous_ofReal.comp (hl.comp continuous_fst)).continuousAt
  have hb := (analytic_X (p := fun _ => 0) (differentiable_const _) h0 h1).deriv.continuousAt
  have hd := (analytic_X hp h0 h1).deriv.continuousAt
  have hb' := hb.comp (x := (i, z)) (f := Prod.snd) continuousAt_snd
  have hd' := hd.comp (x := (i, z)) (f := Prod.snd) continuousAt_snd
  have he := (((continuousAt_const (y := (1 : ℂ))).sub hc).mul hb').add (hc.mul hd')
  apply he.congr
  have hs : Tendsto Prod.snd (𝓝 (i, z)) (𝓝 z) := continuous_snd.tendsto _
  filter_upwards [hs.eventually (eventually_ne_nhds h0), hs.eventually (eventually_ne_nhds h1)]
    with q hq hq'
  exact (derivative_affine hp (l q.1) hq hq').symm

variable {C : SaddleContour ι}

def curvature (C : SaddleContour ι) (p : ℂ → ℂ) (l : ι → ℝ) (i : ι) :=
  -3 * C.t i * _root_.deriv (realX (scaled p (l i))) (C.t i) / 2

private theorem disk (C : SaddleContour ι) (ht : ∀ i, C.t i < 1) (hb : ∀ θ, C.b θ < 1)
    (i : ι) (θ : ℝ) : ‖C.zeta i θ‖ < 1 := by
  rw [C.norm_zeta]
  exact max_lt (ht _) ((sub_le_self _ (le_max_right _ 0)).trans_lt (hb _))

theorem generating_potential (hP : ∀ z, HasDerivAt P (p z) z)
    (hr : ∀ z, conj (P z) = P (conj z)) (ht : ∀ i, C.t i < 1)
    (hb : ∀ θ, C.b θ < 1) (hend : C.b π = C.b (-π)) (l : ι → ℝ) :
    C.Generating (fun i => potential P (l i)) (fun i => Residue.expFactor (l i) P) := by
  refine ⟨ht, hb, hend, fun i => Residue.expFactor_entire _ (fun z => (hP z).differentiableAt),
    ?_, ?_⟩
  · intro i
    have hlog : Complex.log (1 - (C.t i : ℂ)) = Real.log (1 - C.t i) := by
      rw [Complex.ofReal_log (sub_nonneg.mpr (ht i).le), Complex.ofReal_sub, Complex.ofReal_one]
    apply Complex.conj_eq_iff_re.mp
    simp [potential, hlog, hr, u, residueV, map_ofNat]
  · intro i θ
    have hne : C.zeta i θ ≠ 1 := by
      intro he
      have hd := C.disk ht hb i θ
      rw [he, norm_one] at hd
      exact lt_irrefl _ hd
    exact (exp_potential P (l i) hne).symm

theorem potential_on_contour (hP : ∀ z, HasDerivAt P (p z) z) (hl : Continuous l)
    (ht : ∀ i, C.t i < 1) (hb : ∀ θ, C.b θ < 1) :
    Continuous (fun r : ι × ℝ => potential P (l r.1) (C.zeta r.1 r.2)) := by
  have he (a : ℝ) (z : ℂ) : potential P a z =
      (1 - (a : ℂ)) * potential P 0 z + a * potential P 1 z := by
    simp [potential]
    ring
  simp_rw [he (l _)]
  apply continuous_iff_continuousAt.mpr
  intro r
  have h0 : C.zeta r.1 r.2 ≠ 0 :=
    norm_pos_iff.mp (by rw [C.norm_zeta]; exact C.pos_radius _ _)
  have hz := C.continuous_zeta.continuousAt (x := r)
  have hpot (a : ℝ) : ContinuousAt (fun y : ι × ℝ => potential P a (C.zeta y.1 y.2)) r :=
    (potential_hasDerivAt hP a h0 (C.disk ht hb _ _)).continuousAt.comp
      (x := r) (f := fun y : ι × ℝ => C.zeta y.1 y.2) hz
  have hl' := (Complex.continuous_ofReal.comp (hl.comp continuous_fst)).continuousAt (x := r)
  exact ((continuousAt_const.sub hl').mul (hpot 0)).add (hl'.mul (hpot 1))

theorem continuous_realX (hp : Differentiable ℂ p) (hl : Continuous l) (ht : ∀ i, C.t i < 1) :
    Continuous (fun i => realX (scaled p (l i)) (C.t i)) := by
  apply continuous_iff_continuousAt.mpr
  intro i
  have h0 : (C.t i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (C.pos i).ne'
  have h1 : (C.t i : ℂ) ≠ 1 := by exact_mod_cast (ht i).ne
  have hX := (continuousAt_X (i := i) hp hl h0 h1).comp (x := i)
    (f := fun j => (j, (C.t j : ℂ))) (continuous_id.prodMk (Complex.continuous_ofReal.comp C.ht)).continuousAt
  exact Complex.continuous_re.continuousAt.comp hX

theorem continuous_curvature (hp : Differentiable ℂ p) (hl : Continuous l) (ht : ∀ i, C.t i < 1) :
    Continuous (C.curvature p l) := by
  have he (i : ι) : _root_.deriv (realX (scaled p (l i))) (C.t i) =
      (_root_.deriv (X (scaled p (l i))) (C.t i : ℂ)).re := by
    have h0 : (C.t i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (C.pos i).ne'
    have h1 : (C.t i : ℂ) ≠ 1 := by exact_mod_cast (ht i).ne
    exact (X_differentiable (scaled_diff hp (l i)) h0 h1).hasDerivAt.real_of_complex.deriv
  have hd : Continuous (fun i => _root_.deriv (realX (scaled p (l i))) (C.t i)) := by
    simp_rw [he]
    apply continuous_iff_continuousAt.mpr
    intro i
    have h0 : (C.t i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (C.pos i).ne'
    have h1 : (C.t i : ℂ) ≠ 1 := by exact_mod_cast (ht i).ne
    have hX := (continuousAt_deriv_X (i := i) hp hl h0 h1).comp (x := i)
      (f := fun j => (j, (C.t j : ℂ))) (continuous_id.prodMk (Complex.continuous_ofReal.comp C.ht)).continuousAt
    exact Complex.continuous_re.continuousAt.comp hX
  exact ((continuous_const.mul C.ht).mul hd).div_const _

/-- The scalar stationary equation and derivative sign suffice for all local hypotheses. -/
theorem stationary_potential {x : ι → ℝ} (hP : ∀ z, HasDerivAt P (p z) z)
    (hp : Differentiable ℂ p) (hr : ∀ z, conj (p z) = p (conj z))
    (hl : Continuous l) (ht : ∀ i, C.t i < 1) (hb : ∀ θ, C.b θ < 1)
    (hx : ∀ i, realX (scaled p (l i)) (C.t i) = x i)
    (hd : ∀ i, _root_.deriv (realX (scaled p (l i))) (C.t i) < 0) :
    C.Stationary (fun i => potential P (l i)) (fun i => potentialD p (l i))
      (fun i => potentialDD p (l i)) x (C.curvature p l) := by
  have h0 (i : ι) : (C.t i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (C.pos i).ne'
  have h1 (i : ι) : (C.t i : ℂ) ≠ 1 := by exact_mod_cast (ht i).ne
  have hc : Continuous x := (continuous_realX hp hl ht).congr hx
  refine ⟨hc, continuous_curvature hp hl ht, ?_, potential_on_contour hP hl ht hb, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact div_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) (C.pos i)) (hd i))
      (by norm_num)
  · intro i
    have hs : Tendsto Prod.snd (𝓝 (i, (C.t i : ℂ))) (𝓝 (C.t i : ℂ)) := continuous_snd.tendsto _
    have hu : ‖(C.t i : ℂ)‖ < 1 := by simpa [abs_of_pos (C.pos i)] using ht i
    filter_upwards [hs.eventually (eventually_ne_nhds (h0 i)), hs.eventually (eventually_ne_nhds (h1 i)),
      hs.norm.eventually (gt_mem_nhds hu)] with q hq hq' hu'
    exact ⟨potential_hasDerivAt hP (l q.1) hq hu', derivative_D hp (l q.1) hq hq'⟩
  · intro i
    have hz := continuousAt_X (i := i) hp hl (h0 i) (h1 i)
    exact (continuousAt_const.sub (continuousAt_const.mul hz)).div continuousAt_snd (h0 i)
  · intro i
    have hz := continuousAt_X (i := i) hp hl (h0 i) (h1 i)
    have hz' := continuousAt_deriv_X (i := i) hp hl (h0 i) (h1 i)
    exact (((continuousAt_const.mul hz').mul continuousAt_snd).sub
      (continuousAt_const.sub (continuousAt_const.mul hz))).div (continuousAt_snd.pow 2)
        (pow_ne_zero _ (h0 i))
  · intro i
    rw [potentialD, div_mul_cancel₀ _ (h0 i), ← hx, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_one, Complex.ofReal_ofNat, scalar_X (scaled_conj hr _)]
  · intro i
    rw [potentialDD, potentialD, curvature]
    push_cast
    rw [scalar_deriv (scaled_diff hp _) (scaled_conj hr _) (h0 i) (h1 i)]
    field_simp [h0 i]
    ring

end Copositive.Paper10.SaddleContour
