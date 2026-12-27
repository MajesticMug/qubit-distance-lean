import Copositive.Paper10.MultiplierProduct
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Uniform asymptotics of the exponential multiplier

Divide the logarithm of each one-site factor by inverse length. Two divided
differences remove the apparent singularity at inverse length zero. The
resulting continuous family works simultaneously at every weight fraction.
-/

noncomputable section

namespace Copositive.Paper10.Multiplier

open Complex Filter Topology Set

def site (j t : ℝ) (a : ℂ) : ℂ := 1 + (exp (j * t : ℂ) - 1) * a

/-- A logarithm divided by the inverse block length, continued to zero. -/
def exponent (j t : ℝ) (a : ℂ) : ℂ :=
  j * dslope exp 0 (j * t) * a * dslope log 1 (site j t a)

theorem exponent_zero (j : ℝ) (a : ℂ) : exponent j 0 a = j * a := by
  simp [exponent, site, dslope_same, Complex.deriv_log one_mem_slitPlane]

theorem exponent_log (j t : ℝ) (a : ℂ) : t * exponent j t a = log (site j t a) := by
  have he := sub_smul_dslope exp 0 (j * t : ℂ)
  have hl := sub_smul_dslope log 1 (site j t a)
  simp only [smul_eq_mul, sub_zero, exp_zero] at he
  simp only [smul_eq_mul, log_one, sub_zero] at hl
  rw [← hl, exponent]
  rw [show site j t a - 1 = (exp (j * t : ℂ) - 1) * a by simp [site], ← he]
  ring

variable {α : Type*} [TopologicalSpace α] {p : α} {t x : α → ℝ} {a s : α → ℂ}

private theorem site_continuous (j : ℝ) (ht : ContinuousAt t p) (ha : ContinuousAt a p) :
    ContinuousAt (fun z => site j (t z) (a z)) p := by
  unfold site
  fun_prop

theorem exponent_continuous (j : ℝ) (ht : ContinuousAt t p) (ht0 : t p = 0)
    (ha : ContinuousAt a p) : ContinuousAt (fun z => exponent j (t z) (a z)) p := by
  have he : ContinuousAt (dslope exp 0) (j * t p) := by
    simp only [ht0, ofReal_zero, mul_zero]
    exact continuousAt_dslope_same.mpr (differentiable_exp _)
  have hl : ContinuousAt (dslope log 1) (site j (t p) (a p)) := by
    rw [ht0, show site j 0 (a p) = 1 by simp [site]]
    exact continuousAt_dslope_same.mpr (hasDerivAt_log one_mem_slitPlane).differentiableAt
  exact ((continuousAt_const.mul (he.comp (f := fun z => (j * t z : ℂ)) (show ContinuousAt (fun z => (j * t z : ℂ)) p by
    fun_prop))).mul ha).mul (hl.comp (f := fun z => site j (t z) (a z)) (site_continuous j ht ha))

def symbol (x : ℝ) (s : ℂ) : ℂ := x * occupied s + (1 - x : ℂ) * vacant s

theorem symbol_formula (x : ℝ) (s : ℂ) :
    symbol x s = (3 - 2 * x - (3 * (1 - x : ℂ) * s + x / s)) / 4 := by
  unfold symbol occupied vacant
  simp only [div_eq_mul_inv]
  ring

def extension (j t x : ℝ) (s : ℂ) : ℂ :=
  exp (x * exponent j t (occupied s) + (1 - x : ℂ) * exponent j t (vacant s))

theorem extension_zero (j x : ℝ) (s : ℂ) : extension j 0 x s = exp (j * symbol x s) := by
  rw [extension, exponent_zero, exponent_zero, symbol]
  congr 1
  ring

theorem extension_continuous (j : ℝ) (ht : ContinuousAt t p) (ht0 : t p = 0)
    (hx : ContinuousAt x p) (hs : ContinuousAt s p) (hs0 : s p ≠ 0) :
    ContinuousAt (fun z => extension j (t z) (x z) (s z)) p := by
  have ho : ContinuousAt (fun z => occupied (s z)) p := by unfold occupied; fun_prop
  have hv : ContinuousAt (fun z => vacant (s z)) p := by unfold vacant; fun_prop
  have hxo : ContinuousAt (fun z => (x z : ℂ)) p := by fun_prop
  exact continuous_exp.continuousAt.comp
    ((hxo.mul (exponent_continuous j ht ht0 ho)).add
      ((continuousAt_const.sub hxo).mul (exponent_continuous j ht ht0 hv)))

theorem extension_amplitude (j : ℝ) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (s : ℂ) (ho : site j (1 / n) (occupied s) ≠ 0) (hv : site j (1 / n) (vacant s) ≠ 0) :
    extension j (1 / n) (k / n) s = amplitude (Real.exp (j / n)) n k s := by
  have step (m : ℕ) (a : ℂ) (ha : site j (1 / n) a ≠ 0) :
      exp (((m : ℝ) / n : ℝ) * exponent j (1 / n) a) =
        (1 + ((Real.exp (j / n) : ℂ) - 1) * a) ^ m := by
    rw [show (((m : ℝ) / n : ℝ) : ℂ) = m * ((1 / n : ℝ) : ℂ) by push_cast; ring,
      mul_assoc, exponent_log, exp_nat_mul, exp_log ha, site, ofReal_exp]
    push_cast
    ring_nf
  have hc : (1 - ((k / n : ℝ) : ℂ)) = ((((n - k : ℕ) : ℝ) / n : ℝ) : ℂ) := by
    rw [Nat.cast_sub hk]
    push_cast
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  rw [extension, hc, exp_add, step k _ ho, step (n - k) _ hv, amplitude]

/-- Uniform approximation on any compact set of nonzero square roots. -/
theorem amplitude_uniform (j : ℝ) {K : Set ℂ} (hK : IsCompact K) (hK0 : ∀ s ∈ K, s ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, ∀ s ∈ K,
      ‖amplitude (Real.exp (j / n)) n k s - exp (j * symbol (k / n) s)‖ < ε := by
  let P := fun (t : ℝ) (z : ℝ × ℂ) =>
    site j t (occupied z.2) ≠ 0 ∧ site j t (vacant z.2) ≠ 0 ∧
    ‖extension j t z.1 z.2 - extension j 0 z.1 z.2‖ < ε
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ K, P t z := by
    apply (isCompact_Icc.prod hK).eventually_forall_of_forall_eventually
    intro z hz
    let p := ((0 : ℝ), z)
    have hz0 : p.2.2 ≠ 0 := hK0 z.2 hz.2
    have ht : ContinuousAt (fun y : ℝ × ℝ × ℂ => y.1) p := by fun_prop
    have hx : ContinuousAt (fun y : ℝ × ℝ × ℂ => y.2.1) p := by fun_prop
    have hs : ContinuousAt (fun y : ℝ × ℝ × ℂ => y.2.2) p := by fun_prop
    have ho : ContinuousAt (fun y : ℝ × ℝ × ℂ => occupied y.2.2) p := by
      unfold occupied
      fun_prop
    have hv : ContinuousAt (fun y : ℝ × ℝ × ℂ => vacant y.2.2) p := by unfold vacant; fun_prop
    have h1 := (site_continuous j ht ho).eventually_ne (y := 0) (by simp [site, p])
    have h2 := (site_continuous j ht hv).eventually_ne (y := 0) (by simp [site, p])
    have h3 := ((extension_continuous j ht rfl hx hs hz0).sub
      (extension_continuous j continuousAt_const rfl hx hs hz0)).norm
    exact h1.and (h2.and (h3.eventually (gt_mem_nhds (by simpa [p] using hε))))
  filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually h, eventually_gt_atTop 0]
    with n hpn hn k hk s hs
  have hx : (k : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hk)⟩
  obtain ⟨ho, hv, hclose⟩ := hpn (k / n, s) ⟨hx, hs⟩
  rw [← extension_amplitude j hn hk s ho hv, ← extension_zero]
  exact hclose

theorem annulus_compact (l u : ℝ) : IsCompact {s : ℂ | l ≤ ‖s‖ ∧ ‖s‖ ≤ u} := by
  have h := (isCompact_closedBall (0 : ℂ) u).inter_left
    (isClosed_le (continuous_const (y := l)) continuous_norm)
  simpa only [Metric.closedBall, dist_zero_right, Set.ofPred_and] using h

theorem amplitude_annulus (j : ℝ) {l u ε : ℝ} (hl : 0 < l) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, ∀ s : ℂ, l ≤ ‖s‖ → ‖s‖ ≤ u →
      ‖amplitude (Real.exp (j / n)) n k s - exp (j * symbol (k / n) s)‖ < ε := by
  filter_upwards [amplitude_uniform j (annulus_compact l u)
    (fun _ hs => norm_pos_iff.mp (hl.trans_le hs.1)) hε] with n hn k hk s hs hu
  exact hn k hk s ⟨hs, hu⟩

end Copositive.Paper10.Multiplier
