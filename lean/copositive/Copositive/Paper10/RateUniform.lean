import Copositive.Paper10.Rate

/-!
# Uniform prefactors and the remote tail

All angular parameters can be included in one compact type. A possible
contact of the contour weight with its upper bound occurs only at the
critical probability. The binomial penalty is then strict.
-/

noncomputable section

namespace Copositive.Paper10.Rate

open Real Local Set

variable {m n i : ℕ} {t r D E x u K κ a B : ℝ}

/-- a is the leading prefactor with 1/√m removed. -/
def saddleAmplitude (m i : ℕ) (t D W a : ℝ) :=
  core m i t D W * (a / √m)

/-- The lower estimate for a weighted amplitude loses only a quadratic
polynomial, even after restoring the Gaussian prefactor. -/
theorem amplitude_bounds (hlen : n = 6*m) (hm : 1 ≤ m) (hi : i ≤ n) (he : (n : ℝ) * x = i)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (ht : 0 < t) (hr : 0 < r) (hD : 0 < D) (hE : 0 < E)
    (hmin : phase x t D ≤ phase x r E) (hweight : weight r E ≤ weight t D)
    (hκ : 0 < κ) (hv : κ ≤ density t * (1 - density t)) (hclose : |x - density t| ≤ K * |x-u|)
    (ha : 0 < a) (hlo : 1 ≤ B * a) (hhi : a ≤ B) :
    volume n i * saddleAmplitude m i t D (weight r E) a ≤ B ∧
    exp (n * (-(K^2 / κ * (x-u)^2))) ≤
      (2 * B * (n : ℝ)^2) * (volume n i * saddleAmplitude m i t D (weight r E) a) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  have hn := hm'.trans hmn
  have hs : 1 ≤ √m := Real.one_le_sqrt.mpr hm'
  have hs' : √m ≤ n := by
    refine le_trans ?_ hmn
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hb : 1 ≤ (B * n) * (a / √m) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < √m), one_mul, mul_right_comm B]
    exact hs'.trans (le_mul_of_one_le_left (by positivity) hlo)
  unfold saddleAmplitude
  rw [← mul_assoc]
  constructor
  · refine (mul_le_of_le_one_left (by positivity) (core_upper hlen hi he ht hr hD hE hmin)).trans ?_
    exact (div_le_self ha.le hs).trans hhi
  refine (core_lower hlen hi he hx hx' ht (weight_pos hr hE) hweight hκ hv hclose).trans ?_
  have hc := core_pos m i ht hD (weight_pos hr hE)
  have hv' : 0 ≤ volume n i * core m i t D (weight r E) := by unfold volume; positivity
  calc
    _ ≤ (2 * (n : ℝ) * (B * n * (a / √m))) * (volume n i * core m i t D (weight r E)) := by
      exact mul_le_mul_of_nonneg_right ((show (n : ℝ) + 1 ≤ 2 * n by linarith).trans
        (le_mul_of_one_le_right (by positivity) hb)) hv'
    _ = _ := by ring

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]

/-- A continuous positive coefficient on a compact parameter family has
a two-sided multiplicative bound, independent of n. -/
theorem uniform_prefactor {a : ι → ℝ} (ha : Continuous a) (hp : ∀ z, 0 < a z) :
    ∃ B : ℝ, 0 < B ∧ ∀ z, 1 ≤ B * a z ∧ a z ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image ha.continuousOn
  have hi : Continuous (fun z => (a z)⁻¹) := ha.inv₀ (fun z => (hp z).ne')
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hi.continuousOn
  refine ⟨max 1 (max B C), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z => ?_⟩
  have hb : a z ≤ B := hB (mem_image_of_mem _ (mem_univ z))
  have hc : (a z)⁻¹ ≤ C := hC (mem_image_of_mem _ (mem_univ z))
  refine ⟨?_, hb.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  rw [← div_le_iff₀ (hp z), one_div]
  exact hc.trans ((le_max_right _ _).trans (le_max_right _ _))

theorem continuous_density : Continuous density := by
  unfold density
  exact (continuous_const.mul continuous_sqrt).div
    (continuous_const.add (continuous_const.mul continuous_sqrt)) (fun t => by positivity)

/-- A compact family of strictly positive radii gives a common lower bound
on the Bernoulli variance. -/
theorem uniform_variance {t : ι → ℝ} (ht : Continuous t) (hp : ∀ z, 0 < t z) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ z, κ ≤ density (t z) * (1 - density (t z)) := by
  have hd := continuous_density.comp ht
  have hvar : Continuous (fun z => density (t z) * (1 - density (t z))) :=
    hd.mul (continuous_const.sub hd)
  obtain ⟨B, hB, hb⟩ := uniform_prefactor hvar
    (fun z => mul_pos (density_pos (hp z)) (sub_pos.mpr (density_lt_one _)))
  refine ⟨1/B, by positivity, fun z => ?_⟩
  rw [div_le_iff₀' hB]
  exact (hb z).1

/-- Here z can include both the contour angle and the family parameter.
Strict weight loss away from contact and the binomial penalty at contact
jointly give one exponential rate for all remaining layers. -/
theorem uniform_tail {t D W u : ι → ℝ} {ρ : ℝ}
    (ht : Continuous t) (hD : Continuous D) (hW : Continuous W) (hu : Continuous u)
    (htp : ∀ z, 0 < t z) (hDp : ∀ z, 0 < D z) (hWp : ∀ z, 0 < W z)
    (hbound : ∀ z, weight (t z) (D z) ≤ W z)
    (hcontact : ∀ z, weight (t z) (D z) = W z → density (t z) = u z)
    (hρ : 0 < ρ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ z, ∀ n m i : ℕ, n = 6*m → i ≤ n →
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (n : ℝ) * x = i → u z + ρ ≤ x →
        volume n i * core m i (t z) (D z) (W z) ≤ exp (n * (-σ)) := by
  cases isEmpty_or_nonempty ι with
  | inl hempty => exact ⟨1, one_pos, isEmptyElim⟩
  | inr inhabited =>
    let ratio (z : ι) := weight (t z) (D z) / W z
    let loss (z : ι) := max 0 (u z + ρ - density (t z))
    let g (z : ι) := log (ratio z) / 6 - (loss z)^2
    have hpos (z : ι) : 0 < ratio z := div_pos (weight_pos (htp z) (hDp z)) (hWp z)
    have hratio : Continuous ratio := by
      unfold ratio weight
      exact ((hD.mul ((continuous_const.add (continuous_const.mul ht.sqrt)).pow 6)).div ht
        (fun z => (htp z).ne')).div hW (fun z => (hWp z).ne')
    have hloss : Continuous loss :=
      continuous_const.max ((hu.add continuous_const).sub (continuous_density.comp ht))
    have hg : Continuous g :=
      ((hratio.log (fun z => (hpos z).ne')).div_const _).sub (hloss.pow 2)
    have hneg (z : ι) : g z < 0 := by
      rcases (hbound z).lt_or_eq with hs | he
      · have hlog := log_neg (hpos z) ((div_lt_one (hWp z)).mpr hs)
        unfold g
        linarith only [hlog, sq_nonneg (loss z)]
      · have hzero : ratio z = 1 := by
          unfold ratio
          rw [he, div_self (hWp z).ne']
        have hl : loss z = ρ := by
          unfold loss
          rw [hcontact z he, add_sub_cancel_left, max_eq_right hρ.le]
        unfold g
        rw [hzero, hl, log_one]
        linarith only [sq_pos_of_pos hρ]
    obtain ⟨z₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hg.continuousOn
    refine ⟨-g z₀, neg_pos.mpr (hneg z₀), ?_⟩
    intro z n m i hlen hi x hx hx' he hfar
    refine (core_tail hlen hi he hx hx' (htp z) (hDp z) (hWp z)).trans ?_
    rw [exp_le_exp, neg_neg]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hl : loss z ≤ |x - density (t z)| :=
      max_le (abs_nonneg _) ((sub_le_sub hfar le_rfl).trans (le_abs_self _))
    have hs := pow_le_pow_left₀ (le_max_left _ _) hl 2
    rw [sq_abs] at hs
    exact (sub_le_sub le_rfl hs).trans (hmax (mem_univ z))

/-- Pass from a bound on the inverse saddle map to the distance from
the binomial mode. Here a can be the square root of the smallest critical
radius, even when the moving saddle t lies just below that radius. -/
theorem density_close (ha : 0 < a) (ht : 0 < t) (hr : a ≤ √r)
    (h : |t-r| ≤ K * |x - density r|) :
    |x - density t| ≤ (1 + 3 * K / a) * |x - density r| := by
  have hr' := sqrt_pos.mp (ha.trans_le hr)
  let den := (√r + √t) * ((1 + 3 * √r) * (1 + 3 * √t))
  have hden : a ≤ den := by
    have h₁ : 1 ≤ 1 + 3 * √r := by linarith only [sqrt_nonneg r]
    have h₂ : 1 ≤ 1 + 3 * √t := by linarith only [sqrt_nonneg t]
    exact hr.trans ((le_add_of_nonneg_right (sqrt_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h₁ h₂)))
  have hid : density r - density t = 3 * (r - t) / den := by
    unfold density den
    field_simp
    linear_combination Real.sq_sqrt hr'.le - Real.sq_sqrt ht.le
  refine (abs_sub_le x (density r) (density t)).trans ?_
  rw [add_mul, one_mul, hid, abs_div, abs_mul, abs_of_pos (ha.trans_le hden),
    abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_sub_comm r t, div_mul_eq_mul_div]
  apply add_le_add_right
  refine (div_le_div_of_nonneg_left (by positivity) ha hden).trans ?_
  rw [mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) ha.le

end Copositive.Paper10.Rate
