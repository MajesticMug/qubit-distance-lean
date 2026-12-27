import Copositive.Paper10.RateUniform
import Copositive.Paper10.SaddleCoefficient
import Copositive.Paper10.Deformation

/-!
# The normalized coefficient scale

This links the common factor of the shifted contour integrals directly
to the weighted scalar bounds. No asymptotic estimate of factorials is
needed. Both polynomial losses use the same constant and degree two.
-/

noncomputable section

namespace Copositive.Paper10.Rate

open Real Local

variable {ι : Type*} [TopologicalSpace ι] {C : SaddleContour ι} {F E : ι → ℂ → ℂ}
  {a x r D : ι → ℝ}

/-- The part of the Gaussian scale depending only on the saddle parameter. -/
def gaussianFactor (C : SaddleContour ι) (a : ι → ℝ) (z : ι) : ℝ :=
  C.rayAmplitude z / √(C.t z) / (2 * π * √(a z / π))

theorem scale_eq (C : SaddleContour ι) (F : ι → ℂ → ℂ) (a : ι → ℝ) (z : ι)
    (m i : ℕ) (W : ℝ) :
    C.scale F a m i z / W^m =
      saddleAmplitude m i (C.t z) (C.rayFactor F z) W (gaussianFactor C a z) := by
  unfold SaddleContour.scale SaddleContour.prefactor saddleAmplitude core gaussianFactor
  rw [div_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem gaussianFactor_pos (hG : C.Generating F E) (ha : ∀ z, 0 < a z) (z : ι) :
    0 < gaussianFactor C a z := by
  have ht := C.pos z
  have hp := hG.amplitude_pos z
  have ha' := ha z
  unfold gaussianFactor
  positivity

theorem continuous_gaussianFactor (hG : C.Generating F E)
    (ha : Continuous a) (ha' : ∀ z, 0 < a z) : Continuous (gaussianFactor C a) := by
  have hc : Continuous C.rayAmplitude :=
    ((continuous_const.add (continuous_const.mul C.ht)).pow 2).div
      ((continuous_const.sub C.ht).pow 2) (fun z => pow_ne_zero _ (sub_pos.mpr (hG.lt_one z)).ne')
  exact (hc.div C.ht.sqrt (fun z => (sqrt_pos.mpr (C.pos z)).ne')).div
    (continuous_const.mul (ha.div_const π).sqrt)
    (fun z => (mul_pos (by positivity : 0 < 2 * π) (sqrt_pos.mpr (div_pos (ha' z) pi_pos))).ne')

variable [CompactSpace ι]

/-- The lower and upper constants have the order required for scalar tests.
B may be enlarged after choosing a finite set of monomials. -/
theorem uniform_scale (hG : C.Generating F E) (ha : Continuous a) (ha' : ∀ z, 0 < a z)
    (hr : ∀ z, 0 < r z) (hD : ∀ z, 0 < D z)
    (hmin : ∀ z, phase (x z) (C.t z) (C.rayFactor F z) ≤ phase (x z) (r z) (D z))
    (hweight : ∀ z, weight (r z) (D z) ≤ weight (C.t z) (C.rayFactor F z))
    {K : ℝ} (hK : 0 < K)
    (hclose : ∀ z, |x z - density (C.t z)| ≤ K * |x z - density (r z)|) :
    ∃ c B₀ : ℝ, 0 < c ∧ 0 < B₀ ∧ ∀ B : ℝ, B₀ ≤ B → ∀ z, ∀ n m i : ℕ,
      n = 6*m → 1 ≤ m → i ≤ n → (n : ℝ) * x z = i →
      let A := C.scale F a m i z / weight (r z) (D z)^m
      0 < A ∧ volume n i * A ≤ B * (n : ℝ)^2 ∧
        exp (n * (-(c * (x z - density (r z))^2))) ≤ B * (n : ℝ)^2 * (volume n i * A) := by
  obtain ⟨κ, hκ, hv⟩ := uniform_variance C.ht C.pos
  obtain ⟨b, hb, hfactor⟩ := uniform_prefactor (continuous_gaussianFactor hG ha ha')
    (gaussianFactor_pos hG ha')
  refine ⟨K^2 / κ, 2*b, by positivity, by positivity, ?_⟩
  intro B hB z n m i hlen hm hi he
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn' := zero_lt_one.trans_le hn
  have hfrac : x z = (i : ℝ) / n := (eq_div_iff hn'.ne').mpr ((mul_comm _ _).trans he)
  have hx : 0 ≤ x z := by rw [hfrac]; positivity
  have hx' : x z ≤ 1 := by
    rw [hfrac]
    exact div_le_one_of_le₀ (by exact_mod_cast hi) hn'.le
  have hfact := gaussianFactor_pos hG ha' z
  have hW := weight_pos (hr z) (hD z)
  have hp : 0 < C.rayFactor F z := exp_pos _
  have hcore := core_pos m i (C.pos z) hp hW
  obtain ⟨hupper, hlower⟩ := amplitude_bounds hlen hm hi he hx hx' (C.pos z)
    (hr z) hp (hD z) (hmin z) (hweight z) hκ (hv z) (hclose z)
    hfact (hfactor z).1 (hfactor z).2
  dsimp only
  rw [scale_eq]
  have hpos : 0 < saddleAmplitude m i (C.t z) (C.rayFactor F z) (weight (r z) (D z))
      (gaussianFactor C a z) := by unfold saddleAmplitude; positivity
  refine ⟨hpos, hupper.trans ?_, hlower.trans ?_⟩
  · exact le_trans (by linarith only [hb, hB] : b ≤ B)
      (le_mul_of_one_le_right (by linarith only [hb, hB]) (one_le_pow₀ hn))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (sq_nonneg _))
      (mul_nonneg (by unfold volume; positivity) hpos.le)

/-- The normalizer used by the analytic angular comparisons is precisely
the logarithm of the weight in the binomial factorization. -/
theorem weight_eq_exp_logW (P : ℂ → ℂ) (l : ℝ) {z : ℂ} (hz : z ≠ 0) :
    weight ‖z‖ (exp (Contour.potential P l z).re) = exp (Contour.logW P l z) := by
  have h : (0 : ℝ) < 1 + 3 * √‖z‖ := by positivity
  rw [Contour.logW, exp_sub, exp_add, exp_log (norm_pos_iff.mpr hz)]
  have h6 : exp (6 * log (1 + 3 * √‖z‖)) = (1 + 3 * √‖z‖)^6 := by
    simpa only [Nat.cast_ofNat, exp_log h] using exp_nat_mul (log (1 + 3 * √‖z‖)) 6
  rw [h6]
  rfl

end Copositive.Paper10.Rate
