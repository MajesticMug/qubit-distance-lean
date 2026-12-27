import Copositive.Paper10.ContourGeometry

/-!
# The undeformed weight on the coefficient contour

Here s is the square root of the generating-function argument. We evaluate
the weight at the undeformed saddle and compare it with the portion of the
polar contour lying beyond that saddle.
-/

noncomputable section

namespace Copositive.Paper10.Contour

open Complex

def saddleRoot : ℝ := 2 * Real.sqrt 3 / 3 - 1

def zeroWeight (s : ℂ) : ℝ := (1 + 3 * ‖s‖) ^ 6 / (‖s‖ ^ 2 * ‖1 - s ^ 2‖ ^ 2)

theorem saddleRoot_bounds : 154/1000 < saddleRoot ∧ saddleRoot < 155/1000 := by
  unfold saddleRoot
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg (3 : ℝ)]

theorem saddleRoot_eq : 3 * saddleRoot ^ 2 + 6 * saddleRoot - 1 = 0 := by
  unfold saddleRoot
  linear_combination (4/3) * Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)

theorem zeroWeight_saddle : zeroWeight saddleRoot = 432 := by
  have hr : 0 < saddleRoot := by linarith [saddleRoot_bounds.1]
  have hu : 0 < 1 - saddleRoot ^ 2 := by nlinarith [saddleRoot_bounds.2]
  unfold zeroWeight
  rw [Complex.norm_real, Real.norm_of_nonneg hr.le,
    ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_of_nonneg hu.le]
  rw [div_eq_iff (by positivity)]
  linear_combination
    (99 * saddleRoot ^ 4 + 288 * saddleRoot ^ 3 + 150 * saddleRoot ^ 2 - 24 * saddleRoot - 1) *
      saddleRoot_eq

private theorem poly_pos {r : ℝ} (hl : 154/1000 ≤ r) (hr : r ≤ 22/100) :
    0 < (1 + 3*r) * (432 * r^2 * (1 - r^2)^2 - (1 + 3*r)^6) +
      1728 * r^4 * (30*r - 302/100 * (1 + 3*r)) := by
  let x := r - 154/1000
  have hx : 0 ≤ x := sub_nonneg.mpr hl
  have hx' : x ≤ 1 := by dsimp [x]; linarith
  have h₅ : 0 < 5932391481/250000 - x * (2815749/500 + 891*x) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ 2815749/500 + 891*x by positivity)]
  rw [show r = x + 154/1000 by dsimp [x]; ring]
  calc
    0 < 1553032702002184477/7812500000000000000 +
        408562298510993907/15625000000000000 * x +
        4240793841705873/31250000000000 * x^2 +
        15694696337283/12500000000 * x^3 +
        281091475179/25000000 * x^4 +
        (5932391481/250000 - x * (2815749/500 + 891*x)) * x^5 := by positivity
    _ = _ := by ring

theorem PolarBounds.distance_eq {q : ℝ → ℝ} (hq : PolarBounds q)
    {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    q w = 3 * radius q w / (1 + 3 * radius q w) := by
  have hu : 0 < 1 - q w := by linarith [(hq.q_bounds hw).2]
  have hr : 0 < radius q w := by linarith [(hq.range _ hw).1]
  rw [eq_div_iff (by positivity)]
  unfold radius
  field_simp
  ring

theorem PolarBounds.weight_angle {q : ℝ → ℝ} (hq : PolarBounds q)
    {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    30 * radius q w - 302/100 * (1 + 3 * radius q w) < w * (1 + 3 * radius q w) := by
  obtain ⟨a, he, -, ha, -⟩ := hq.slope w hw
  have h : 10 * q w - 302/100 < w := by
    nlinarith [delta_bounds.2, hw.1]
  have hd : 0 < 1 + 3 * radius q w := by linarith [(hq.range _ hw).1]
  rw [hq.distance_eq hw] at h
  field_simp at h
  linarith

theorem square_distance {s : ℂ} (hs : s ≠ 0) :
    ‖1 - s ^ 2‖ ^ 2 = (1 - ‖s‖ ^ 2) ^ 2 + 4 * ‖s‖ ^ 2 * angleW s := by
  have he : ‖s‖ ^ 2 * angleW s = s.im ^ 2 := by
    have hn := norm_ne_zero_iff.mpr hs
    unfold angleW
    field_simp
  rw [mul_assoc, he]
  rw [Complex.sq_norm, Complex.sq_norm]
  simp [normSq_apply, pow_two]
  ring

theorem PolarBounds.zeroWeight_lt {q : ℝ → ℝ} (hq : PolarBounds q) {s : ℂ}
    (hb : ‖s‖ = radius q (angleW s)) (hl : saddleRoot ≤ ‖s‖) :
    zeroWeight s < zeroWeight saddleRoot := by
  have h₁ : 154/1000 ≤ ‖s‖ := saddleRoot_bounds.1.le.trans hl
  have h₂ : ‖s‖ ≤ 22/100 := by rw [hb]; exact (hq.range _ (angleW_mem _)).2.le
  have hs : 0 < ‖s‖ := by linarith
  have h₃ : 0 < 1 - ‖s‖ ^ 2 := by nlinarith
  have hw := hq.weight_angle (angleW_mem s)
  rw [← hb] at hw
  rw [zeroWeight_saddle, zeroWeight, square_distance (norm_pos_iff.mp hs)]
  have hn := (angleW_mem s).1
  rw [div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1 + 3 * ‖s‖ by positivity)
  linarith only [poly_pos h₁ h₂, mul_lt_mul_of_pos_left hw (show 0 < ‖s‖ ^ 4 by positivity)]

end Copositive.Paper10.Contour
