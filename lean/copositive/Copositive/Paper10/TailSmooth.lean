import Copositive.Paper10.TailSeed
import Copositive.Paper10.GluingProfiles

/-!
# Resolvent smoothing through three quarters of the block

Inverting the positive operator with multiplier 1 + 4 n wt spreads the
seed's mass. A truncated increasing affine function detects the mass
at one prescribed layer. This avoids a mixing-time estimate.
-/

noncomputable section

namespace Copositive.Paper10.Tail

open Finset

variable {n : ℕ}

structure Smooth (a b : Word n → ℝ) : Prop where
  radial : Radial b
  nonneg : ∀ x, 0 ≤ b x
  mass : ∑ y, b y = 1
  fourier : ∀ x, 0 ≤ U b x
  dominated : ∀ x, U b x ≤ U a x
  middle : ∀ x, tailThreshold * n ≤ wt x → 4 * (wt x : ℝ) ≤ 3 * n →
    1 ≤ 100000 * (n : ℝ) ^ 2 * (layerSize n x * b x)

private def multiplier (x : Word n) : ℝ := 1 + 4 * n * (wt x : ℝ)

private def op (f : Word n → ℝ) := U (fun x => multiplier x * U f x)

private theorem op_pair (f g : Word n → ℝ) :
    ∑ y, op f y * g y = ∑ y, f y * op g y := by
  unfold op
  rw [U_pair, ← U_pair f]
  exact sum_congr rfl (fun _ _ => by ring)

private theorem op_eq (f : Word n → ℝ) (x : Word n) :
    op f x = (1 + 4 * (n : ℝ) ^ 2) * f x - n * replaceSum f x := by
  have he : (fun y => multiplier y * U f y) =
      (fun y => (1 + 4 * (n : ℝ) ^ 2) * U f y - n * ((4 * (n - (wt y : ℝ))) * U f y)) := by
    funext y
    unfold multiplier
    ring
  unfold op
  rw [he, U_sub, U_scale, U_U, U_scale, replaceSum_eq]

private theorem minimum_principle {b : Word n → ℝ} (h : ∀ x, 0 ≤ op b x) (x : Word n) :
    0 ≤ b x := by
  obtain ⟨y, _, hy⟩ := exists_min_image univ b univ_nonempty
  have hr : 4 * (n : ℝ) * b y ≤ replaceSum b y := by
    calc
      _ = ∑ _k : Fin n, ∑ _i : Fin 4, b y := by simp; ring
      _ ≤ _ := sum_le_sum fun _ _ => sum_le_sum fun _ _ => hy _ (mem_univ _)
  refine le_trans ?_ (hy x (mem_univ x))
  have hp := h y
  rw [op_eq] at hp
  linarith only [hp, mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) n)]

private def cutoff (n i j : ℕ) : ℝ := if j ≤ i then (n : ℝ) + j else 0

private theorem cutoff_below (i : ℕ) (x : Word n) (hxi : wt x < i) :
    op (fun y => cutoff n i (wt y)) x = n + (wt x : ℝ) + n * (4 * (wt x : ℝ) - 3 * n) := by
  rw [op_eq, replaceSum_radial, radialAdj]
  simp only [cutoff, if_pos hxi.le, if_pos (by omega : wt x - 1 ≤ i),
    if_pos (show wt x + 1 ≤ i by omega), Nat.cast_add, Nat.cast_one]
  by_cases h : wt x = 0
  · simp [h]
    ring
  rw [Nat.cast_sub (show 1 ≤ wt x by omega), Nat.cast_one]
  ring

private theorem cutoff_bound (hn : 1 ≤ (n : ℝ)) {i : ℕ} (hi : 4 * (i : ℝ) ≤ 3 * n)
    (x : Word n) :
    op (fun y => cutoff n i (wt y)) x ≤ if wt x = i then 10 * (n : ℝ)^3 else 0 := by
  have hx : (wt x : ℝ) ≤ n := by exact_mod_cast weight_bound x
  by_cases h : wt x < i
  · rw [cutoff_below i x h, if_neg h.ne]
    have hx' : (wt x : ℝ) + 1 ≤ i := by exact_mod_cast (Nat.succ_le_iff.mpr h)
    have hw : 4 * (wt x : ℝ) - 3 * n ≤ -4 := by linarith
    linarith only [hx, hn, mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) n)]
  have hp : 0 ≤ replaceSum (fun y => cutoff n i (wt y)) x := by
    unfold replaceSum cutoff
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by dsimp only; split <;> positivity
  rw [op_eq]
  have ht := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp
  by_cases he : wt x = i
  · rw [if_pos he, cutoff, if_pos he.le]
    have h1 : 1 + 4 * (n : ℝ)^2 ≤ 5 * (n : ℝ)^2 := by nlinarith
    have h2 : n + (wt x : ℝ) ≤ 2 * n := by linarith
    linarith only [ht, mul_le_mul h1 h2 (by positivity) (by positivity)]
  rw [if_neg he, cutoff, if_neg (by omega : ¬wt x ≤ i)]
  linarith only [ht]

private theorem cutoff_mass {a : Word n → ℝ} (ha : Seed a) {i : ℕ} (hi : tailThreshold * n ≤ i) :
    15 / 100000 * n ≤ ∑ y, a y * cutoff n i (wt y) := by
  have h (y : Word n) : tailThreshold * n - wt y ≤ cutoff n i (wt y) := by
    unfold tailThreshold at hi ⊢
    unfold cutoff
    split
    · linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) (wt y)]
    · have hlt : (i : ℝ) < wt y := by exact_mod_cast (show i < wt y by omega)
      linarith
  calc
    _ ≤ tailThreshold * n * (∑ y, a y) - ∑ y, (wt y : ℝ) * a y := by
      rw [ha.mass]
      unfold tailThreshold
      linarith only [ha.mean]
    _ ≤ _ := by
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_le_sum
      intro y _
      linarith only [mul_le_mul_of_nonneg_right (h y) (ha.nonneg y)]

private theorem middle_mass (hn : 1 ≤ (n : ℝ)) {a b : Word n → ℝ} (ha : Seed a)
    (hr : Radial b) (hb : ∀ y, 0 ≤ b y) (he : op b = a)
    (x : Word n) (hl : tailThreshold * n ≤ wt x) (hu : 4 * (wt x : ℝ) ≤ 3 * n) :
    1 ≤ 100000 * (n : ℝ)^2 * (layerSize n x * b x) := by
  have h : 15 / 100000 * n ≤ 10 * (n : ℝ)^3 * (layerSize n x * b x) := by
    refine (cutoff_mass ha hl).trans ?_
    rw [← he, op_pair, ← radial_layer hr, layer, sum_filter, mul_sum]
    apply sum_le_sum
    intro y _
    refine (mul_le_mul_of_nonneg_left (cutoff_bound hn hu y) (hb y)).trans ?_
    split <;> simp [mul_comm]
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) by linarith)
  linarith only [hn, h]

theorem smooth_exists (hn : 1 ≤ n) {a : Word n → ℝ} (ha : Seed a) : ∃ b, Smooth a b := by
  let b := U (fun x => U a x / multiplier x)
  have hu : U b = (fun x => U a x / multiplier x) := U_U _
  have hp (x : Word n) : 0 < multiplier x := by unfold multiplier; positivity
  have he : op b = a := by
    unfold op
    rw [hu]
    conv_rhs => rw [← U_U a]
    congr 1
    funext x
    exact mul_div_cancel₀ _ (hp x).ne'
  have hb (x : Word n) : 0 ≤ b x := minimum_principle (by rw [he]; exact ha.nonneg) _
  have hr : Radial b := Radial.U (fun x y h => by simp only [ha.radial.U x y h, multiplier, h])
  refine ⟨b, hr, hb, ?_, ?_, ?_, middle_mass (by exact_mod_cast hn) ha hr hb he⟩
  · unfold b
    rw [sum_U, U_at_zero, ha.mass, multiplier, wt_zero]
    simp
  · intro x
    rw [hu]
    exact div_nonneg (ha.fourier x) (hp x).le
  · intro x
    rw [hu]
    exact div_le_self (ha.fourier x) (by unfold multiplier; exact le_add_of_nonneg_right (by positivity))

end Copositive.Paper10.Tail
