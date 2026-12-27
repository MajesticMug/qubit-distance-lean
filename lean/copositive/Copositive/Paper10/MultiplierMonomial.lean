import Copositive.Paper10.MultiplierCoefficient
import Copositive.Paper10.SelectionMonomials

/-!
# Monomial estimates in the normalization of the dual test

The coefficient at length n = 6m is divided by W^m. Here W is any
positive normalizing constant. All terms, including the zeroth, have
the same scale. The test word can have any suffix of at most six letters.
-/

noncomputable section

namespace Copositive.Paper10.Multiplier

open Real Filter Padding

variable {n : ℕ}

def normalized (n m : ℕ) (E : ℂ → ℂ) (r W : ℝ) (v : Word n) : ℝ :=
  residueLayer m (fun z => E z ^ m) r (wt v) / W^m

private theorem U_div (f : Word n → ℝ) (d : ℝ) :
    U (fun v => f v / d) = fun v => U f v / d := by
  funext v
  simp only [U, ← mul_div_assoc, ← Finset.sum_div]
  exact div_right_comm _ _ _

private theorem T_div (f : Word n → ℝ) (d : ℝ) :
    T (fun v => f v / d) = fun v => T f v / d := by
  funext v
  exact (mul_div_assoc _ _ _).symm

theorem normalized_identity {m : ℕ} (hlen : n = 6*m) {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (W : ℝ) :
    T (normalized n m E r W) = -normalized n m E r W ∧
    U (normalized n m E r W) + J (normalized n m E r W) = normalized n m E r W := by
  subst n
  let H := residueH m (fun z => E z ^ m) r
  change T (fun v => H v / W^m) = -(fun v => H v / W^m) ∧
    U (fun v => H v / W^m) + J (fun v => H v / W^m) = (fun v => H v / W^m)
  constructor
  · funext v
    rw [T, Pi.neg_apply]
    rcases Nat.even_or_odd (wt v) with he | ho
    · rw [show H v = 0 from residueLayer_even _ _ _ he, zero_div, mul_zero, neg_zero]
    · rw [ho.neg_one_pow, neg_one_mul]
  · funext v
    have h := congrFun (residueH_identity m _ (hE.pow m) r hr hr1) v
    rw [Pi.add_apply, J, U_div, T_div, U_div, ← add_div]
    exact congrArg (· / W^m) h

theorem normalized_term (m j : ℕ) (E : ℂ → ℂ) (r W : ℝ) (v : Word (6*m)) :
    Selection.term (normalized (6*m) m E r W) j v =
      ordinary (exp (j / ↑(6*m))) (residueH m (fun z => E z ^ m) r) v / W^m := by
  let H := residueH m (fun z => E z ^ m) r
  let c := exp ((j : ℝ) / ↑(6*m))
  change U (diagonal c (U (fun y => H y / W^m))) v = U (diagonal c (U H)) v / W^m
  have hd : diagonal c (fun y => U H y / W^m) = fun y => diagonal c (U H) y / W^m := by
    funext y
    exact (mul_div_assoc _ _ _).symm
  rw [U_div, hd, U_div]

end Copositive.Paper10.Multiplier

namespace Copositive.Paper10.SaddleContour

open Real Filter Padding Multiplier

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] {C : SaddleContour ι}
    {F dF ddF E : ι → ℂ → ℂ} {a x : ι → ℝ}

theorem LogSaddle.uniform_monomial (hs : C.LogSaddle F dF ddF x a) (h : C.Generating F E)
    (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, n = 6*m → ∀ p, ∀ k b : ℕ, b ≤ 6 →
      (n : ℝ) * x p = k → ∀ v : Word n, wt v = k+b →
      ∀ r : ℝ, 0 < r → r < 1 → ∀ W : ℝ, 0 < W →
      let A := C.scale F a m k p / W^m
      |Selection.term (normalized n m (E p) r W) j v -
        Selection.leading k b j (x p) A √(C.t p)| ≤ A * ε := by
  have hall := (eventually_all_finset (Finset.range 7)).mpr
    (fun b _ => hs.uniform_multiplier h j b hε)
  filter_upwards [hall, eventually_gt_atTop 0] with m hm hm0 n hn p k b hb he v hv r hr hr1 W hW
  subst n
  push_cast at he
  have hraw := hm b (Finset.mem_range.mpr (by omega)) p k he v hv r hr hr1
  rw [limitAmplitude_real, Complex.ofReal_re] at hraw
  have hp := h.scale_pos p (hs.positive p) hm0 k
  have hd := div_pos hp (pow_pos hW m)
  have herr := mul_le_mul_of_nonneg_left hraw.le hd.le
  rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd] at herr
  dsimp only
  rw [normalized_term, Selection.leading, Selection.sample, Selection.sample]
  convert! herr using 2
  field_simp

theorem LogSaddle.uniform_padded (hs : C.LogSaddle F dF ddF x a) (h : C.Generating F E)
    (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ p, ∀ v : Word N, (↑(N + extra N) : ℝ) * x p = wt v →
      ∀ y : Word (extra N), ∀ r : ℝ, 0 < r → r < 1 → ∀ W : ℝ, 0 < W →
      let m := N / 6 + 1
      let A := C.scale F a m (wt v) p / W^m
      |Selection.term (normalized (N + extra N) m (E p) r W) j (Fin.append v y) -
        Selection.leading (wt v) (wt y) j (x p) A √(C.t p)| ≤ A * ε := by
  have ht : Tendsto (fun N : ℕ => N / 6 + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (6*k)] with N hN
    omega
  filter_upwards [ht.eventually (hs.uniform_monomial h j hε)] with N hN p v he y r hr hr1 W hW
  have hb : wt y ≤ 6 := (Tail.weight_bound y).trans (extra_bounds N).2
  exact hN _ (padded_length N) p (wt v) (wt y) hb he (Fin.append v y) (wt_append v y) r hr hr1 W hW

end Copositive.Paper10.SaddleContour
