import Copositive.Paper10.MultiplierEquicontinuity

/-!
# A uniform saddle estimate with the exact multiplier

Put the length and shifted index in the index set of the saddle theorem.
This allows both to vary under the same Gaussian estimate with no further
interchange of a limit and an integral.
-/

noncomputable section

namespace Copositive.Paper10.Multiplier

open Filter Topology Real Set

variable {ι : Type*} {l u : ℝ} {a : ι → ℝ} {A Z S : ι → ℝ → ℂ}

private abbrev Layers (N : ℕ) := {q : ℕ × ℕ // N ≤ q.1 ∧ q.2 ≤ q.1}

private def modified (j : ℝ) (A S : ι → ℝ → ℂ) {N : ℕ}
    (p : ι × Layers N) (θ : ℝ) : ℂ :=
  A p.1 θ * oddAmplitude (exp (j / p.2.val.1)) p.2.val.1 p.2.val.2 (S p.1 θ)

private theorem modified_family (h : SaddleFamily a Z A) (hs : Roots S l u) (j : ℝ)
    {N : ℕ} {D : ℝ} (hD : 0 < D)
    (hb : ∀ n ≥ N, ∀ k ≤ n, ∀ s : ℂ, l ≤ ‖s‖ → ‖s‖ ≤ u →
      ‖oddAmplitude (exp (j / n)) n k s‖ ≤ D) :
    SaddleFamily (fun p : ι × Layers N => a p.1) (fun p => Z p.1) (modified j A S) := by
  obtain ⟨B, hB, ha⟩ := h.bounded
  obtain ⟨c, d, hc, hcd⟩ := h.curvature
  refine ⟨fun p => h.measurable_phase p.1, ?_, ⟨c, d, hc, fun p => hcd p.1⟩, ?_, ?_,
    ⟨B * D, mul_pos hB hD, ?_⟩, ?_⟩
  · intro p
    have hS := hs.measurable p.1
    unfold modified oddAmplitude amplitude occupied vacant
    apply (h.measurable_amplitude p.1).mul
    fun_prop
  · intro ε hε
    filter_upwards [h.expansion ε hε] with θ hθ p
    exact hθ p.1
  · intro r hr
    obtain ⟨η, hη, hg⟩ := h.gap r hr
    exact ⟨η, hη, fun p => hg p.1⟩
  · intro p θ hθ
    obtain ⟨hl, hu⟩ := hs.bounds p.1 θ hθ
    rw [modified, norm_mul]
    exact mul_le_mul (ha p.1 θ hθ) (hb _ p.2.property.1 _ p.2.property.2 _ hl hu)
      (norm_nonneg _) hB.le
  intro ε hε
  filter_upwards [h.at_zero _ (show 0 < ε / 2 / D by positivity),
    hs.odd_equicontinuous j (show 0 < ε / 2 / B by positivity),
    Icc_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos] with θ hθ hclose hπ p
  let g := fun t => oddAmplitude (exp (j / p.2.val.1)) p.2.val.1 p.2.val.2 (S p.1 t)
  obtain ⟨hl, hu⟩ := hs.bounds p.1 θ (abs_le.mpr hπ)
  have hg : ‖g θ‖ ≤ D := hb _ p.2.property.1 _ p.2.property.2 _ hl hu
  have hdiff : ‖g θ - g 0‖ ≤ ε / 2 / B := hclose p.1 _ _ p.2.property.2
  change ‖A p.1 θ * g θ - A p.1 0 * g 0‖ ≤ ε
  rw [show A p.1 θ * g θ - A p.1 0 * g 0 =
    (A p.1 θ - A p.1 0) * g θ + A p.1 0 * (g θ - g 0) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine (add_le_add (mul_le_mul (hθ p.1) hg (norm_nonneg _) (by positivity))
    (mul_le_mul (ha p.1 0 (by simp [pi_pos.le])) hdiff (norm_nonneg _) hB.le)).trans ?_
  rw [div_mul_cancel₀ _ hD.ne', mul_div_cancel₀ _ hB.ne', add_halves]

theorem saddle_amplitude (h : SaddleFamily a Z A) (hs : Roots S l u) (j : ℝ) (B : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ p, ∀ i b : ℕ, i+b ≤ 6*m → b ≤ B →
      |√(a p / π) * √m * (∫ θ in -π..π, Z p θ ^ m * (A p θ *
        oddAmplitude (exp (j / ↑(6*m))) (6*m) (i+b) (S p θ))).re -
        (A p 0 * limitAmplitude j (i / ↑(6*m)) (i+b) (S p 0)).re| < ε := by
  obtain ⟨D, hD, hb⟩ := oddAmplitude_bound (u := u) j hs.lower
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb
  obtain ⟨C, hC, ha⟩ := h.bounded
  have hf := modified_family h hs j hD hN
  have ht : Tendsto (fun m : ℕ => 6*m) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ 6*m by omega) tendsto_id
  have hshift := oddAmplitude_shift (u := u) j B hs.lower (show 0 < ε / 2 / C by positivity)
  filter_upwards [eventually_ge_atTop N, hf.uniform_normalized_re (half_pos hε),
    ht.eventually hshift] with m hm hg hs' p i b hk hb'
  let q : Layers N := ⟨(6*m, i+b), by exact ⟨by dsimp; omega, hk⟩⟩
  have hfirst := hg (p, q)
  have hzero := hs.bounds p 0 (by simp [pi_pos.le])
  have hlast := hs' i b hk hb' (S p 0) hzero.1 hzero.2
  let f := oddAmplitude (exp (j / ↑(6*m))) (6*m) (i+b) (S p 0)
  let g := limitAmplitude j (i / ↑(6*m)) (i+b) (S p 0)
  have hsecond : |(A p 0 * f).re - (A p 0 * g).re| ≤ ε / 2 := by
    rw [← Complex.sub_re, ← mul_sub]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    refine (mul_le_mul (ha p 0 (by simp [pi_pos.le])) hlast.le (norm_nonneg _) hC.le).trans ?_
    rw [mul_div_cancel₀ _ hC.ne']
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_lt_of_le hfirst hsecond).trans_eq
    (add_halves ε))

end Copositive.Paper10.Multiplier
