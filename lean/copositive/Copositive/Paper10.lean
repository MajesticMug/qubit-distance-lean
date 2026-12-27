import Copositive.Paper10.ContourCertified
import Copositive.Paper10.CriticalCover
import Copositive.Paper10.Short
import Copositive.Paper10.TailCode

/-!
# An upper bound on the relative distance of exact qubit codes

The numerical input is proved in `Contour.certifiedData`. The local and
exterior estimates use one compact family. The far-tail pair comes from
a separate finite Fourier construction. The resulting test works on every
word above the chosen threshold. See `docs/PAPER10.md` for the claim map.
-/

noncomputable section

namespace Copositive.Paper10

open Filter

theorem Contour.Data.local_profiles {q : ℝ → ℝ} {P p : ℂ → ℂ} (h : Contour.Data q P p) :
    LocalProfiles layerSize := by
  obtain ⟨w⟩ := h.window
  obtain ⟨ρ, hρ, hw, hs⟩ := w.saddle h
  let _ : CompactSpace (w.Point ρ) := w.compact h.entire ρ
  exact Selection.local_profiles (Selection.profiles_of_saddle hs (w.generating h ρ)
    Contour.fraction_top (Contour.Window.upper_fraction hw) hρ w.K_pos (Contour.Window.cover h hρ hw))

theorem profiles : Profiles :=
  ⟨layerSize, layerSize_pos, Contour.certifiedData.local_profiles, tailProfiles⟩

/-- One pair of nonnegative functions has strict sign on all the required weights. -/
theorem dual_tests {γ : ℝ} (hγ : delta < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, 2 ≤ L → HasTest n L γ :=
  assemble hγ profiles

/-- The threshold in length depends only on the desired upper bound. -/
theorem shadow_distance {γ : ℝ} (hγ : delta < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ L d : ℕ, 2 ≤ L → ∀ z : Word n → ℝ, Shadow L d z → (d : ℝ) / n < γ := by
  filter_upwards [dual_tests hγ] with n hn L d hL z hz
  exact hz.exclude (hn L hL)

theorem qubit_distance_uniform {γ : ℝ} (hγ : delta < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ L d : ℕ, 2 ≤ L → IsCode n L d → (d : ℝ) / n < γ := by
  filter_upwards [shadow_distance hγ] with n hn L d hL hc
  obtain ⟨z, hz⟩ := code_shadow hL hc
  exact hn L d hL z hz

/-- Theorem 1. The sequence may have any rate, including zero, and need not be additive. -/
theorem qubit_distance (N L d : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hL : ∀ k, 2 ≤ L k) (hc : ∀ k, IsCode (N k) (L k) (d k)) :
    limsup (fun k => (d k : ℝ) / N k) atTop ≤ 30157254215770082444752 / 10 ^ 23 :=
  distance_of_profiles profiles N L d hN hL hc

theorem delta_lt_rains : delta < (3 - Real.sqrt 3) / 4 := by
  have hu : Real.sqrt 3 < 7 / 4 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  unfold delta
  linarith

end Copositive.Paper10
