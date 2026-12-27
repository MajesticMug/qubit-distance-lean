import Copositive.Paper10.Tail
import Copositive.Paper10.Dual

/-!
# Unconditional code consequences of the far-tail test

The numerical bound in this module is 3168/10000. The sharper target
requires the local profiles as well. The final reduction isolates that
remaining hypothesis.
-/

noncomputable section

namespace Copositive.Paper10

open Filter

/-- Finite upper bound at the cutoff of the explicit frequency window. -/
theorem tail_distance {n L d : ℕ} (hn : 409600000 ≤ n) (hL : 2 ≤ L) (hc : IsCode n L d) :
    (d : ℝ) / n < 3168 / 10000 := by
  obtain ⟨f, h, ht⟩ := Tail.test_exists hn
  obtain ⟨z, hz⟩ := code_shadow hL hc
  exact hz.exclude (ht.hasTest (by omega) hL)

/-- No rate or symmetry hypothesis is required. -/
theorem tail_limsup (N L d : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hL : ∀ k, 2 ≤ L k) (hc : ∀ k, IsCode (N k) (L k) (d k)) :
    limsup (fun k => (d k : ℝ) / N k) atTop ≤ 3168 / 10000 := by
  apply limsup_le_of_le (isCoboundedUnder_le_of_le _ (x := 0) (fun _ => by positivity))
  filter_upwards [hN.eventually (eventually_ge_atTop 409600000)] with k hk
  exact (tail_distance hk (hL k) (hc k)).le

theorem distance_of_local_profiles (hp : LocalProfiles layerSize) : distanceBound IsCode :=
  distance_of_profiles ⟨layerSize, layerSize_pos, hp, tailProfiles⟩

end Copositive.Paper10
