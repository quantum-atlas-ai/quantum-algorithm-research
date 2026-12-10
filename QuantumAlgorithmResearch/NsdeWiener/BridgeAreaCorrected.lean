module

public import QuantumAlgorithmResearch.NsdeWiener.BridgeAreaMidpoint

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!

# Quadratic compensation for an area-matched Wiener cell

Freezing at the shifted left endpoint plus the exact cell mean gives a
negative quadratic term. Once the linear area term vanishes, this is the
term that must be centered in the additive Itô approximation.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- After subtracting the frozen linear response and adding back the
quadratic perturbation, only the mixed terms with the within-cell state
motion remain. -/
public theorem norm_area_matched_quadratic_drift_error
    (L : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] E →ₗ[ℝ] E) (β : ℝ)
    (hQ : ∀ x y, ‖Q x y‖ ≤ β * ‖x‖ * ‖y‖) (z r u : E) :
    ‖((L (z + r) + Q (z + r) (z + r)) -
        (L (z + r - u) + Q (z + r - u) (z + r - u))) -
        (L u + Q z u + Q u z) + Q u u‖ ≤
      2 * β * ‖r‖ * ‖u‖ := by
  have remainder :
      ((L (z + r) + Q (z + r) (z + r)) -
        (L (z + r - u) + Q (z + r - u) (z + r - u))) -
        (L u + Q z u + Q u z) + Q u u =
      Q r u + Q u r := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    abel
  rw [remainder]
  calc
    _ ≤ ‖Q r u‖ + ‖Q u r‖ := norm_add_le _ _
    _ ≤ β * ‖r‖ * ‖u‖ + β * ‖u‖ * ‖r‖ := add_le_add (hQ r u) (hQ u r)
    _ = _ := by ring

end QuantumAlgorithmResearch.NsdeWiener
