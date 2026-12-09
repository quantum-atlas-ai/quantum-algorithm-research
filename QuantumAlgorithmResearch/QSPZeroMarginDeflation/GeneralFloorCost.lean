module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralFloorModel

@[expose] public section

open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! Same-execution FFT core and final complex scaling counters.
The separate real defect and scale calculation, twiddle generation, index and
bit costs are not silently included in these complex counters.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators

/-- G40: counts come from the four executed transforms and final N-wide scale. -/
theorem general_floor_run_cost (d k : ℕ) (p : Fin (d + 1) → ℂ) (η : ℝ) :
    (generalFloorRun p η k).multiplications =
      4 * (k * 2 ^ k / 2) + 3 * 2 ^ k + 1 ∧
    (generalFloorRun p η k).additions = 4 * k * 2 ^ k ∧
    (generalFloorRun p η k).logarithms = 2 ^ k ∧
    (generalFloorRun p η k).exponentials = 2 ^ k ∧
    (generalFloorOutput p η k).natDegree ≤ d := by
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · unfold generalFloorRun
    simp only [radixTwoPositiveFourier_semantics_cost, radixTwoNormalisedFourier_semantics_cost]
    ring
  · unfold generalFloorRun
    simp only [radixTwoPositiveFourier_semantics_cost, radixTwoNormalisedFourier_semantics_cost]
    ring
  · unfold generalFloorOutput
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    exact (Polynomial.natDegree_C_mul_X_pow_le _ i.val).trans (by omega)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
