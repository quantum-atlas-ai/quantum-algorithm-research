import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingGroupedWord
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingRealActionLower
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
/-! The exact grouped expression feeds the same original spin execution. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem ising_relative_grouped_action (n k : ℕ) (t : ℝ) (r : ℕ) :
    MajoranaAction (relativeSpinWord n k t r) (groupedRelativeRealProduct n k t r) := by
  rw [← relativeRealWord_eq_grouped]
  exact ising_relative_action n k t r

/-- The estimate is stated on the two-generator expression and concludes on
the literal original uncompressed spin word, with its original resources. -/
theorem actual_ising_grouped_action_lower (n k : ℕ) (t : ℝ) (r : ℕ)
    (hsmall : ‖groupedRelativeRealProduct n k t r - 1‖ ≤ 1/3) :
    min (((∑ j, |(groupedRelativeRealProduct n k t r - 1) (j,false) (j,true)|) -
      (n : ℝ) * (‖groupedRelativeRealProduct n k t r - 1‖^2 *
        (1-‖groupedRelativeRealProduct n k t r - 1‖)⁻¹ / 2)) / Real.pi) 1 ≤
      ‖(Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (isingGenerators n) k t r).prod -
        NormedSpace.exp (t • (isingGenerators n).sum)‖ := by
  have h := actual_ising_real_action_lower n k t r (by
    rwa [relativeRealWord_eq_grouped])
  simpa only [relativeRealWord_eq_grouped] using! h

#print axioms ising_relative_grouped_action
#print axioms actual_ising_grouped_action_lower
end TrotterConnectedIsingResearch
