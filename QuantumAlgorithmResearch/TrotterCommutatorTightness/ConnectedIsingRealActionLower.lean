import Mathlib.Analysis.Real.Pi.Bounds
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingOnsiteSaturation
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.RealActionEntryTransfer
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.ConnectedIsingControlledLog
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
/-! Original-word lower bounds computed from the actual real relative action.
The logarithm and normalized onsite witness are both constructed internally. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- No externally supplied logarithm, frame, spin spectrum, or state remains.
The actual real-action entries and quadratic logarithmic remainder are visible. -/
theorem actual_ising_real_action_lower (n k : ℕ) (t : ℝ) (r : ℕ)
    (hsmall : ‖relativeRealWord n k t r - 1‖ ≤ 1/3) :
    min (((∑ j, |(relativeRealWord n k t r - 1) (j,false) (j,true)|) -
      (n : ℝ) * (‖relativeRealWord n k t r - 1‖^2 *
        (1-‖relativeRealWord n k t r - 1‖)⁻¹ / 2)) / Real.pi) 1 ≤
      ‖(Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (isingGenerators n) k t r).prod -
        NormedSpace.exp (t • (isingGenerators n).sum)‖ := by
  let E := relativeRealWord n k t r
  obtain ⟨K,hK,hexp,hnorm,hrem⟩ := exists_controlled_real_skew_log E
    (ising_relative_specialOrthogonal n k t r).1 (by linarith)
  have hKsmall : ‖K‖ ≤ Real.pi/6 := by
    have hpi := Real.pi_gt_three
    change ‖E-1‖ ≤ 1/3 at hsmall
    linarith
  have hs := onsite_absolute_sum_transfer K (E-1) _ hrem
  have hb := actual_ising_onsite_absolute_lower n k t r K hK hexp.symm hKsmall
  apply le_trans (min_le_min ?_ le_rfl) hb
  exact div_le_div_of_nonneg_right hs Real.pi_pos.le

#print axioms singleParticle_entry_abs_le_norm
#print axioms onsite_absolute_sum_transfer
#print axioms actual_ising_real_action_lower
end TrotterConnectedIsingResearch
