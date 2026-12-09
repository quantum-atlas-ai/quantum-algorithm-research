import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.MatrixEntryMass
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingDirectNorm
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! An entrywise absolute-sum envelope on the real single-particle matrices.
This is an auxiliary finite sum, not a change of the original L2 norm.
The family bounds use aggregate column/row masses, retaining sparse geometry. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator


variable {I J : Type*} [Fintype I] [Fintype J]



/-- The actual full-register L2 norm is bounded by the auxiliary real mass. -/
theorem rho_norm_le_entryMass {n : ℕ} (K : SingleParticle n) :
    ‖rho K‖ ≤ entryMass K / 4 := by
  rw [rho, norm_smul]
  rw [show ‖(1/4 : ℝ)‖ = 1/4 by norm_num]
  calc
    _ ≤ (1/4 : ℝ) * ∑ i, ∑ j, ‖K i j • (majorana i * majorana j)‖ := by
      gcongr
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ (1/4 : ℝ) * ∑ i, ∑ j, |K i j| := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ |K i j| * (‖majorana i‖ * ‖majorana j‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (abs_nonneg _)
        _ = _ := by rw [majorana_norm, majorana_norm]; ring
    _ = _ := by unfold entryMass; ring

#print axioms entryMass_nonneg
#print axioms entryMass_sub_le
#print axioms entryMass_smul
#print axioms entryMass_mul_le
#print axioms sum_entryMass_mul_le
#print axioms sum_entryMass_mul_right_le
#print axioms sum_entryMass_comm_le
#print axioms rho_norm_le_entryMass
end TrotterConnectedIsingResearch
