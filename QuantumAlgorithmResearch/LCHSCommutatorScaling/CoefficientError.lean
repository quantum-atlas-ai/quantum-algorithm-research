import QuantumAlgorithmResearch.LCHSCommutatorScaling.Bounds
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoefficientLCU
import Qatlib.Foundations.OperatorErrors.OperatorError
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.CoherentOAA

/-! # Perturbing the three selected coefficients

The operator and mass are Lipschitz in the coefficient l1 error. This statement
does not assert continuity of the full phase-absorbing PREPARE/SELECT unitary.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open scoped Matrix.Norms.L2Operator

/-- G11: errors in the actual coefficient list control the operator and mass. -/
theorem rescaled_coefficient_perturbation
    (I : Type) [Fintype I] [DecidableEq I] (P Q : Matrix I I ℂ)
    (d e : Fin 3 → ℂ)
    (hP : P ∈ Matrix.unitaryGroup I ℂ) (hQ : Q ∈ Matrix.unitaryGroup I ℂ) :
    ‖(∑ j, d j • Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q j) -
      (∑ j, e j • Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q j)‖ ≤ ∑ j, ‖d j - e j‖ ∧
    |coefficientMass d - coefficientMass e| ≤ ∑ j, ‖d j - e j‖ := by
  constructor
  · rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_smul]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (l2_norm_unitary_le_one (rescaledUnitaries_unitary P Q hP hQ j))
  · unfold coefficientMass
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun j _ => abs_norm_sub_norm_le (d j) (e j)

end QuantumAlgorithmResearch.LCHSCommutatorScaling
