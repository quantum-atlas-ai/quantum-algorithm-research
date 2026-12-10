import QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFConsumer
import QuantumAlgorithmResearch.LCHSCommutatorScaling.PropagatorDuhamelTransfer
import Qatlib.Concepts.TimeEvolution.DysonPropagator.PicardResidual
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearchTests.LCHSDevConsumption

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open QuantumAlgorithmResearch.LCHSCommutatorScaling
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Papers.CommutLCHS26.MainResults

private def X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private def Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

private theorem hermitian_X : X.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [X, Matrix.conjTranspose_apply]

private theorem hermitian_Z : Z.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Z, Matrix.conjTranspose_apply]

-- A noncommuting input with negative frequency and time checks the actual
-- physical target's phase and scale; there is no supplied error certificate.
example :
    ∃ φ : QState (Fin 2),
      MPFMeasured.conditionalOutput [X, (-2 : ℝ) • Z]
        (ChebyshevNodes.node 2) (ChebyshevNodes.weight 2) 2 (-1) 1 (Ket 0) = some φ ∧
      IsNormalizedApplication
        (NormedSpace.exp (Complex.I • (X + (-2 : ℝ) • Z))) (Ket 0) φ (1 / 6) := by
  have h := MeasuredMPFConsumer.measured_frequency_simulation X Z hermitian_X hermitian_Z
    (-2) 2 (by norm_num) (-1) 1 (by norm_num) (by norm_num) (Ket 0) (normalized_ket 0)
  simpa only [MeasuredMPFConsumer.frequencyTerms, neg_smul, one_smul, neg_neg, one_div] using h.2.2.2.2

-- Joint probability is for the same round-by-round execution, independently
-- of any conditional output chosen above.
example (ψ : QState (Fin 2)) (hψ : Normalized ψ) :
    MPFMeasured.successProbability [X, (0 : ℝ) • Z]
      (ChebyshevNodes.node 1) (ChebyshevNodes.weight 1) 1 0 1 ψ +
    MPFMeasured.failureProbability [X, (0 : ℝ) • Z]
      (ChebyshevNodes.node 1) (ChebyshevNodes.weight 1) 1 0 1 ψ = 1 := by
  exact (MeasuredMPFConsumer.measured_frequency_simulation X Z hermitian_X hermitian_Z
    0 1 (by norm_num) 0 1 (by norm_num) (by norm_num) ψ hψ).2.2.1

-- The scalar budget now controls an actual trajectory, including the
-- zero spectral-gap endpoint of the damping factor.
example {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : (A + Aᴴ).PosSemidef)
    (Y R : ℝ → Matrix I I ℂ)
    (hY : ∀ s, HasDerivAt Y (R s - A * Y s) s) (hR : Continuous R)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖R s‖ ≤ 1) :
    ‖Y 1 - Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.evolution
      A 1 * Y 0‖ ≤ 1 := by
  have h :
      ‖Y 1 - Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.evolution
        A 1 * Y 0‖ ≤ PropagatorDuhamelTransfer.duhamelPropagatorDefectBound 0 1 := by
    simpa [PropagatorDuhamelTransfer.duhamelPropagatorDefectBound,
      PropagatorDuhamelTransfer.duhamelDampingFactor,
      Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.damping] using
      Qatlib.Concepts.TimeEvolution.DysonPropagator.PicardResidual.norm_residual_error_le A 0 1
        (by simpa using hA) Y R hY hR (by norm_num : (0 : ℝ) ≤ 1) hbound
  simpa [PropagatorDuhamelTransfer.duhamelPropagatorDefectBound,
    PropagatorDuhamelTransfer.duhamelDampingFactor] using h

end QuantumAlgorithmResearchTests.LCHSDevConsumption
