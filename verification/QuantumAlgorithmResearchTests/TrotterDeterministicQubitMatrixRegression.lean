import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitMatrixTransport
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! Independent full G46/G47 types and an invertible nonnormal complex target. -/
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.TrotterDeterministicQubitMatrixRegression
open Matrix QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitMatrix
open QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamily (sharpError)

example : ∀ (M : Operator 2), IsUnit M →
    1 ≤ euclideanConditionNumber M ∧
      ∃ (s : ℝ) (U V : Matrix.unitaryGroup (Fin 2) ℂ),
        0 < s ∧ M = (s : ℂ) •
          (U.val * QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamily.targetMatrix
            (euclideanConditionNumber M) * V.valᴴ) := matrix_scaled_diagonal_normal_form

example :
    (∀ (M : Operator 2), IsUnit M → ∀ (δ : ℝ),
      (∃ Φ : QuantumChannel 2 2,
        ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ → errorForMatrix M Φ ψ ≤ δ) ↔
        sharpError (euclideanConditionNumber M) ≤ δ) ∧
    (∀ (M : Operator 2), IsUnit M →
      ∃ Φ : QuantumChannel 2 2,
        (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ →
          errorForMatrix M Φ ψ ≤ sharpError (euclideanConditionNumber M)) ∧
        (∃ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ ∧
          errorForMatrix M Φ ψ = sharpError (euclideanConditionNumber M))) :=
  matrix_optimal_approximation

private def complexTarget : Operator 2 := !![1, Complex.I; 0, 2]

private theorem complexTarget_invertible : IsUnit complexTarget := by
  rw [Matrix.isUnit_iff_isUnit_det]
  norm_num [complexTarget, Matrix.det_fin_two]

-- This target is genuinely outside the diagonal/normal-matrix subfamily.
example : complexTarget * complexTargetᴴ ≠ complexTargetᴴ * complexTarget := by
  intro h
  have h00 := congrArg (fun A : Operator 2 => (A 0 0).re) h
  norm_num [complexTarget, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, Complex.mul_re, Complex.mul_im] at h00

example : ∀ δ : ℝ,
    (∃ Φ : QuantumChannel 2 2, ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ →
      errorForMatrix complexTarget Φ ψ ≤ δ) ↔
      sharpError (euclideanConditionNumber complexTarget) ≤ δ :=
  matrix_feasible_error complexTarget complexTarget_invertible

example : ∃ Φ : QuantumChannel 2 2,
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ → errorForMatrix complexTarget Φ ψ ≤
      sharpError (euclideanConditionNumber complexTarget)) ∧
    (∃ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ ∧ errorForMatrix complexTarget Φ ψ =
      sharpError (euclideanConditionNumber complexTarget)) :=
  matrix_sharp_attainment complexTarget complexTarget_invertible

private def phaseInput : Qatlib.Foundations.PureStateMath.QState (Fin 2) :=
  ![(Real.sqrt (1 / 2 : ℝ) : ℂ), Complex.I * (Real.sqrt (1 / 2 : ℝ) : ℂ)]

private theorem phaseInput_normalized : Qatlib.Foundations.PureStateMath.Normalized phaseInput := by
  norm_num [Qatlib.Foundations.PureStateMath.Normalized, phaseInput, Fin.sum_univ_two, norm_mul,
    Complex.norm_real, mul_pow, Real.sq_sqrt]

example : IsDensityOperator (targetDensityForMatrix complexTarget phaseInput) :=
  targetDensityForMatrix_isDensity complexTarget complexTarget_invertible
    phaseInput phaseInput_normalized

end Qatlib.Tests.TrotterDeterministicQubitMatrixRegression
