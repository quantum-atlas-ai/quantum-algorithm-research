import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutritUpper
import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutritLower
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! Independent complete G48/G49 consumers: arbitrary complex inputs, actual
three-Kraus CPTP, arbitrary mixed-output competitors, and an attained threshold. -/
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.TrotterDeterministicQutritRegression
open Matrix QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutrit

example : ∑ j : Fin 3, (kraus j)ᴴ * kraus j = 1 := kraus_complete

example : ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3), Qatlib.Foundations.PureStateMath.Normalized ψ →
    IsDensityOperator (targetDensity ψ) := targetDensity_isDensity

-- Independent full frozen G48; a supplied AlgebraicCertificate is not a premise.
example :
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3), Qatlib.Foundations.PureStateMath.Normalized ψ → approximationError channel ψ ≤ sharpError) ∧
    Qatlib.Foundations.PureStateMath.Normalized worstInput ∧ approximationError channel worstInput = sharpError ∧
    (1397/10000 : ℝ) < sharpError ∧ sharpError < (699/5000 : ℝ) :=
  explicit_channel_optimal_error

-- Independent full frozen G49, with no purity or covariance premise on Φ.
example : ∀ (Φ : QuantumChannel 3 3) (δ : ℝ),
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3), Qatlib.Foundations.PureStateMath.Normalized ψ → approximationError Φ ψ ≤ δ) →
    sharpError ≤ δ := deterministic_error_lower_bound

example : (1/9 : ℝ) < sharpError := by
  have h := explicit_channel_optimal_error.2.2.2.1
  linarith

example (δ : ℝ) :
    (∃ Φ : QuantumChannel 3 3, ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3), Qatlib.Foundations.PureStateMath.Normalized ψ →
      approximationError Φ ψ ≤ δ) ↔ sharpError ≤ δ := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    exact deterministic_error_lower_bound Φ δ hΦ
  · intro hδ
    exact ⟨channel, fun ψ hψ => (explicit_channel_optimal_error.1 ψ hψ).trans hδ⟩

example : ¬ ∃ Φ : QuantumChannel 3 3, ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3), Qatlib.Foundations.PureStateMath.Normalized ψ →
    approximationError Φ ψ ≤ (1/9 : ℝ) := by
  rintro ⟨Φ, hΦ⟩
  have hl := deterministic_error_lower_bound Φ (1/9) hΦ
  have hu := explicit_channel_optimal_error.2.2.2.1
  linarith

-- The imaginary input populates both high directions; no real-input or
-- two-dimensional-support restriction can stand in for the full upper bound.
private def phaseInput : Qatlib.Foundations.PureStateMath.QState (Fin 3) :=
  ![(Real.sqrt (1/3 : ℝ) : ℂ), (Real.sqrt (1/3 : ℝ) : ℂ),
    Complex.I*(Real.sqrt (1/3 : ℝ) : ℂ)]

private theorem phaseInput_normalized : Qatlib.Foundations.PureStateMath.Normalized phaseInput := by
  norm_num [Qatlib.Foundations.PureStateMath.Normalized, phaseInput, Fin.sum_univ_succ, norm_mul,
    Complex.norm_real, mul_pow, Real.sq_sqrt]

example : targetMass phaseInput = 5/3 := by
  rw [targetMass_eq]
  norm_num [phaseInput, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, norm_mul, Complex.norm_real, mul_pow, Real.sq_sqrt]

example : approximationError channel phaseInput ≤ sharpError :=
  explicit_channel_optimal_error.1 phaseInput phaseInput_normalized

example : ¬ Qatlib.Foundations.PureStateMath.Normalized (0 : Qatlib.Foundations.PureStateMath.QState (Fin 3)) := by simp [Qatlib.Foundations.PureStateMath.Normalized]

-- A genuinely complex off-diagonal block with a nonzero third eigenvalue
-- exercises the generic trace-norm bridge, including its sharp equality.
example : (1/2 : ℝ)*(errorBlock 0 (1/2) (Complex.I/Real.sqrt 2)).traceNorm ≤ 1 := by
  apply block_half_traceNorm_le <;>
    norm_num [norm_div, Complex.norm_real, Real.sq_sqrt, div_pow]

example : (1/2 : ℝ)*(errorBlock 0 (1/2) (Complex.I/Real.sqrt 2)).traceNorm = 1 := by
  apply block_half_traceNorm_eq <;>
    norm_num [norm_div, Complex.norm_real, Real.sq_sqrt, div_pow]

#print axioms explicit_channel_optimal_error
#print axioms deterministic_error_lower_bound
end Qatlib.Tests.TrotterDeterministicQutritRegression
