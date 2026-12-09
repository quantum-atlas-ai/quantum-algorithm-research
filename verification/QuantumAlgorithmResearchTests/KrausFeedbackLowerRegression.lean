import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KrausFeedbackLower
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum

/-! Independent full endpoint contract and a concrete precision consequence.
The latter assumes an estimator's original promised success/cost; it does not
construct an estimator attaining the lower bound. -/
set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.KrausFeedbackLowerRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical ComplexOrder

example {d r s : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ) (zero : Fin s)
    (p : FinDist (Fin r)) (P : Fin r → KrausCircuit (d*k) s)
    (hP : ∀ j, krausCircuitWellFormed (P j))
    (rho : Fin r → Operator (d*k)) (hrho : ∀ j, IsDensityOperator (rho j))
    (decode : Fin r → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (2/3:ℝ) ≤ ∑ j, p.prob j * krausCircuitEventMass (amplitudeOracleLift k U)
        (P j) (rho j) (fun _ rec => decide (|decode j rec-poissonBlockAmplitude Pi v U| ≤ epsilon)))
    (Q : ℝ)
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (∑ j, p.prob j * krausCircuitExpectedQueries (amplitudeOracleLift k U) (P j) (rho j)) ≤ Q) :
    max ((1-beta)/(12*epsilon))
      ((poissonAllRankLowerConstant alpha beta/96)*min (d:ℝ) (1/epsilon^2)) ≤ Q :=
  kraus_feedback_expected_combined_lower Pi hPi h0 h1 alpha beta epsilon
    ha hab hb he hew v hv k zero p P hP rho hrho decode hsuccess Q hQ

private noncomputable def target : Operator 2 := outerProduct (Qatlib.Foundations.PureStateMath.Ket 0)
private theorem target_valid : IsOrthogonalProjector target :=
  isOrthogonalProjector_outerProduct (normalized_ket 0)
private theorem target_nonzero : target ≠ 0 := by
  intro h
  have ht := congrArg (fun M : Operator 2 => M 0 0) h
  norm_num [target, outerProduct_apply, ket_apply] at ht
private theorem target_nonidentity : target ≠ 1 := by
  intro h
  have ht := congrArg (fun M : Operator 2 => M 1 1) h
  norm_num [target, outerProduct_apply, ket_apply] at ht

example (p : FinDist (Fin 2)) (P : Fin 2 → KrausCircuit (2*1) 2)
    (hP : ∀ j, krausCircuitWellFormed (P j))
    (rho : Fin 2 → Operator (2*1)) (hrho : ∀ j, IsDensityOperator (rho j))
    (decode : Fin 2 → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator 2, U ∈ Matrix.unitaryGroup (Fin 2) ℂ →
      (1/4:ℝ) ≤ poissonBlockAmplitude target (Qatlib.Foundations.PureStateMath.Ket 0) U →
      poissonBlockAmplitude target (Qatlib.Foundations.PureStateMath.Ket 0) U ≤ (3/4:ℝ) →
      (2/3:ℝ) ≤ ∑ j, p.prob j * krausCircuitEventMass (amplitudeOracleLift 1 U)
        (P j) (rho j) (fun _ rec => decide
          (|decode j rec-poissonBlockAmplitude target (Qatlib.Foundations.PureStateMath.Ket 0) U| ≤ (1/128:ℝ))))
    (Q : ℝ)
    (hQ : ∀ U : Operator 2, U ∈ Matrix.unitaryGroup (Fin 2) ℂ →
      (1/4:ℝ) ≤ poissonBlockAmplitude target (Qatlib.Foundations.PureStateMath.Ket 0) U →
      poissonBlockAmplitude target (Qatlib.Foundations.PureStateMath.Ket 0) U ≤ (3/4:ℝ) →
      (∑ j, p.prob j * krausCircuitExpectedQueries (amplitudeOracleLift 1 U) (P j) (rho j)) ≤ Q) :
    (8/3:ℝ) ≤ Q := by
  have h := kraus_feedback_expected_combined_lower target target_valid
    target_nonzero target_nonidentity (1/4) (3/4) (1/128)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Qatlib.Foundations.PureStateMath.Ket 0) (normalized_ket 0) 1 0 p P hP rho hrho decode hsuccess Q hQ
  have hp := (le_max_left _ _).trans h
  norm_num at hp
  exact hp

#print axioms kraus_feedback_expected_combined_lower
end Qatlib.Tests.KrausFeedbackLowerRegression
