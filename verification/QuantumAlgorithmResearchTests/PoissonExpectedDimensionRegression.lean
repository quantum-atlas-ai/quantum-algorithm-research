import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonExpectedDimensionLower
import Mathlib.Tactic.FinCases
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
open Qatlib.Concepts.ShadowModels.ShadowChannel
set_option autoImplicit false
set_option warningAsError true
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical ComplexOrder

example {d : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (P : ObservedCircuit (Fin (d*k))) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d*k))) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ×ℕ) → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (2/3:ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi
        (fun t => decide (|decode t.outcomes-poissonBlockAmplitude Pi v U| ≤ epsilon)))
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      expectedObservedQueries (amplitudeOracleLift k U) P psi ≤ Q) :
    (poissonAllRankLowerConstant alpha beta/96) * min (d:ℝ) (1/epsilon^2) ≤ Q :=
  poisson_pure_expected_dimension_lower Pi hPi h0 h1 alpha beta epsilon
    ha hab hb he hew v hv k P hP psi hpsi decode Q hQ0 hsuccess hQ

example {d s : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (p : FinDist (Fin s)) (P : Fin s → ObservedCircuit (Fin (d*k)))
    (hP : ∀ j, observedWellFormed (P j))
    (rho : Operator (d*k)) (hrho : IsDensityOperator rho)
    (decode : Fin s → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, ∀ hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (2/3:ℝ) ≤ amplitudeSeedEventMass p P hP (amplitudeOracleLift k U)
        (amplitude_oracle_lift_unitary k U hU) rho
        (fun j rec => |decode j rec-poissonBlockAmplitude Pi v U| ≤ epsilon))
    (Q : ℝ)
    (hQ : ∀ U : Operator d, ∀ hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      amplitudeSeedExpectedQueries p P hP (amplitudeOracleLift k U)
        (amplitude_oracle_lift_unitary k U hU) rho ≤ Q) :
    max ((1-beta)/(12*epsilon))
      ((poissonAllRankLowerConstant alpha beta/96)*min (d:ℝ) (1/epsilon^2)) ≤ Q :=
  poisson_seed_mixed_expected_combined_lower Pi hPi h0 h1 alpha beta epsilon
    ha hab hb he hew v hv k p P hP rho hrho decode hsuccess Q hQ

example : (2/3:ℝ)-(1/24)=5/8 := by norm_num
example : Nat.floor (24*(1/96:ℝ))=0 := by norm_num
example : Nat.floor (24*(1/24:ℝ))=1 := by norm_num
#print axioms poisson_pure_expected_dimension_lower
#print axioms poisson_seed_mixed_expected_combined_lower

private noncomputable def expectedMixedInput : Operator 2 := Matrix.diagonal ![(1/2:ℂ),1/2]
private theorem expected_mixed_density : IsDensityOperator expectedMixedInput := by
  constructor
  · rw [expectedMixedInput, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num [Complex.nonneg_iff]
  · norm_num [expectedMixedInput, Matrix.trace, Fin.sum_univ_succ]
private noncomputable def expectedSeeds : FinDist (Fin 2) where
  prob j := if j = 0 then 1/4 else 3/4
  nonneg j := by split_ifs <;> norm_num
  sum_one := by norm_num [Fin.sum_univ_succ]
private noncomputable def expectedTarget : Operator 2 := outerProduct (Qatlib.Foundations.PureStateMath.Ket 0)
private theorem expected_target_valid : IsOrthogonalProjector expectedTarget :=
  isOrthogonalProjector_outerProduct (normalized_ket 0)
private theorem expected_target_nonzero : expectedTarget ≠ 0 := by
  intro h
  have ht := congrArg (fun M : Operator 2 => M 0 0) h
  norm_num [expectedTarget, outerProduct, Qatlib.Foundations.PureStateMath.Ket] at ht
private theorem expected_target_nonidentity : expectedTarget ≠ 1 := by
  intro h
  have ht := congrArg (fun M : Operator 2 => M 1 1) h
  norm_num [expectedTarget, outerProduct, Qatlib.Foundations.PureStateMath.Ket, Matrix.one_apply] at ht

-- A fractional expected cost must not be rounded up as a pathwise integer budget.
example (P : Fin 2 → ObservedCircuit (Fin (2*1))) (hP : ∀ j, observedWellFormed (P j))
    (decode : Fin 2 → List (ℕ×ℕ) → ℝ) (Q : ℝ)
    (hsuccess : ∀ U : Operator 2, ∀ hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ,
      (1/4:ℝ) ≤ poissonBlockAmplitude expectedTarget (Qatlib.Foundations.PureStateMath.Ket 1) U →
      poissonBlockAmplitude expectedTarget (Qatlib.Foundations.PureStateMath.Ket 1) U ≤ (3/4:ℝ) →
      (2/3:ℝ) ≤ amplitudeSeedEventMass expectedSeeds P hP (amplitudeOracleLift 1 U)
        (amplitude_oracle_lift_unitary 1 U hU) expectedMixedInput
        (fun j rec => |decode j rec-poissonBlockAmplitude expectedTarget (Qatlib.Foundations.PureStateMath.Ket 1) U| ≤ (1/128:ℝ)))
    (hQ : ∀ U : Operator 2, ∀ hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ,
      (1/4:ℝ) ≤ poissonBlockAmplitude expectedTarget (Qatlib.Foundations.PureStateMath.Ket 1) U →
      poissonBlockAmplitude expectedTarget (Qatlib.Foundations.PureStateMath.Ket 1) U ≤ (3/4:ℝ) →
      amplitudeSeedExpectedQueries expectedSeeds P hP (amplitudeOracleLift 1 U)
        (amplitude_oracle_lift_unitary 1 U hU) expectedMixedInput ≤ Q) :
    (8/3:ℝ) ≤ Q := by
  have h := poisson_seed_mixed_expected_combined_lower expectedTarget expected_target_valid
    expected_target_nonzero expected_target_nonidentity (1/4) (3/4) (1/128)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Qatlib.Foundations.PureStateMath.Ket 1) (normalized_ket 1) 1 expectedSeeds P hP expectedMixedInput expected_mixed_density
    decode hsuccess Q hQ
  have hprec := (le_max_left ((1-(3/4:ℝ))/(12*(1/128))) _).trans h
  norm_num at hprec
  exact hprec
