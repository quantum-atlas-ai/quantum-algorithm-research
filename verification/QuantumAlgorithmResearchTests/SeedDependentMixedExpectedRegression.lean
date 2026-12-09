import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.SeedDependentMixedExpectedLower
import Mathlib.Tactic.FinCases
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Full original expected-cost contract and a fractional-cost consumer with
unequal seed-dependent initial densities. No claim of an attaining estimator. -/
set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.SeedDependentMixedExpectedRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical ComplexOrder

example {d s : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (p : FinDist (Fin s)) (P : Fin s → ObservedCircuit (Fin (d*k)))
    (hP : ∀ j, observedWellFormed (P j))
    (rho : Fin s → Operator (d*k)) (hrho : ∀ j, IsDensityOperator (rho j))
    (decode : Fin s → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, ∀ hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (2/3:ℝ) ≤ seedDependentMixedEventMass p P hP (amplitudeOracleLift k U)
        (amplitude_oracle_lift_unitary k U hU) rho
        (fun j rec => |decode j rec-poissonBlockAmplitude Pi v U| ≤ epsilon))
    (Q : ℝ)
    (hQ : ∀ U : Operator d, ∀ hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      seedDependentMixedExpectedQueries p P hP (amplitudeOracleLift k U)
        (amplitude_oracle_lift_unitary k U hU) rho ≤ Q) :
    max ((1-beta)/(12*epsilon))
      ((poissonAllRankLowerConstant alpha beta/96)*min (d:ℝ) (1/epsilon^2)) ≤ Q :=
  seed_dependent_mixed_expected_combined_lower Pi hPi h0 h1 alpha beta epsilon
    ha hab hb he hew v hv k p P hP rho hrho decode hsuccess Q hQ

private noncomputable def halfLaw : FinDist (Fin 2) where
  prob := fun _ => 1/2
  nonneg := fun _ => by norm_num
  sum_one := by norm_num [Fin.sum_univ_succ]

private noncomputable def initialFamily (j : Fin 2) : Operator 2 :=
  if j.val = 0 then outerProduct (Qatlib.Foundations.PureStateMath.Ket 0) else Matrix.diagonal (fun _ => (1/2 : ℂ))

private theorem initialFamily_density (j : Fin 2) : IsDensityOperator (initialFamily j) := by
  unfold initialFamily
  split_ifs
  · exact isDensityOperator_outerProduct (normalized_ket 0)
  · constructor
    · exact Matrix.PosSemidef.diagonal (fun _ => by norm_num [Complex.le_def])
    · norm_num [Matrix.trace, Fin.sum_univ_succ]

-- One component is pure and the other genuinely mixed; they are not one common input.
example : initialFamily 0 ≠ initialFamily 1 := by
  intro h
  have hh := congrArg (fun A : Operator 2 => A 1 1) h
  norm_num [initialFamily, outerProduct, Qatlib.Foundations.PureStateMath.Ket] at hh

example (P : Fin 2 → ObservedCircuit (Fin (2*1)))
    (hP : ∀ j, observedWellFormed (P j))
    (decode : Fin 2 → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator 2, ∀ hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ,
      (1/4:ℝ) ≤ poissonBlockAmplitude (Matrix.diagonal ![1,0]) (Qatlib.Foundations.PureStateMath.Ket 0) U →
      poissonBlockAmplitude (Matrix.diagonal ![1,0]) (Qatlib.Foundations.PureStateMath.Ket 0) U ≤ (3/4:ℝ) →
      (2/3:ℝ) ≤ seedDependentMixedEventMass halfLaw P hP (amplitudeOracleLift 1 U)
        (amplitude_oracle_lift_unitary 1 U hU) initialFamily
        (fun j rec => |decode j rec-poissonBlockAmplitude (Matrix.diagonal ![1,0]) (Qatlib.Foundations.PureStateMath.Ket 0) U| ≤ (1/128:ℝ)))
    (Q : ℝ)
    (hQ : ∀ U : Operator 2, ∀ hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ,
      (1/4:ℝ) ≤ poissonBlockAmplitude (Matrix.diagonal ![1,0]) (Qatlib.Foundations.PureStateMath.Ket 0) U →
      poissonBlockAmplitude (Matrix.diagonal ![1,0]) (Qatlib.Foundations.PureStateMath.Ket 0) U ≤ (3/4:ℝ) →
      seedDependentMixedExpectedQueries halfLaw P hP (amplitudeOracleLift 1 U)
        (amplitude_oracle_lift_unitary 1 U hU) initialFamily ≤ Q) : (8/3:ℝ) ≤ Q := by
  have hPi : IsOrthogonalProjector (Matrix.diagonal ![1,0] : Operator 2) := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  have h0 : (Matrix.diagonal ![1,0] : Operator 2) ≠ 0 := by
    intro h
    have hh := congrFun (congrFun h 0) 0
    norm_num at hh
  have h1 : (Matrix.diagonal ![1,0] : Operator 2) ≠ 1 := by
    intro h
    have hh := congrFun (congrFun h 1) 1
    norm_num at hh
  have h := seed_dependent_mixed_expected_combined_lower (Matrix.diagonal ![1,0]) hPi h0 h1
    (1/4) (3/4) (1/128) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Qatlib.Foundations.PureStateMath.Ket 0) (normalized_ket 0) 1
    halfLaw P hP initialFamily initialFamily_density decode hsuccess Q hQ
  have hh := (le_max_left _ _).trans h
  norm_num at hh
  exact hh

#print axioms seed_dependent_mixed_expected_combined_lower
end Qatlib.Tests.SeedDependentMixedExpectedRegression
