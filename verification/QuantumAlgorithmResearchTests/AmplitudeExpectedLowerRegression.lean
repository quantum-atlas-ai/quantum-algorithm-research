import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeExpectedProtocol
import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardHybrid.AmplitudeExpectedHybrid
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel

set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.AmplitudeExpectedLowerRegression
open Qatlib Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical BigOperators ComplexOrder Matrix.Norms.L2Operator


-- Complete expectation copied from the canonical frozen contract.
example {d : ℕ} {J : Type}
    [Fintype J] [DecidableEq J] (p : FinDist J)
    (P : J → ObservedCircuit (Fin d)) (hP : ∀ j, observedWellFormed (P j))
    (U V : Operator d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (rho : Operator d) (hrho : rho.PosSemidef) (htrace : (trace rho).re = 1)
    (decode : J → List (ℕ × ℕ) → ℝ) (a b epsilon : ℝ)
    (hsep : 2 * epsilon < b - a)
    (hsuccessU : (2 / 3 : ℝ) ≤ amplitudeSeedEventMass p P hP U hU rho
      (fun j record => |decode j record - a| ≤ epsilon))
    (hsuccessV : (2 / 3 : ℝ) ≤ amplitudeSeedEventMass p P hP V hV rho
      (fun j record => |decode j record - b| ≤ epsilon)) :
    ((1 / 3 : ℝ) ≤ ‖U - V‖ * amplitudeSeedExpectedQueries p P hP U hU rho) ∧
    ((1 / 3 : ℝ) ≤ ‖U - V‖ * amplitudeSeedExpectedQueries p P hP V hV rho) :=
  amplitude_seed_two_point_expected_lower p P hP U V hU hV rho hrho htrace decode a b epsilon hsep hsuccessU hsuccessV


-- Complete expectation copied from the canonical frozen contract.
example {d : ℕ} {J : Type}
    [Fintype J] [DecidableEq J]
    (Pi : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he0 : 0 < epsilon) (he : epsilon ≤ (beta-alpha)/8)
    (k : ℕ) (p : FinDist J) (P : J → ObservedCircuit (Fin (d*k)))
    (hP : ∀ j, observedWellFormed (P j))
    (rho : Operator (d*k)) (hrho : rho.PosSemidef) (htrace : (trace rho).re=1)
    (decode : J → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ),
      alpha ≤ localBaseAmplitude Pi U v → localBaseAmplitude Pi U v ≤ beta →
      (2/3:ℝ) ≤ amplitudeSeedEventMass p P hP (amplitudeOracleLift k U)
        (amplitude_oracle_lift_unitary k U hU) rho
        (fun j record => |decode j record-localBaseAmplitude Pi U v| ≤ epsilon))
    (Q : ℝ)
    (hQ : ∀ (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ),
      alpha ≤ localBaseAmplitude Pi U v → localBaseAmplitude Pi U v ≤ beta →
      amplitudeSeedExpectedQueries p P hP (amplitudeOracleLift k U)
        (amplitude_oracle_lift_unitary k U hU) rho ≤ Q) :
    (1-beta)/(12*epsilon) ≤ Q :=
  interior_amplitude_expected_lower Pi v zero hPi h0 h1 hv alpha beta epsilon ha hab hb he0 he k p P hP rho hrho htrace decode hsuccess Q hQ

-- The exact random cost is measured on the same full Kraus instrument.
example {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (p : FinDist J) (P : J → ObservedCircuit (Fin d))
    (hP : ∀ j, observedWellFormed (P j))
    (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (rho : Operator d) :
    amplitudeSeedExpectedQueries p P hP U hU rho =
      ∑ r : Σ j, Fin (observedLeafCount (P j)),
        instrumentProb (randomizedObservedInstrument p U hU P hP) rho r *
          (observedLeaf U (P r.1) r.2).queries := rfl

example {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (p : FinDist J) (P : J → ObservedCircuit (Fin d))
    (hP : ∀ j, observedWellFormed (P j))
    (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    amplitudeSeedExpectedQueries p P hP U hU 0 = 0 := by
  simp [amplitudeSeedExpectedQueries, instrumentProb]

private noncomputable def fractionalSeed : FinDist Bool where
  prob j := if j then 1/4 else 3/4
  nonneg j := by cases j <;> norm_num
  sum_one := by norm_num [Fintype.sum_bool]

private def fractionalProgram (d : ℕ) (j : Bool) : ObservedCircuit (Fin d) :=
  if j then .step .query (.step .query (.halt false)) else .halt true

private theorem fractionalProgram_valid (d : ℕ) (j : Bool) :
    observedWellFormed (fractionalProgram d j) := by
  cases j <;> trivial

-- No branch was shortened: the true seed still makes two actual queries.
example (d : ℕ) : observedQueryBudget (fractionalProgram d true) = 2 ∧
    observedQueryBudget (fractionalProgram d false) = 0 := ⟨rfl, rfl⟩

-- The full expected cost can be fractional and scales with unnormalized mass.
example {d : ℕ} (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (rho : Operator d) :
    amplitudeSeedExpectedQueries fractionalSeed (fractionalProgram d)
      (fractionalProgram_valid d) U hU rho = (1/2:ℝ)*(trace rho).re := by
  have hcost : mixedExpectedQueries U (.step .query (.step .query (.halt false))) rho =
      2*(trace rho).re := by
    rw [Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.amplitude_expected_queries_query U hU _ (by trivial),
      Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.amplitude_expected_queries_query U hU _ (by trivial),
      Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.amplitude_expected_queries_halt, trace_conjBranch_unitary U hU]
    ring
  rw [amplitude_seed_expected_eq_average]
  norm_num [fractionalSeed, fractionalProgram, Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.amplitude_expected_queries_halt, hcost]
  ring

#print axioms Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.amplitude_record_expected_hybrid
#print axioms amplitude_seed_event_expected_hybrid
#print axioms amplitude_seed_two_point_expected_lower
#print axioms interior_amplitude_expected_witnesses
#print axioms interior_amplitude_expected_lower

-- Independent expected type for BOTH hard witnesses, not merely uniform Q.
example {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (Pi : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he0 : 0 < epsilon) (he : epsilon ≤ (beta-alpha)/8)
    (k : ℕ) (p : FinDist J) (P : J → ObservedCircuit (Fin (d*k)))
    (hP : ∀ j, observedWellFormed (P j))
    (rho : Operator (d*k)) (hrho : rho.PosSemidef) (htrace : (trace rho).re=1)
    (decode : J → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ),
      alpha ≤ localBaseAmplitude Pi U v → localBaseAmplitude Pi U v ≤ beta →
      (2/3:ℝ) ≤ amplitudeSeedEventMass p P hP (amplitudeOracleLift k U)
        (amplitude_oracle_lift_unitary k U hU) rho
        (fun j record => |decode j record-localBaseAmplitude Pi U v| ≤ epsilon)) :
    ∃ (U V : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
      (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ),
      alpha ≤ localBaseAmplitude Pi U v ∧ localBaseAmplitude Pi U v ≤ beta ∧
      alpha ≤ localBaseAmplitude Pi V v ∧ localBaseAmplitude Pi V v ≤ beta ∧
      localBaseAmplitude Pi V v-localBaseAmplitude Pi U v=4*epsilon ∧
      (1-beta)/(12*epsilon) ≤ amplitudeSeedExpectedQueries p P hP
        (amplitudeOracleLift k U) (amplitude_oracle_lift_unitary k U hU) rho ∧
      (1-beta)/(12*epsilon) ≤ amplitudeSeedExpectedQueries p P hP
        (amplitudeOracleLift k V) (amplitude_oracle_lift_unitary k V hV) rho :=
  interior_amplitude_expected_witnesses Pi v zero hPi h0 h1 hv alpha beta epsilon
    ha hab hb he0 he k p P hP rho hrho htrace decode hsuccess

-- Complete two-sided type for arbitrary PSD mass; no trace-one assumption.
example {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (p : FinDist J) (P : J → ObservedCircuit (Fin d))
    (hP : ∀ j, observedWellFormed (P j))
    (U V : Operator d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (rho : Operator d) (hrho : rho.PosSemidef)
    (E : J → List (ℕ × ℕ) → Prop) :
    (|amplitudeSeedEventMass p P hP U hU rho E -
      amplitudeSeedEventMass p P hP V hV rho E| ≤
      ‖U - V‖ * amplitudeSeedExpectedQueries p P hP U hU rho) ∧
    (|amplitudeSeedEventMass p P hP U hU rho E -
      amplitudeSeedEventMass p P hP V hV rho E| ≤
      ‖U - V‖ * amplitudeSeedExpectedQueries p P hP V hV rho) :=
  amplitude_seed_event_expected_hybrid_both p P hP U V hU hV rho hrho E

end Qatlib.Tests.AmplitudeExpectedLowerRegression
