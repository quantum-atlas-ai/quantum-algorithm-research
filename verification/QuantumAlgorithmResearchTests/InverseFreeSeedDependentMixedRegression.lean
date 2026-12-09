import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.SeedDependentMixedLower
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
open Qatlib.Foundations.InstrumentCore.Measurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdaptiveQuery.RawProcess
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate
/-! Complete types fixed in the pre-implementation contract, followed by concrete
correlated inputs, zero-weight longest branches and distinct density consumers. -/
set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.InverseFreeSeedDependentMixedRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I] {D s : ℕ}

-- Frozen complete type: seedDependentInput_const
example (p : FinDist (Fin s)) (psi : Qatlib.Foundations.PureStateMath.QState I) :
    seedDependentInput p (fun _ => psi) = seedObservedInput p psi
  := seedDependentInput_const p psi

-- Frozen complete type: seedDependentInput_mass
example (p : FinDist (Fin s)) (psi : Fin s → Qatlib.Foundations.PureStateMath.QState I) :
    branchMass (seedDependentInput p psi) = ∑ j, p.prob j * branchMass (psi j)
  := seedDependentInput_mass p psi

-- Frozen complete type: seedDependentInput_normalized
example (p : FinDist (Fin s))
    (psi : Fin s → Qatlib.Foundations.PureStateMath.QState I) (hpsi : ∀ j, Qatlib.Foundations.PureStateMath.Normalized (psi j)) :
    Qatlib.Foundations.PureStateMath.Normalized (seedDependentInput p psi)
  := seedDependentInput_normalized p psi hpsi

-- Frozen complete type: seedDependentInput_event
example (p : FinDist (Fin s)) (O : Matrix I I ℂ)
    (P : Fin s → ObservedCircuit I) (psi : Fin s → Qatlib.Foundations.PureStateMath.QState I)
    (E : Fin s → Bool → List (ℕ × ℕ) → Bool) :
    observedEventMass (TensorGate O (1 : Operator s)) (seedObservedProgram P)
      (seedDependentInput p psi) (fun t => seedObservedEvent E t.accepted t.outcomes) =
      ∑ j, p.prob j * observedEventMass O (P j) (psi j)
        (fun t => E j t.accepted t.outcomes)
  := seedDependentInput_event p O P psi E

-- Frozen complete type: seedDependentInput_expected
example (p : FinDist (Fin s)) (O : Matrix I I ℂ)
    (P : Fin s → ObservedCircuit I) (psi : Fin s → Qatlib.Foundations.PureStateMath.QState I) :
    expectedObservedQueries (TensorGate O (1 : Operator s)) (seedObservedProgram P)
      (seedDependentInput p psi) =
      ∑ j, p.prob j * expectedObservedQueries O (P j) (psi j)
  := seedDependentInput_expected p O P psi

-- Frozen complete type: nonnegative actual event mass
example (p : FinDist (Fin s))
    (P : Fin s → ObservedCircuit (Fin D)) (hP : ∀ j, observedWellFormed (P j))
    (O : Operator D) (hO : O ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (rho : Fin s → Operator D) (hrho : ∀ j, (rho j).PosSemidef)
    (E : Fin s → List (ℕ×ℕ) → Prop) :
    0 ≤ seedDependentMixedEventMass p P hP O hO rho E :=
  seed_dependent_mixed_event_nonneg p P hP O hO rho hrho E

-- Frozen complete type: seedDependentMixedEventMass_const
example (p : FinDist (Fin s))
    (P : Fin s → ObservedCircuit (Fin D)) (hP : ∀ j, observedWellFormed (P j))
    (O : Operator D) (hO : O ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (rho : Operator D) (E : Fin s → List (ℕ×ℕ) → Prop) :
    seedDependentMixedEventMass p P hP O hO (fun _ => rho) E =
      amplitudeSeedEventMass p P hP O hO rho E
  := seedDependentMixedEventMass_const p P hP O hO rho E

-- Frozen complete type: seed_dependent_mixed_event_average
example (p : FinDist (Fin s))
    (P : Fin s → ObservedCircuit (Fin D)) (hP : ∀ j, observedWellFormed (P j))
    (O : Operator D) (hO : O ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (rho : Fin s → Operator D) (E : Fin s → List (ℕ×ℕ) → Prop) :
    seedDependentMixedEventMass p P hP O hO rho E =
      ∑ j, p.prob j * mixedObservedEventMass O (P j) (rho j)
        (fun _ rec => decide (E j rec))
  := seed_dependent_mixed_event_average p P hP O hO rho E

-- Frozen complete type: seed_dependent_mixed_expected_average
example (p : FinDist (Fin s))
    (P : Fin s → ObservedCircuit (Fin D)) (hP : ∀ j, observedWellFormed (P j))
    (O : Operator D) (hO : O ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (rho : Fin s → Operator D) :
    seedDependentMixedExpectedQueries p P hP O hO rho =
      ∑ j, p.prob j * mixedExpectedQueries O (P j) (rho j)
  := seed_dependent_mixed_expected_average p P hP O hO rho

-- Frozen complete type: seed_dependent_mixed_mass_one
example (p : FinDist (Fin s))
    (P : Fin s → ObservedCircuit (Fin D)) (hP : ∀ j, observedWellFormed (P j))
    (O : Operator D) (hO : O ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (rho : Fin s → Operator D) (hrho : ∀ j, IsDensityOperator (rho j)) :
    seedDependentMixedEventMass p P hP O hO rho (fun _ _ => True) = 1
  := seed_dependent_mixed_mass_one p P hP O hO rho hrho

-- Frozen complete type: seed_dependent_mixed_simulation
example {d s : ℕ} (k : ℕ)
    (p : FinDist (Fin s)) (P : Fin s → ObservedCircuit (Fin (d*k)))
    (hP : ∀ j, observedWellFormed (P j))
    (rho : Fin s → Operator (d*k)) (hrho : ∀ j, IsDensityOperator (rho j)) :
    ∃ S : ObservedCircuit (Fin (d*((k*(d*k))*s))),
    ∃ phi : Qatlib.Foundations.PureStateMath.QState (Fin (d*((k*(d*k))*s))),
      observedWellFormed S ∧ Qatlib.Foundations.PureStateMath.Normalized phi ∧
      observedQueryBudget S = Finset.univ.sup (fun j => observedQueryBudget (P j)) ∧
      ∀ (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ),
        (∀ E : Fin s → List (ℕ×ℕ) → Prop,
          observedEventMass (amplitudeOracleLift ((k*(d*k))*s) U) S phi
            (fun t => seedObservedEvent (fun j _ rec => decide (E j rec))
              t.accepted t.outcomes) =
          seedDependentMixedEventMass p P hP (amplitudeOracleLift k U)
            (amplitude_oracle_lift_unitary k U hU) rho E) ∧
        expectedObservedQueries (amplitudeOracleLift ((k*(d*k))*s) U) S phi =
          seedDependentMixedExpectedQueries p P hP (amplitudeOracleLift k U)
            (amplitude_oracle_lift_unitary k U hU) rho
  := seed_dependent_mixed_simulation k p P hP rho hrho

-- Frozen complete type: seed_dependent_mixed_combined_lower
example {d s : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (p : FinDist (Fin s)) (P : Fin s → ObservedCircuit (Fin (d*k)))
    (hP : ∀ j, observedWellFormed (P j)) (N : ℕ)
    (hN : ∀ j, observedQueryBudget (P j) ≤ N)
    (rho : Fin s → Operator (d*k)) (hrho : ∀ j, IsDensityOperator (rho j))
    (decode : Fin s → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, ∀ hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (2/3:ℝ) ≤ seedDependentMixedEventMass p P hP (amplitudeOracleLift k U)
        (amplitude_oracle_lift_unitary k U hU) rho
        (fun j rec => |decode j rec-poissonBlockAmplitude Pi v U| ≤ epsilon)) :
    max ((1-beta)/(12*epsilon))
      (poissonAllRankLowerConstant alpha beta * min (d:ℝ) (1/epsilon^2)) ≤ (N:ℝ)
  := seed_dependent_mixed_combined_lower Pi hPi h0 h1 alpha beta epsilon ha hab hb he hew v hv k p P hP N hN rho hrho decode hsuccess

-- Concrete semantic consumers below, before final contract audit.


private noncomputable def fixtureLaw : FinDist (Fin 3) where
  prob := fun j => if j.val = 0 then 9/25 else if j.val = 1 then 16/25 else 0
  nonneg := fun _ => by split_ifs <;> norm_num
  sum_one := by norm_num [Fin.sum_univ_succ]

private noncomputable def fixtureState (j : Fin 3) : Qatlib.Foundations.PureStateMath.QState (Fin 2) :=
  if j.val = 0 then Qatlib.Foundations.PureStateMath.Ket 0 else Qatlib.Foundations.PureStateMath.Ket 1

private def fixtureReadout : ObservedCircuit (Fin 2) :=
  .measure 2 id (fun _ => .halt false)

private def fixtureProgram (j : Fin 3) : ObservedCircuit (Fin 2) :=
  if j.val = 2 then .step .query (.step .query (.step .query (.step .query
    (.step .query (.step .query (.step .query fixtureReadout)))))) else fixtureReadout

private def fixtureEvent (j : Fin 3) (_ : Bool) (rec : List (ℕ×ℕ)) : Bool :=
  match rec with
  | [] => false
  | (_,b)::_ => decide (b = if j.val = 0 then 0 else 1)

private theorem fixtureEventMass (j : Fin 3) :
    observedEventMass (1 : Operator 2) (fixtureProgram j) (fixtureState j)
      (fun t => fixtureEvent j t.accepted t.outcomes) = 1 := by
  fin_cases j <;> norm_num [fixtureProgram,fixtureReadout,fixtureState,
    fixtureEvent,observedEventMass,observedTraces,List.ofFn_succ,collapse_apply,
    branchMass,Qatlib.Foundations.PureStateMath.MeasureProb,BornProb,Qatlib.Foundations.PureStateMath.Ket,Fin.sum_univ_succ,applyGate_one]

-- Correlation makes each initial state agree with its own subsequent readout.
example : observedEventMass (TensorGate (1 : Operator 2) (1 : Operator 3))
    (seedObservedProgram fixtureProgram) (seedDependentInput fixtureLaw fixtureState)
    (fun t => seedObservedEvent fixtureEvent t.accepted t.outcomes) = 1 := by
  rw [seedDependentInput_event]
  simp only [fixtureEventMass,mul_one]
  exact fixtureLaw.sum_one

example : Qatlib.Foundations.PureStateMath.Normalized (seedDependentInput fixtureLaw fixtureState) := by
  apply seedDependentInput_normalized
  intro j
  unfold fixtureState
  split_ifs <;> exact normalized_ket _

-- The zero-weight longest seed remains a real structural branch.
example : fixtureLaw.prob 2 = 0 ∧ observedQueryBudget (fixtureProgram 2) = 7 := by
  constructor
  · norm_num [fixtureLaw, show (2 : Fin 3) ≠ 0 from by decide,
      show (2 : Fin 3) ≠ 1 from by decide]
  · decide

example : observedQueryBudget (seedObservedProgram fixtureProgram) = 7 := by
  rw [seedObservedProgram_budget]
  decide

-- The same actual execution pays zero expected queries while retaining cap 7.
example : expectedObservedQueries (TensorGate (1 : Operator 2) (1 : Operator 3))
    (seedObservedProgram fixtureProgram) (seedDependentInput fixtureLaw fixtureState) = 0 := by
  rw [seedDependentInput_expected]
  norm_num [fixtureLaw,Fin.sum_univ_succ,fixtureProgram,fixtureReadout,
    expectedObservedQueries_eq_sum,observedTraces,List.ofFn_succ]

-- Total fallback cannot be replaced by equality of arbitrary malformed events.
example : seedAmplitudeDecode (fun (_ : Fin 3) _ => 1) [] = 0 := rfl

private noncomputable def halfLaw : FinDist (Fin 2) where
  prob := fun _ => 1/2
  nonneg := fun _ => by norm_num
  sum_one := by norm_num [Fin.sum_univ_succ]

private noncomputable def mixedFamily (j : Fin 2) : Operator 2 :=
  if j.val = 0 then outerProduct (Qatlib.Foundations.PureStateMath.Ket 0) else Matrix.diagonal (fun _ => (1/2 : ℂ))

private theorem mixedFamily_density (j : Fin 2) : IsDensityOperator (mixedFamily j) := by
  unfold mixedFamily
  split_ifs
  · exact isDensityOperator_outerProduct (normalized_ket 0)
  · constructor
    · exact Matrix.PosSemidef.diagonal (fun _ => by norm_num [Complex.le_def])
    · norm_num [Matrix.trace,Fin.sum_univ_succ]

-- Different initial density matrices, including a genuine mixed state, feed the
-- original alpha=1/4,beta=3/4,epsilon=1/128 guarantee and force at least 3 queries.
example (P : Fin 2 → ObservedCircuit (Fin (2*1)))
    (hP : ∀ j, observedWellFormed (P j)) (N : ℕ)
    (hN : ∀ j, observedQueryBudget (P j) ≤ N)
    (decode : Fin 2 → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator 2, ∀ hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ,
      (1/4:ℝ) ≤ poissonBlockAmplitude (Matrix.diagonal ![1,0]) (Qatlib.Foundations.PureStateMath.Ket 0) U →
      poissonBlockAmplitude (Matrix.diagonal ![1,0]) (Qatlib.Foundations.PureStateMath.Ket 0) U ≤ (3/4:ℝ) →
      (2/3:ℝ) ≤ seedDependentMixedEventMass halfLaw P hP (amplitudeOracleLift 1 U)
        (amplitude_oracle_lift_unitary 1 U hU) mixedFamily
        (fun j rec => |decode j rec-poissonBlockAmplitude (Matrix.diagonal ![1,0]) (Qatlib.Foundations.PureStateMath.Ket 0) U| ≤ (1/128:ℝ))) :
    3 ≤ N := by
  have hPi : IsOrthogonalProjector (Matrix.diagonal ![1,0] : Operator 2) := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_succ]
  have h0 : (Matrix.diagonal ![1,0] : Operator 2) ≠ 0 := by
    intro h
    have hh := congrFun (congrFun h 0) 0
    norm_num at hh
  have h1 : (Matrix.diagonal ![1,0] : Operator 2) ≠ 1 := by
    intro h
    have hh := congrFun (congrFun h 1) 1
    norm_num at hh
  have h := seed_dependent_mixed_combined_lower (Matrix.diagonal ![1,0]) hPi h0 h1
    (1/4) (3/4) (1/128) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Qatlib.Foundations.PureStateMath.Ket 0) (normalized_ket 0) 1
    halfLaw P hP N hN mixedFamily mixedFamily_density decode hsuccess
  have hh := (le_max_left _ _).trans h
  norm_num at hh
  have h2 : (2:ℝ) < (N:ℝ) := by linarith
  have : 2 < N := by exact_mod_cast h2
  omega

#print axioms Qatlib.Concepts.AdversaryBounds.AdvDuality.seedDependentInput_event
#print axioms Qatlib.Concepts.AdversaryBounds.AdvDuality.seedDependentInput_expected
#print axioms seed_dependent_mixed_simulation
#print axioms seed_dependent_mixed_combined_lower
end Qatlib.Tests.InverseFreeSeedDependentMixedRegression
