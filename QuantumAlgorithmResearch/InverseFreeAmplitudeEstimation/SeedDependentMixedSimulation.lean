import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedSeedDependentInput
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.SeedDependentMixedModel
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonMixedLower
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! A single real measured-seed program simulates the original finite randomized
mixed family with seed-dependent initial densities. Initial reference and seed
registers enlarge only identity workspace. Every object is chosen before U.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical ComplexOrder

/-- Produce an actual pure-input program, retaining every original event and
unconditional expected cost. The structural cap retains zero-weight branches. -/
theorem seed_dependent_mixed_simulation {d s : ℕ} (k : ℕ)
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
            (amplitude_oracle_lift_unitary k U hU) rho := by
  choose psi hpsi hmarg using fun j => density_purification_normalized (rho j) (hrho j)
  let e := amplitudePurificationEquiv d k (d*k)
  let psi' := fun j => relabelState e (psi j)
  let R := fun j => relabelObserved e (liftObservedEnvironment (E := Fin (d*k)) (P j))
  have hR : ∀ j, observedWellFormed (R j) := fun j =>
    relabelObserved_wellFormed e _ (liftObservedEnvironment_wellFormed (P j) (hP j))
  have hpsi' : ∀ j, Qatlib.Foundations.PureStateMath.Normalized (psi' j) := fun j => normalized_relabelState e (hpsi j)
  have hbranch (U : Operator d) (j : Fin s) (E : Bool → List (ℕ×ℕ) → Bool) :
      observedEventMass (amplitudeOracleLift (k*(d*k)) U) (R j) (psi' j)
        (fun t => E t.accepted t.outcomes) =
      mixedObservedEventMass (amplitudeOracleLift k U) (P j) (rho j) E := by
    dsimp only [R,psi',e]
    rw [← amplitude_purification_oracle k (d*k) U,
      relabelObserved_event (event := E), observed_purification_event (event := E), hmarg]
  have hcost (U : Operator d) (j : Fin s) :
      expectedObservedQueries (amplitudeOracleLift (k*(d*k)) U) (R j) (psi' j) =
      mixedExpectedQueries (amplitudeOracleLift k U) (P j) (rho j) := by
    dsimp only [R,psi',e]
    rw [← amplitude_purification_oracle k (d*k) U,
      relabelObserved_expected, observed_purification_expected, hmarg]
  let f := amplitudePurificationEquiv d (k*(d*k)) s
  let S := relabelObserved f (seedObservedProgram R)
  let phi := relabelState f (seedDependentInput p psi')
  refine ⟨S,phi,relabelObserved_wellFormed f _ (seedObservedProgram_wellFormed R hR),
    normalized_relabelState f (seedDependentInput_normalized p psi' hpsi'),?_,?_⟩
  · simp only [S,R,relabelObserved_budget,seedObservedProgram_budget,liftObservedEnvironment_budget]
  · intro U hU
    constructor
    · intro E
      dsimp only [S,phi,f]
      rw [← amplitude_purification_oracle (k*(d*k)) s U,
        relabelObserved_event (event := seedObservedEvent (fun j _ rec => decide (E j rec))),
        seedDependentInput_event, seed_dependent_mixed_event_average]
      exact Finset.sum_congr rfl (fun j _ => congrArg (fun x : ℝ => p.prob j * x)
        (hbranch U j (fun _ rec => decide (E j rec))))
    · dsimp only [S,phi,f]
      rw [← amplitude_purification_oracle (k*(d*k)) s U,
        relabelObserved_expected,seedDependentInput_expected,
        seed_dependent_mixed_expected_average]
      simp_rw [hcost]
end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
