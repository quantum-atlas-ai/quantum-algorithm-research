import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonSeedLower
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeExpectedLower
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # A single pure simulation of the original randomized mixed estimator
The witness is chosen before the oracle, target value and error. Original
Kraus event masses are retained by event inclusion, and expected query cost
is exactly preserved. The extra registers are identity workspace only. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical ComplexOrder

/-- Produce one physical program and report for all original oracle executions. -/
theorem amplitude_seed_pure_simulation {d s : ℕ} (k : ℕ)
    (p : FinDist (Fin s)) (P : Fin s → ObservedCircuit (Fin (d*k)))
    (hP : ∀ j, observedWellFormed (P j))
    (rho : Operator (d*k)) (hrho : IsDensityOperator rho)
    (decode : Fin s → List (ℕ×ℕ) → ℝ) :
    ∃ (l : ℕ) (R : ObservedCircuit (Fin (d*l))) (phi : Qatlib.Foundations.PureStateMath.QState (Fin (d*l)))
      (report : List (ℕ×ℕ) → ℝ), observedWellFormed R ∧ Qatlib.Foundations.PureStateMath.Normalized phi ∧
      observedQueryBudget R = Finset.univ.sup (fun j => observedQueryBudget (P j)) ∧
      (∀ (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (a eps : ℝ),
        amplitudeSeedEventMass p P hP (amplitudeOracleLift k U)
          (amplitude_oracle_lift_unitary k U hU) rho
          (fun j rec => |decode j rec-a| ≤ eps) ≤
        observedEventMass (amplitudeOracleLift l U) R phi
          (fun t => decide (|report t.outcomes-a| ≤ eps))) ∧
      (∀ (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ),
        expectedObservedQueries (amplitudeOracleLift l U) R phi =
        amplitudeSeedExpectedQueries p P hP (amplitudeOracleLift k U)
          (amplitude_oracle_lift_unitary k U hU) rho) := by
  obtain ⟨psi,hpsi,hmarg⟩ := density_purification_normalized rho hrho
  let e := amplitudePurificationEquiv d k (d*k)
  let psi' := relabelState e psi
  let T := fun j => relabelObserved e (liftObservedEnvironment (E := Fin (d*k)) (P j))
  have hT : ∀ j, observedWellFormed (T j) := fun j =>
    relabelObserved_wellFormed e _ (liftObservedEnvironment_wellFormed (P j) (hP j))
  have hpsi' : Qatlib.Foundations.PureStateMath.Normalized psi' := normalized_relabelState e hpsi
  have hbranch (U : Operator d) (j : Fin s) (E : Bool → List (ℕ×ℕ) → Bool) :
      observedEventMass (amplitudeOracleLift (k*(d*k)) U) (T j) psi'
        (fun t => E t.accepted t.outcomes) =
      mixedObservedEventMass (amplitudeOracleLift k U) (P j) rho E := by
    dsimp only [T,psi',e]
    rw [← amplitude_purification_oracle k (d*k) U,
      relabelObserved_event (event := E), observed_purification_event (event := E), hmarg]
  have hcost (U : Operator d) (j : Fin s) :
      expectedObservedQueries (amplitudeOracleLift (k*(d*k)) U) (T j) psi' =
      mixedExpectedQueries (amplitudeOracleLift k U) (P j) rho := by
    dsimp only [T,psi',e]
    rw [← amplitude_purification_oracle k (d*k) U,
      relabelObserved_expected, observed_purification_expected, hmarg]
  let f := amplitudePurificationEquiv d (k*(d*k)) s
  let S := relabelObserved f (seedObservedProgram T)
  let phi := relabelState f (seedObservedInput p psi')
  have hS : observedWellFormed S := relabelObserved_wellFormed f _
    (seedObservedProgram_wellFormed T hT)
  have hphi : Qatlib.Foundations.PureStateMath.Normalized phi := normalized_relabelState f
    (seedObservedInput_normalized p psi' hpsi')
  refine ⟨(k*(d*k))*s,S,phi,seedAmplitudeDecode decode,hS,hphi,?_,?_,?_⟩
  · dsimp only [S,T]
    simp only [relabelObserved_budget, seedObservedProgram_budget, liftObservedEnvironment_budget]
  · intro U hU a eps
    let E := fun (j : Fin s) (_ : Bool) (rec : List (ℕ×ℕ)) => decide (|decode j rec-a| ≤ eps)
    have havg : observedEventMass (amplitudeOracleLift ((k*(d*k))*s) U) S phi
        (fun t => seedObservedEvent E t.accepted t.outcomes) =
        amplitudeSeedEventMass p P hP (amplitudeOracleLift k U)
          (amplitude_oracle_lift_unitary k U hU) rho
          (fun j rec => |decode j rec-a| ≤ eps) := by
      dsimp only [S,phi,f]
      rw [← amplitude_purification_oracle (k*(d*k)) s U,
        relabelObserved_event (event := seedObservedEvent E), seedObservedProgram_event]
      simp_rw [hbranch]
      exact (amplitude_seed_event_eq_mixed p P hP _ _ rho _).symm
    rw [← havg]
    apply observedEventMass_mono
    intro t _ ht
    apply decide_eq_true
    exact seed_amplitude_event_sound decode a eps t.accepted t.outcomes ht
  · intro U hU
    dsimp only [S,phi,f]
    rw [← amplitude_purification_oracle (k*(d*k)) s U,
      relabelObserved_expected, seedObservedProgram_expected, amplitude_seed_expected_eq_average]
    simp_rw [hcost]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
