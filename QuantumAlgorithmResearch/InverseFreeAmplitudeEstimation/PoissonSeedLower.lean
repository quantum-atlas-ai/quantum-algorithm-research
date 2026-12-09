import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonMixedLower
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonSeedMixedBridge
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Finite randomized native-mixed original-amplitude lower bound

One initial density matrix and one finite seed law are fixed before U. The
randomized Kraus event is compiled to a first seed measurement of a purified
input; neither correctness nor an inexpensive branch is selected seedwise.
The original maximum budget includes zero-weight seeds and impossible histories.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical ComplexOrder

/-- The original randomized mixed-state instrument obeys the same dimension bound. -/
theorem poisson_seed_mixed_uniform_query_lower {d s : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (p : FinDist (Fin s)) (P : Fin s → ObservedCircuit (Fin (d*k)))
    (hP : ∀ j, observedWellFormed (P j)) (N : ℕ)
    (hN : ∀ j, observedQueryBudget (P j) ≤ N)
    (rho : Operator (d*k)) (hrho : IsDensityOperator rho)
    (decode : Fin s → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, ∀ hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (2/3:ℝ) ≤ amplitudeSeedEventMass p P hP (amplitudeOracleLift k U)
        (amplitude_oracle_lift_unitary k U hU) rho
        (fun j rec => |decode j rec-poissonBlockAmplitude Pi v U| ≤ epsilon)) :
    poissonAllRankLowerConstant alpha beta * min (d:ℝ) (1/epsilon^2) ≤ (N:ℝ) := by
  obtain ⟨psi,hpsi,hmarg⟩ := density_purification_normalized rho hrho
  let e := amplitudePurificationEquiv d k (d*k)
  let psi' := relabelState e psi
  let R := fun j => relabelObserved e (liftObservedEnvironment (E := Fin (d*k)) (P j))
  have hR : ∀ j, observedWellFormed (R j) := fun j =>
    relabelObserved_wellFormed e _ (liftObservedEnvironment_wellFormed (P j) (hP j))
  have hpsi' : Qatlib.Foundations.PureStateMath.Normalized psi' := normalized_relabelState e hpsi
  have hbranch (U : Operator d) (j : Fin s) (E : Bool → List (ℕ×ℕ) → Bool) :
      observedEventMass (amplitudeOracleLift (k*(d*k)) U) (R j) psi'
        (fun t => E t.accepted t.outcomes) =
      mixedObservedEventMass (amplitudeOracleLift k U) (P j) rho E := by
    dsimp only [R,psi',e]
    rw [← amplitude_purification_oracle k (d*k) U,
      relabelObserved_event (event := E), observed_purification_event (event := E), hmarg]
  let f := amplitudePurificationEquiv d (k*(d*k)) s
  let S := relabelObserved f (seedObservedProgram R)
  let phi := relabelState f (seedObservedInput p psi')
  have hS : observedWellFormed S := relabelObserved_wellFormed f _
    (seedObservedProgram_wellFormed R hR)
  have hphi : Qatlib.Foundations.PureStateMath.Normalized phi := normalized_relabelState f
    (seedObservedInput_normalized p psi' hpsi')
  have h := poisson_allRank_uniform_query_lower Pi hPi h0 h1
    alpha beta epsilon ha hab hb he hew v hv ((k*(d*k))*s) S hS phi hphi
    (seedAmplitudeDecode decode) (by
      intro U hU hlo hhi
      let E := fun (j : Fin s) (_ : Bool) (rec : List (ℕ×ℕ)) =>
        decide (|decode j rec-poissonBlockAmplitude Pi v U| ≤ epsilon)
      have hs := hsuccess U hU hlo hhi
      rw [amplitude_seed_event_eq_mixed] at hs
      have hgood : (2/3:ℝ) ≤
          observedEventMass (amplitudeOracleLift ((k*(d*k))*s) U) S phi
            (fun t => seedObservedEvent E t.accepted t.outcomes) := by
        dsimp only [S,phi,f]
        rw [← amplitude_purification_oracle (k*(d*k)) s U,
          relabelObserved_event (event := seedObservedEvent E), seedObservedProgram_event]
        simp_rw [hbranch]
        exact hs
      apply hgood.trans (observedEventMass_mono _ S phi _ _ ?_)
      intro t _ ht
      apply decide_eq_true
      exact seed_amplitude_event_sound decode (poissonBlockAmplitude Pi v U)
        epsilon t.accepted t.outcomes ht)
  have hcap : observedQueryBudget S ≤ N := by
    dsimp only [S,R]
    rw [relabelObserved_budget, seedObservedProgram_budget]
    apply Finset.sup_le
    intro j _
    simpa only [relabelObserved_budget, liftObservedEnvironment_budget] using hN j
  exact h.trans (by exact_mod_cast hcap)

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
