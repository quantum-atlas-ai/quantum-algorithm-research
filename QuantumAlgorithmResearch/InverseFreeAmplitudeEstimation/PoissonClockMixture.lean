import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonClockExecution
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedHiddenMixture
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.QueryComplexity.Amplification
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # Actual finite Poisson ensemble statistics

One compatible spectral source works for every finite observed tree and every
coherent selector. Clock execution equals the once-sampled table average of the
original visible execution, for both events and actual query costs. No success
conditioning, hidden-table readout, depth restriction, or supplied execution
certificate enters the statement. Small-defect estimates remain separate.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical

/-- Produce the finite source and its whole-program event and cost identities. -/
theorem poisson_clock_source_statistics (N : ℕ) (s : ℝ) (hs : |s| ≤ 1) :
    ∃ (p : FinDist (Fin (N+2))) (z : Fin (N+2) → ℂ),
      (∀ j, ‖z j‖=1) ∧
      (∀ a b : ℕ, a ≤ N+1 → b ≤ N+1 →
        (∑ j, (p.prob j:ℂ)*star (z j^a)*z j^b)=(s:ℂ)^(a-b+(b-a))) ∧
      ∀ (n d : ℕ) (select : Fin d → Option (Fin n))
        (P : ObservedCircuit (Fin d)) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)),
        (expectedObservedQueries (poissonSelectedClock select (poissonClock N s))
          (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
          (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2)))))) =
          (∑ omega : Fin n → Fin (N+2), p.probOf omega *
            expectedObservedQueries (poissonSelectedPhase select z omega) P psi) ∧
        ∀ event : Bool → List (ℕ × ℕ) → Bool,
          observedEventMass (poissonSelectedClock select (poissonClock N s))
            (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
            (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2)))))
            (fun t => event t.accepted t.outcomes) =
          ∑ omega : Fin n → Fin (N+2), p.probOf omega *
            observedEventMass (poissonSelectedPhase select z omega) P psi
              (fun t => event t.accepted t.outcomes) := by
  obtain ⟨W,z,gamma,p,hW,hz,hgamma,hp,hnorm,hprep,hCW,hm,hweights,hexec⟩ :=
    poisson_spectral_execution_source N s hs
  refine ⟨p,z,hz,hm,?_⟩
  intro n d select P psi
  have hw (omega : Fin n → Fin (N+2)) :
      Complex.normSq (poissonTableState n gamma omega) = p.probOf omega := by
    rw [Complex.normSq_eq_norm_sq]
    exact hweights n omega
  refine ⟨?_,?_⟩
  · rw [(hexec n d select P psi).2, observed_hiddenTable_expected_average]
    simp_rw [hw]
  · intro event
    have hstart : ApplyGate (TensorGate (1 : Operator d) (poissonTableBasis n W))
        (TensorState psi (poissonTableState n gamma)) =
        TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2)))) := by
      rw [applyGate_tensorGate, applyGate_one, poisson_table_basis_state]
      change TensorState psi (PiTensorState (fun _ : Fin n => W *ᵥ gamma)) = _
      rw [hprep, piTensorState_const_ket]
    have he := observed_environment_event_mass (poissonTableBasis n W)
      (poisson_table_basis_unitary n W hW)
      (poissonSelectedClock select (poissonClock N s))
      (hiddenTableOracle (poissonSelectedPhase select z))
      (poisson_selected_clock_intertwining select _ W z hCW) P
      (TensorState psi (poissonTableState n gamma)) event
    rw [hstart] at he
    rw [he, observed_hiddenTable_event_average]
    simp_rw [hw]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
