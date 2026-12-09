import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonQuerySafety
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonClockMixture
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # A produced finite source with safe actual query visits

One source serves every finite visible program. A structural query cap supplies
actual no-wrap support, while the sum of unnormalized visit masses is exactly
the original once-sampled ensemble's expected query count. No support, product
law or execution-correctness certificate is supplied by the caller.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical

/-- The same produced source supplies events, true visit costs and node safety. -/
theorem poisson_safe_source_visits (N : ℕ) (s : ℝ) (hs : |s| ≤ 1) :
    ∃ (p : FinDist (Fin (N+2))) (z : Fin (N+2) → ℂ),
      (∀ j, ‖z j‖=1) ∧
      (∀ a b : ℕ, a ≤ N+1 → b ≤ N+1 →
        (∑ j, (p.prob j:ℂ)*star (z j^a)*z j^b)=(s:ℂ)^(a-b+(b-a))) ∧
      ∀ (n d : ℕ) (select : Fin d → Option (Fin n))
        (P : ObservedCircuit (Fin d)), observedWellFormed P →
        observedQueryBudget P ≤ N+1 → ∀ psi : Qatlib.Foundations.PureStateMath.QState (Fin d),
        (∀ v ∈ observedQueryVisits (poissonSelectedClock select (poissonClock N s))
          (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
          (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2))))),
          v.1 < observedQueryBudget P ∧ PoissonSupport v.1 v.2 ∧ PoissonNoWrap v.2) ∧
        (((observedQueryVisits (poissonSelectedClock select (poissonClock N s))
          (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
          (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2)))))).map
          (fun v => branchMass v.2)).sum =
          ∑ omega : Fin n → Fin (N+2), p.probOf omega *
            expectedObservedQueries (poissonSelectedPhase select z omega) P psi) ∧
        ∀ event : Bool → List (ℕ × ℕ) → Bool,
          observedEventMass (poissonSelectedClock select (poissonClock N s))
            (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
            (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2)))))
            (fun t => event t.accepted t.outcomes) =
          ∑ omega : Fin n → Fin (N+2), p.probOf omega *
            observedEventMass (poissonSelectedPhase select z omega) P psi
              (fun t => event t.accepted t.outcomes) := by
  obtain ⟨p,z,hz,hm,hstats⟩ := poisson_clock_source_statistics N s hs
  refine ⟨p,z,hz,hm,?_⟩
  intro n d select P hP hcap psi
  refine ⟨fun v hv => poisson_actual_query_safety s select P hcap psi v hv, ?_,
    (hstats n d select P psi).2⟩
  rw [poisson_actual_visit_cost s hs select P hP psi]
  exact (hstats n d select P psi).1

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
