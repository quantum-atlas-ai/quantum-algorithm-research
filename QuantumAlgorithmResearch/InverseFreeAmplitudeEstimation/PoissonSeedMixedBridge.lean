import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeAdaptiveLower
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedPurification
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedSeedCompiler
import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardHybrid.PaidCoarse.ObservedRisk
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-! # Original randomized instrument and its compiled report

The seed average follows from the existing randomized Kraus instrument. The
classical decoder reads the first actual seed record and then the original
history. No individual seed is assumed successful, and malformed records have
a total default without being silently discarded from the actual execution.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical

/-- The actual randomized instrument is the average of original mixed events. -/
theorem amplitude_seed_event_eq_mixed {d : ℕ} {J : Type}
    [Fintype J] [DecidableEq J] (p : FinDist J)
    (P : J → ObservedCircuit (Fin d)) (hP : ∀ j, observedWellFormed (P j))
    (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (rho : Operator d) (E : J → List (ℕ×ℕ) → Prop) :
    amplitudeSeedEventMass p P hP U hU rho E =
      ∑ j, p.prob j * mixedObservedEventMass U (P j) rho
        (fun _ rec => decide (E j rec)) := by
  rw [amplitude_seed_event_eq_average]
  simp only [Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation, mixedObservedEventMass,
    mul_ite, mul_one, mul_zero, decide_eq_true_eq]

/-- Total history-only report after the physical seed measurement. -/
noncomputable def seedAmplitudeDecode {s : ℕ}
    (decode : Fin s → List (ℕ×ℕ) → ℝ) (rec : List (ℕ×ℕ)) : ℝ :=
  match rec with
  | [] => 0
  | (_,j)::rest => if h : j < s then decode ⟨j,h⟩ rest else 0

/-- A successful compiled seed event is a successful total scalar report. -/
theorem seed_amplitude_event_sound {s : ℕ}
    (decode : Fin s → List (ℕ×ℕ) → ℝ) (a epsilon : ℝ)
    (acc : Bool) (rec : List (ℕ×ℕ)) :
    seedObservedEvent (fun j _ r => decide (|decode j r-a| ≤ epsilon)) acc rec = true →
      |seedAmplitudeDecode decode rec-a| ≤ epsilon := by
  cases rec with
  | nil => simp [seedObservedEvent]
  | cons head rest =>
    rcases head with ⟨n,j⟩
    by_cases hj : j < s
    · simpa [seedObservedEvent, seedAmplitudeDecode, hj]
    · simp [seedObservedEvent, hj]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
