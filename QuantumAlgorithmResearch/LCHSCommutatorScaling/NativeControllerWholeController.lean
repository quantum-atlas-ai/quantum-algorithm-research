import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerFrozenStability
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerFrozenResources
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerLoopObservation
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerLoopTrace
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerObservationTransport
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Papers.QAOAScaling23.BudgetPrefix.Executor
open Qatlib.Papers.QAOAScaling23.BudgetPrefix
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! Assemble only the original frozen controller contract. Eventual laws are
transported back to the SAME actual stopped fuel; their existential bounds
are not absorbed into a new complexity assumption. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.WholeController
open Matrix Turing

open scoped Classical BigOperators
attribute [local irreducible] computedRawSchedule NativeWord.expectedOps NativeWord.expectedOutput

theorem capped_controller_specification : HybridController.CappedControllerSpecification lowered := by
  obtain ⟨C,hC,hResource⟩ := FrozenResources.original_frozen_resources
  refine ⟨C,hC,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 n p q i₀ B hB hPQ
  dsimp only
  let schedule := (computedRawSchedule A Ω T E Z).value
  let w := schedule.windowBits
  let cap := schedule.retryFuel
  let H := NativeWord.budgetParameter A Ω T E Z n p q i₀ (2^w-1)+1
  let fuel := C*(cap+1)*H^16
  let first := fun X : Operator (HybridController.Dimension n) =>
    HybridController.initial lowered (HybridController.inputBits A Ω T E Z n p q i₀) n X
  have hResources (X : Operator (HybridController.Dimension n)) :
      (∀ e∈HybridController.run lowered B fuel (first X),
        LoopContinuation.Finished e.last ∧ e.charge.classical≤C*H^16) ∧
      ∀ j≤fuel,∀ e∈HybridController.run lowered B j (first X),
        HybridController.storedBits e.last.classical≤C*H^16 := by
    simpa only [TrialResources.maximalBudget,NativeInitialized.windowBits,Nat.add_comm 1]
      using hResource A Ω T E Z ha haw he he1 hz hz1 n p q i₀ B X
  have hStopped (X : Operator (HybridController.Dimension n)) :
      ∀ e∈HybridController.run lowered B fuel (first X),e.last.stop≠.running := by
    intro e he
    rcases ((hResources X).1 e he).1.1 with hs|hs <;> simp [hs]
  have hLaw (X : Operator (HybridController.Dimension n)) :
      ∀ o,HybridController.outputOperator (HybridController.run lowered B fuel (first X)) o=
        HybridController.referenceOutput (HybridController.reference A Ω T E Z n p q i₀ B cap X) o := by
    obtain ⟨budget,receipts,hStable,_hFinished,hOutput⟩ :=
      LoopObservation.original_input_stable_observation A Ω T E Z ha haw he he1 hz hz1 n p q i₀ B X
    rw [HybridController.Frontier.FrozenStability.eventual_list_at_stopped_fuel
      lowered B fuel budget (first X) receipts hStable (hStopped X)]
    exact hOutput
  have hTrace (X : Operator (HybridController.Dimension n)) :
      ∀ e∈HybridController.run lowered B fuel (first X),
        LoopContinuation.Finished e.last ∧ LoopTrace.CompleteTrace A Ω T E Z n p q i₀ e.events := by
    apply HybridController.Frontier.FrozenStability.eventual_property_at_stopped_fuel
      lowered B fuel (first X) _
      (LoopTrace.original_input_stabilizes A Ω T E Z ha haw he he1 hz hz1 n p q i₀ B X)
      (hStopped X)
  refine ⟨?_,?_,?_⟩
  · intro X
    refine ⟨hLaw X,?_,?_,?_,?_,?_⟩
    · intro e he
      exact ((hResources X).1 e he).1.1
    · intro e he
      exact ((hResources X).1 e he).1.2
    · intro e he
      exact (hTrace X e he).2.2.1
    · intro e he
      exact (hTrace X e he).2.1
    · intro e he
      exact ((hResources X).1 e he).2.trans (by
        change C*H^16≤C*(cap+1)*H^16
        apply Nat.mul_le_mul_right
        rw [Nat.mul_add,Nat.mul_one]
        omega)
  · intro X j hj e he
    exact (hResources X).2 j hj e he
  · intro ρ
    have hDensity := ObservationTransport.original_density_consequences_of_observation_law
      A Ω T E Z ha haw he he1 hz hz1 n p q i₀ B hB hPQ fuel (C*H^16) ρ
      (hLaw ρ.val) (fun e he => ((hResources ρ.val).1 e he).2)
    exact ⟨hDensity.2.2.1,hDensity.2.2.2⟩

theorem whole_controller_specification : NativeController.Specification := by
  exact ⟨NativeChronology.Parser.parser_execution,capped_controller_specification⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.WholeController
