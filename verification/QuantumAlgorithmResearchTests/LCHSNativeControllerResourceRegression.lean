import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerFrozenResources
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! Independent full-type consumer of G110's exact capped fuel and every
prefix at that fuel. This does not certify observation law or paid dataflow. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
namespace Qatlib.Tests.NativeControllerResource
open Matrix Turing
open QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController

open scoped Classical

def FrozenResourceExpected : Prop :=
  ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
  ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n)
    (B : Matrix (Reg n) (Reg n) ℂ) (X : Operator (HybridController.Dimension n)),
  let schedule := (computedRawSchedule A Ω T E Z).value
  let H := 1+NativeWord.budgetParameter A Ω T E Z n p q i₀ (2^schedule.windowBits-1)
  let fuel := C*(schedule.retryFuel+1)*H^16
  let first := HybridController.initial lowered (HybridController.inputBits A Ω T E Z n p q i₀) n X
  (∀ e∈HybridController.run lowered B fuel first,
    (e.last.stop=.success ∨ e.last.stop=.failure) ∧
    (∀ bank,e.last.classical.stk bank=[]) ∧ e.charge.classical≤C*H^16) ∧
  ∀ j≤fuel,∀ e∈HybridController.run lowered B j first,
    HybridController.storedBits e.last.classical≤C*H^16

theorem frozen_resource_expected : FrozenResourceExpected := by
  obtain ⟨C,hC,hAll⟩ := FrozenResources.original_frozen_resources
  refine ⟨C,hC,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 n p q i₀ B X
  obtain ⟨hFinal,hPrefix⟩ := hAll A Ω T E Z ha haw he he1 hz hz1 n p q i₀ B X
  constructor
  · intro e hMem
    obtain ⟨hFinish,hCost⟩ := hFinal e hMem
    exact ⟨hFinish.1,hFinish.2,hCost⟩
  · exact hPrefix

#print axioms frozen_resource_expected
end Qatlib.Tests.NativeControllerResource
