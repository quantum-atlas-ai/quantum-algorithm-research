import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWordLoader
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWordResources
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerSource
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerVerification
set_option backward.isDefEq.respectTransparency false
/-! One compiled run performs original input parsing, schedule generation,
the paid field loader and the existing complete G96 data program. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWord
open BitStackMacro RawScheduleProducer
attribute [local irreducible] computedRawSchedule

theorem complete_prepared_source_execution :
    ∃ C : ℕ, 0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
      0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
      0<Z.value → Z.value<1 →
      let r := (computedRawSchedule A Ω T E Z).value
      let L := A.bits+Ω.bits+T.bits+E.bits+Z.bits
      let W := L+r.frequencyBits+1
      let fuel := C*W^5
      bitStackRun program fuel (initial A Ω T E Z)=final A Ω T E Z ∧
      program (final A Ω T E Z).pc=.halt ∧
      (∀ extra, bitStackRun program (fuel+extra) (initial A Ω T E Z)=final A Ω T E Z) ∧
      (∀ j, (bitStackRun program j (initial A Ω T E Z)).tapes 190=[]) ∧
      (∀ j, j≤fuel → bitStackStoredBits (bitStackRun program j (initial A Ω T E Z))
        ≤2*L+10+fuel) := by
  obtain ⟨D,_,hproducer⟩ := complete_source_execution
  obtain ⟨C,hC,hbudget⟩ := combined_budget_uniform D
  refine ⟨C,hC,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1
  dsimp only
  let r := (computedRawSchedule A Ω T E Z).value
  let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1
  obtain ⟨n,hp,hpbound⟩ := hproducer A Ω T E Z ha haw
  change n+serializationTailCost (dataOutputFrame A Ω T E Z r)≤D*W^3 at hpbound
  have hn : n≤D*W^3 := by omega
  have hp' : Executes fullCommands (sourceFrame A Ω T E Z)
      (primaryFrame A Ω T E Z r) n := by
    rw [primary_frame_eq_data_output_frame]
    exact hp
  have hc := Executes.seq hp'
    (Executes.seq (loader_executes A Ω T E Z) (kernel_executes A Ω T E Z))
  change Executes commands (setupInputFrame A Ω T E Z) (finalFrame A Ω T E Z)
    (sourceBudget n A Ω T E Z) at hc
  have hb := hbudget A Ω T E Z ha haw he he1 hz hz1 n hn
  have hm := compiled_input_execution commands A Ω T E Z (finalFrame A Ω T E Z)
    (sourceBudget n A Ω T E Z) (C*W^5) hc hb
  dsimp only at hm
  have hi : rawInput commands A Ω T E Z=initial A Ω T E Z := by
    rw [raw_input_snoc]
    rfl
  rw [hi] at hm
  exact hm

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWord
