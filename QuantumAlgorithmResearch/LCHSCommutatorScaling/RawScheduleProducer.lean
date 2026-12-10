import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackMacro
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerInitialValues
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerSerialization
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerState
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleDAGAuxiliary
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePayloadProperties
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleFractionCost
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleSearchCost
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerPlan
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerSource
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerVerification
set_option backward.isDefEq.respectTransparency false
/-! Composition of the fixed original-input producer. All definitions below
name proof-only command lists, frames and source-step bounds; the machine
program is the previously frozen `rawScheduleCompiled`. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
open BitStackMacro

theorem raw_schedule_primary_execution : RawScheduleProducerSpecification := by
  obtain ⟨C,hC,hsource⟩ := complete_source_execution
  refine ⟨C,hC,?_⟩
  intro A Ω T E Z ha haw _ _ _ _
  let r := (computedRawSchedule A Ω T E Z).value
  let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1
  obtain ⟨n,he,hbound⟩ := hsource A Ω T E Z ha haw
  change n+serializationTailCost (dataOutputFrame A Ω T E Z r)≤C*W^3 at hbound
  have hn : n≤C*W^3 := by omega
  have hm := compiled_input_execution fullCommands A Ω T E Z
    (dataOutputFrame A Ω T E Z r) n (C*W^3) he hn
  dsimp only at hm
  have hout := primary_output_snoc A Ω T E Z r
  dsimp only [rawScheduleCompiled] at hout
  rw [hout] at hm
  refine ⟨hm.1,hm.2.1,hm.2.2.1,?_,?_,?_,hm.2.2.2.1,hm.2.2.2.2⟩
  · intro i
    change (if i.val<22 then signedEncoding (r.integers.getD i.val 0)
      else if i.val<32 then (structuralInputs A Ω T E Z).getD (i.val-22) [] else [])=_
    exact if_pos i.isLt
  · intro i
    have hi := i.isLt
    change (if 22+i.val<22 then signedEncoding (r.integers.getD (22+i.val) 0)
      else if 22+i.val<32 then
        (structuralInputs A Ω T E Z).getD (22+i.val-22) [] else [])=_
    simp only [show ¬22+i.val<22 from by omega,if_false,
      show 22+i.val<32 from by omega,if_true,Nat.add_sub_cancel_left]
  · intro i hi
    change outputTapes A Ω T E Z r i=[]
    simp only [outputTapes,show ¬i.val<22 from by omega,
      show ¬i.val<32 from by omega,if_false]

theorem raw_schedule_serialized_execution : RawScheduleSerializedSpecification := by
  obtain ⟨C,hC,hsource⟩ := complete_source_execution
  refine ⟨C,hC,?_⟩
  intro A Ω T E Z ha haw _ _ _ _
  let r := (computedRawSchedule A Ω T E Z).value
  let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1
  obtain ⟨n,he,hbound⟩ := hsource A Ω T E Z ha haw
  change n+serializationTailCost (dataOutputFrame A Ω T E Z r)≤C*W^3 at hbound
  have htail := serialization_tail_executes A Ω T E Z r
  have hserial : Executes serializedCommands (setupInputFrame A Ω T E Z)
      (serializedDataFrame r) (n+serializationTailCost (dataOutputFrame A Ω T E Z r)) :=
    Executes.seq he htail
  have hm := compiled_input_execution serializedCommands A Ω T E Z
    (serializedDataFrame r) (n+serializationTailCost (dataOutputFrame A Ω T E Z r))
    (C*W^3) hserial hbound
  dsimp only at hm
  have hout := serialized_output_snoc r
  dsimp only [rawScheduleSerializedCompiled] at hout
  rw [hout] at hm
  refine ⟨hm.1,hm.2.1,hm.2.2.1,?_,?_,hm.2.2.2.1,hm.2.2.2.2⟩
  · rfl
  · intro i hi
    change Function.update (fun _ : Fin 191 => []) 185 (outputStream r).reverse i=[]
    exact Function.update_of_ne hi _ _

/-- G104: the complete frozen compiler, original-input producer and physical
serialized-output contracts, with one uniform cubic source-step bound for
each output representation and the stated prefix invariants. -/
theorem raw_schedule_producer_execution : RawScheduleProducerPackage :=
  ⟨binary_stack_macro_execution,raw_schedule_primary_execution,raw_schedule_serialized_execution⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
