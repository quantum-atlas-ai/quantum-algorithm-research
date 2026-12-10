import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleMachineExecution
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleMachineResources
set_option backward.isDefEq.respectTransparency false
/-! Complete original-input production of all 22 schedule fields on a fixed
raw binary TM0, retaining genuine stopping and physical resource bounds. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleMachine

theorem raw_schedule_raw_tm0_execution : RawScheduleRawTM0Specification :=
  raw_schedule_raw_tm0_of_tm2 raw_schedule_tm2_execution

/-- G105: every frozen adapter, concrete TM2 and raw TM0 endpoint. -/
theorem raw_schedule_machine_execution : RawScheduleMachinePackage :=
  ⟨BitStackTM2.bit_stack_tm2_execution,raw_schedule_tm2_execution,
    raw_schedule_raw_tm0_execution⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleMachine
