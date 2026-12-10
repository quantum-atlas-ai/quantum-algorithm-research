import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWordExecution
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWordSemantics
set_option backward.isDefEq.respectTransparency false
/-! Original physical input, actual paid preprocessing and the original
finite-word readout share one fixed compiled source execution. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWord
attribute [local irreducible] computedRawSchedule

/-- G106, with every frozen execution, resource and semantic obligation. -/
theorem raw_schedule_prepared_word_execution : RawSchedulePreparedWordSpecification := by
  obtain ⟨C,hC,hsource⟩ := complete_prepared_source_execution
  refine ⟨C,hC,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1
  have hs := hsource A Ω T E Z ha haw he he1 hz hz1
  dsimp only at hs ⊢
  rw [hs.1]
  refine ⟨rfl,backend_view_final A Ω T E Z,
    final_retained A Ω T E Z,final_outside A Ω T E Z,
    hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2,?_,?_,?_⟩
  · rw [backend_view_final]
    exact reference_data_view A Ω T E Z
  · rw [backend_view_final]
    exact reference_select_view A Ω T E Z
  · rw [backend_view_final]
    exact reference_word A Ω T E Z ha haw

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWord
