import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerSerialization
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerOutput
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerSetupCost
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleArithmeticExecution
set_option backward.isDefEq.respectTransparency false
/-! Uniform charges for the actual copy-out, cleanup and serialization macros. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer

theorem copy22_cost_le (f : TapeFrame) (B : ℕ) (hf : ∀ r,(f r).length≤B) :
    copy22Cost f≤110*B+87 := by
  have h88 := hf (reg 88)
  have h89 := hf (reg 89)
  have h66 := hf (reg 66)
  have h67 := hf (reg 67)
  have h70 := hf (reg 70)
  have h71 := hf (reg 71)
  have h82 := hf (reg 82)
  have h83 := hf (reg 83)
  have h100 := hf (reg 100)
  have h101 := hf (reg 101)
  have h102 := hf (reg 102)
  have h103 := hf (reg 103)
  have h124 := hf (reg 124)
  have h125 := hf (reg 125)
  have h130 := hf (reg 130)
  have h131 := hf (reg 131)
  have h138 := hf (reg 138)
  have h139 := hf (reg 139)
  have h149 := hf (reg 149)
  have h141 := hf (reg 141)
  have h142 := hf (reg 142)
  have h150 := hf (reg 150)
  dsimp only [copy22Cost]
  omega

theorem copy22_frame_lengths_le (f : TapeFrame) (B : ℕ)
    (hf : ∀ r,(f r).length≤B) : ∀ r,(copy22Frame f r).length≤B+1 := by
  have hout (i : Fin 22) : (copy22Frame f (reg i.val)).length≤B+1 := by
    rw [copy22_frame_at]
    fin_cases i <;> first
      | exact (hf _).trans (Nat.le_succ B)
      | exact Nat.succ_le_succ (hf _)
  intro r
  by_cases hr : r.val<22
  · let i : Fin 22 := ⟨r.val,hr⟩
    have he : r=reg i.val := by
      apply Fin.ext
      exact (register_val _ (by have hi := i.isLt; omega)).symm
    rw [he]
    exact hout i
  · rw [copy22_frame_off _ _ (by omega)]
    exact (hf r).trans (Nat.le_succ B)

theorem cleanup_cost_le (f : TapeFrame) (B : ℕ) (hf : ∀ r,(f r).length≤B) :
    clearingCost f cleanupRegisters≤158*B+317 := by
  have hh := clearing_cost_le f cleanupRegisters B (fun r _ => hf r)
  have hl : cleanupRegisters.length=158 := by
    simp only [cleanupRegisters,List.length_map,List.length_range]
  rw [hl] at hh
  omega

theorem copy22_cleanup_cost_le (f : TapeFrame) (B : ℕ) (hf : ∀ r,(f r).length≤B) :
    clearingCost (copy22Frame f) cleanupRegisters≤158*B+475 := by
  have hh := cleanup_cost_le (copy22Frame f) (B+1) (copy22_frame_lengths_le f B hf)
  omega

theorem serialization_tail_cost_le (f : TapeFrame) (B : ℕ)
    (hf : ∀ r,(f r).length≤B) : serializationTailCost f≤76*B+89 := by
  have hs := serialization_cost_le outputRegisters f B output_registers_not_stream
    (fun r _ => hf r)
  have hc := clearing_cost_le (serializedFieldsFrame f outputRegisters)
    retainedInputRegisters B (by
      intro r hr
      have hbounds := (retained_input_registers_mem r).mp hr
      have hn185 : r≠reg 185 := by
        intro he
        have hv := congrArg Fin.val he
        norm_num [reg] at hv
        omega
      have hnout : r∉outputRegisters := by
        simp only [output_registers_mem]
        omega
      rw [serialized_fields_point _ _ output_registers_not_stream r hn185,if_neg hnout]
      exact hf r)
  have hl₁ : outputRegisters.length=22 := by
    simp only [outputRegisters,List.length_map,List.length_range]
  have hl₂ : retainedInputRegisters.length=10 := by
    simp only [retainedInputRegisters,List.length_map,List.length_range]
  rw [hl₁] at hs
  rw [hl₂] at hc
  dsimp only [serializationTailCost]
  omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
