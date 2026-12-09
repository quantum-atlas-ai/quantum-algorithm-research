import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerDelivery
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerCost
set_option backward.isDefEq.respectTransparency false
/-! Uniform bounds for the actual persistent final data frame. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
attribute [local irreducible] schedulePayloads

theorem final_aux_tape_length (A Ω T E Z : BinaryRationalInput) (B : ℕ)
    (hfractions : ∀ i,((schedulePayloads A Ω T E Z).fractions i).width+1≤B)
    (hprecisions : ∀ j,(schedulePayloads A Ω T E Z).precisions j≤B)
    (i : Fin 13) :
    (auxTape (schedulePayloads A Ω T E Z) 9 i).length≤8*B+12 := by
  let s := schedulePayloads A Ω T E Z
  have hb : s.bracket.low.toNat.size≤B ∧ s.bracket.high.toNat.size≤B ∧
      s.bracket.scale.toNat.size≤B := payload_bracket_size_bound A Ω T E Z B hfractions
  have hp (j : Fin 6) : s.precisions j≤B := hprecisions j
  fin_cases i
  · change (s.precisions 0).bits.length≤8*B+12
    rw [Nat.size_eq_bits_len]
    exact (search_nat_size_le_self _).trans (by have h := hp 0; omega)
  · change (s.precisions 1).bits.length≤8*B+12
    rw [Nat.size_eq_bits_len]
    exact (search_nat_size_le_self _).trans (by have h := hp 1; omega)
  · change (s.precisions 2).bits.length≤8*B+12
    rw [Nat.size_eq_bits_len]
    exact (search_nat_size_le_self _).trans (by have h := hp 2; omega)
  · change (s.precisions 3).bits.length≤8*B+12
    rw [Nat.size_eq_bits_len]
    exact (search_nat_size_le_self _).trans (by have h := hp 3; omega)
  · change (s.precisions 4).bits.length≤8*B+12
    rw [Nat.size_eq_bits_len]
    exact (search_nat_size_le_self _).trans (by have h := hp 4; omega)
  · change (s.precisions 5).bits.length≤8*B+12
    rw [Nat.size_eq_bits_len]
    exact (search_nat_size_le_self _).trans (by have h := hp 5; omega)
  · change s.bracket.low.toNat.bits.length≤8*B+12
    rw [Nat.size_eq_bits_len]
    omega
  · change s.bracket.high.toNat.bits.length≤8*B+12
    rw [Nat.size_eq_bits_len]
    omega
  · change (bisectionScaleTape (s.precisions 0)).length≤8*B+12
    simp only [bisectionScaleTape,List.length_append,List.length_replicate,
      List.length_cons,List.length_nil]
    have h := hp 0
    omega
  · change (signedEncoding ((s.precisions 1 : ℤ)+(s.precisions 1 : ℤ))).length≤8*B+12
    rw [signed_encoding_length]
    change ((s.precisions 1)+(s.precisions 1)).size+1≤8*B+12
    have hs := search_nat_size_le_self ((s.precisions 1)+(s.precisions 1))
    have h := hp 1
    omega
  · change (signedEncoding ((s.precisions 1 : ℤ)+(s.precisions 1 : ℤ)+2)).length≤8*B+12
    rw [signed_encoding_length]
    change ((s.precisions 1)+(s.precisions 1)+2).size+1≤8*B+12
    have hs := search_nat_size_le_self ((s.precisions 1)+(s.precisions 1)+2)
    have h := hp 1
    omega
  · change (signedEncoding
      ((s.precisions 1 : ℤ)+(s.precisions 1 : ℤ)+2+(s.precisions 2 : ℤ))).length≤8*B+12
    rw [signed_encoding_length]
    change ((s.precisions 1)+(s.precisions 1)+2+(s.precisions 2)).size+1≤8*B+12
    have hs := search_nat_size_le_self ((s.precisions 1)+(s.precisions 1)+2+(s.precisions 2))
    have h₁ := hp 1
    have h₂ := hp 2
    omega
  · change (signedEncoding (8*(s.precisions 5 : ℤ))).length≤8*B+12
    rw [signed_encoding_length]
    change (8*(s.precisions 5)).size+1≤8*B+12
    have hs := search_nat_size_le_self (8*(s.precisions 5))
    have h := hp 5
    omega

theorem structural_input_length_le (A Ω T E Z : BinaryRationalInput) (i : Fin 10) :
    (rawScheduleStructuralInputs A Ω T E Z i).length≤A.bits+Ω.bits+T.bits+E.bits+Z.bits := by
  have hm : rawScheduleStructuralInputs A Ω T E Z i∈structuralInputs A Ω T E Z := by
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have hl : (rawScheduleStructuralInputs A Ω T E Z i).length∈
      (structuralInputs A Ω T E Z).map List.length := List.mem_map.mpr ⟨_,hm,rfl⟩
  have hh := List.le_sum_of_mem hl
  rw [structural_inputs_total_length] at hh
  exact hh

theorem init_constant_length_le (A Ω T E Z : BinaryRationalInput) (i : Fin 7) :
    (initFrame A Ω T E Z (reg (151+i.val))).length≤12 := by
  rw [init_constant_at]
  fin_cases i <;> decide

theorem final_stage_tape_lengths (A Ω T E Z : BinaryRationalInput) (f : TapeFrame)
    (hf : ProducerStage A Ω T E Z f 53 9) (B : ℕ)
    (hfractions : ∀ i,((schedulePayloads A Ω T E Z).fractions i).width+1≤B)
    (hprecisions : ∀ j,(schedulePayloads A Ω T E Z).precisions j≤B) :
    ∀ r : Register,(f r).length≤A.bits+Ω.bits+T.bits+E.bits+Z.bits+8*B+12 := by
  let s := schedulePayloads A Ω T E Z
  intro r
  by_cases h22 : r.val<22
  · rw [hf.base r (Or.inl (by omega)),init_frame_empty A Ω T E Z r (Or.inl h22)]
    exact Nat.zero_le _
  · by_cases h32 : r.val<32
    · let i : Fin 10 := ⟨r.val-22,by omega⟩
      have hg := final_stage_original_at A Ω T E Z f hf r (by omega) h32
      change f r=(structuralInputs A Ω T E Z).getD i.val [] at hg
      rw [hg,structural_input_getD]
      have h := structural_input_length_le A Ω T E Z i
      omega
    · by_cases h138 : r.val<138
      · let i : FractionRegister := ⟨(r.val-32)/2,by omega⟩
        have hpair := dag_stores f s 53 hf.dag i i.isLt
        have hw : (s.fractions i).width+1≤B := hfractions i
        have hn : (s.fractions i).num.natAbs.size≤(s.fractions i).width := Nat.le_max_left _ _
        have hd : (s.fractions i).den.natAbs.size≤(s.fractions i).width := Nat.le_max_right _ _
        by_cases he : (r.val-32)%2=0
        · have hre : r=(fraction i).num := by
            apply Fin.ext
            rw [fraction_num_val]
            dsimp only [i]
            omega
          rw [hre,hpair.1,signed_encoding_length]
          omega
        · have hre : r=(fraction i).den := by
            apply Fin.ext
            rw [fraction_den_val]
            dsimp only [i]
            omega
          rw [hre,hpair.2,signed_encoding_length]
          omega
      · by_cases h151 : r.val<151
        · let i : Fin 13 := ⟨r.val-138,by omega⟩
          have hre : auxRegister i=r := by
            apply Fin.ext
            rw [aux_register_val]
            dsimp only [i]
            omega
          rw [←hre,hf.aux i]
          have h := final_aux_tape_length A Ω T E Z B hfractions hprecisions i
          omega
        · by_cases h158 : r.val<158
          · let i : Fin 7 := ⟨r.val-151,by omega⟩
            have hre : reg (151+i.val)=r := by
              apply Fin.ext
              rw [register_val _ (by dsimp only [i]; omega)]
              dsimp only [i]
              omega
            rw [hf.base r (Or.inr ⟨by omega,h158⟩),←hre]
            have h := init_constant_length_le A Ω T E Z i
            omega
          · rw [hf.dag.clean r (by omega)]
            exact Nat.zero_le _

theorem final_stage_uniform_tape_lengths :
    ∃ K : ℕ,0<K ∧ ∀ (A Ω T E Z : BinaryRationalInput) (f : TapeFrame),
      ProducerStage A Ω T E Z f 53 9 →
      ∀ r : Register,(f r).length≤
        K*(A.bits+Ω.bits+T.bits+E.bits+Z.bits+
          (schedulePayloads A Ω T E Z).output.frequencyBits+1) := by
  obtain ⟨C,hC,hwidth⟩ := schedule_payloads_widths
  refine ⟨8*C+13,by omega,?_⟩
  intro A Ω T E Z f hf r
  let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+
    (schedulePayloads A Ω T E Z).output.frequencyBits+1
  obtain ⟨hfractions,hprecisions⟩ := hwidth A Ω T E Z
  have hh := final_stage_tape_lengths A Ω T E Z f hf (C*W) hfractions hprecisions r
  have hW : 1≤W := by dsimp only [W]; omega
  have hL : A.bits+Ω.bits+T.bits+E.bits+Z.bits≤W := by dsimp only [W]; omega
  change (f r).length≤(8*C+13)*W
  nlinarith

theorem data_output_frame_length_le (A Ω T E Z : BinaryRationalInput) (f : TapeFrame)
    (hf : ProducerStage A Ω T E Z f 53 9) (B : ℕ)
    (hbound : ∀ r : Register,(f r).length≤B) :
    ∀ r : Register,
      (dataOutputFrame A Ω T E Z (schedulePayloads A Ω T E Z).output r).length≤B+1 := by
  intro r
  rw [←copy22_cleanup_frame A Ω T E Z f hf,cleared_apply]
  by_cases hr : r∈cleanupRegisters
  · rw [if_pos hr]
    exact Nat.zero_le _
  · rw [if_neg hr]
    exact copy22_frame_lengths_le f B hbound r

theorem final_serialization_tail_cost_le (A Ω T E Z : BinaryRationalInput) (f : TapeFrame)
    (hf : ProducerStage A Ω T E Z f 53 9) (B : ℕ)
    (hbound : ∀ r : Register,(f r).length≤B) :
    serializationTailCost (dataOutputFrame A Ω T E Z (schedulePayloads A Ω T E Z).output)
      ≤76*(B+1)+89 :=
  serialization_tail_cost_le _ (B+1) (data_output_frame_length_le A Ω T E Z f hf B hbound)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
