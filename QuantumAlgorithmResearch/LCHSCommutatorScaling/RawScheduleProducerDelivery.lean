import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerComposition
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerOutput
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerSerialization
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerLayoutCost
set_option backward.isDefEq.respectTransparency false
/-! Delivery of all original raw-schedule fields and physical workspace cleanup. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
open BitStackMacro
attribute [local irreducible] schedulePayloads

theorem final_stage_output_at (A Ω T E Z : BinaryRationalInput) (f : TapeFrame)
    (hf : ProducerStage A Ω T E Z f 53 9) (i : Fin 22) :
    copy22Frame f (reg i.val)=
      signedEncoding ((schedulePayloads A Ω T E Z).output.integers.getD i.val 0) := by
  let s := schedulePayloads A Ω T E Z
  have h28 := dag_stores f s 53 hf.dag 28 (by decide)
  have h17 := dag_stores f s 53 hf.dag 17 (by decide)
  have h19 := dag_stores f s 53 hf.dag 19 (by decide)
  have h25 := dag_stores f s 53 hf.dag 25 (by decide)
  have h34 := dag_stores f s 53 hf.dag 34 (by decide)
  have h35 := dag_stores f s 53 hf.dag 35 (by decide)
  have h46 := dag_stores f s 53 hf.dag 46 (by decide)
  have h49 := dag_stores f s 53 hf.dag 49 (by decide)
  have h88 : f (reg 88)=signedEncoding (s.fractions 28).num := h28.1
  have h89 : f (reg 89)=signedEncoding (s.fractions 28).den := h28.2
  have h66 : f (reg 66)=signedEncoding (s.fractions 17).num := h17.1
  have h67 : f (reg 67)=signedEncoding (s.fractions 17).den := h17.2
  have h70 : f (reg 70)=signedEncoding (s.fractions 19).num := h19.1
  have h71 : f (reg 71)=signedEncoding (s.fractions 19).den := h19.2
  have h82 : f (reg 82)=signedEncoding (s.fractions 25).num := h25.1
  have h83 : f (reg 83)=signedEncoding (s.fractions 25).den := h25.2
  have h100 : f (reg 100)=signedEncoding (s.fractions 34).num := h34.1
  have h101 : f (reg 101)=signedEncoding (s.fractions 34).den := h34.2
  have h102 : f (reg 102)=signedEncoding (s.fractions 35).num := h35.1
  have h103 : f (reg 103)=signedEncoding (s.fractions 35).den := h35.2
  have h124 : f (reg 124)=signedEncoding (s.fractions 46).num := h46.1
  have h125 : f (reg 125)=signedEncoding (s.fractions 46).den := h46.2
  have h130 : f (reg 130)=signedEncoding (s.fractions 49).num := h49.1
  have h131 : f (reg 131)=signedEncoding (s.fractions 49).den := h49.2
  have h138 : f (reg 138)=(s.precisions 0).bits := hf.aux 0
  have h139 : f (reg 139)=(s.precisions 1).bits := hf.aux 1
  have h141 : f (reg 141)=(s.precisions 3).bits := hf.aux 3
  have h142 : f (reg 142)=(s.precisions 4).bits := hf.aux 4
  have h149 : f (reg 149)=signedEncoding (s.output.phasePrecision : ℤ) := by
    have h := hf.aux 11
    change f (reg 149)=signedEncoding
      ((s.precisions 1 : ℤ)+(s.precisions 1 : ℤ)+2+(s.precisions 2 : ℤ)) at h
    have hp : s.phasePrecisionInt=2*(s.precisions 1 : ℤ)+2+s.precisions 2 :=
      schedule_payloads_phase A Ω T E Z
    have hp' : (s.precisions 1 : ℤ)+(s.precisions 1 : ℤ)+2+
        (s.precisions 2 : ℤ)=s.phasePrecisionInt := by
      clear * - hp
      omega
    have hc : (s.output.phasePrecision : ℤ)=s.phasePrecisionInt :=
      schedule_payloads_phase_output_cast A Ω T E Z
    rw [hp',←hc] at h
    exact h
  have h150 : f (reg 150)=signedEncoding (s.output.retryFuel : ℤ) := by
    have h := hf.aux 12
    change f (reg 150)=signedEncoding (8*(s.precisions 5 : ℤ)) at h
    have hr : s.retryFuelInt=8*(s.precisions 5 : ℤ) := schedule_payloads_retry A Ω T E Z
    have hc : (s.output.retryFuel : ℤ)=s.retryFuelInt :=
      schedule_payloads_retry_output_cast A Ω T E Z
    rw [←hr,←hc] at h
    exact h
  have hfields : s.output.ratio=s.fractions 28 ∧ s.output.lower=s.fractions 17 ∧
      s.output.roughRadius=s.fractions 19 ∧ s.output.sensitivity=s.fractions 25 ∧
      s.output.frequency=s.fractions 34 ∧ s.output.phaseArgument=s.fractions 35 ∧
      s.output.tightLower=s.fractions 46 ∧ s.output.tightRadius=s.fractions 49 ∧
      s.output.frequencyBits=s.precisions 0 ∧ s.output.phaseScale=s.precisions 1 ∧
      s.output.prepareBits=s.precisions 3 ∧ s.output.windowBits=s.precisions 4 :=
    schedule_payloads_output_fields A Ω T E Z
  obtain ⟨hratio,hlower,hrough,hsens,hfreq,hphase,htlow,htrad,hk,hs,hb,hw⟩ := hfields
  have hk138 : false::f (reg 138)=signedEncoding (s.output.frequencyBits : ℤ) := by
    rw [h138,←nat_signed_encoding]
    exact congrArg signedEncoding (congrArg (fun n : ℕ => (n : ℤ)) hk.symm)
  have hs139 : false::f (reg 139)=signedEncoding (s.output.phaseScale : ℤ) := by
    rw [h139,←nat_signed_encoding]
    exact congrArg signedEncoding (congrArg (fun n : ℕ => (n : ℤ)) hs.symm)
  have hb141 : false::f (reg 141)=signedEncoding (s.output.prepareBits : ℤ) := by
    rw [h141,←nat_signed_encoding]
    exact congrArg signedEncoding (congrArg (fun n : ℕ => (n : ℤ)) hb.symm)
  have hw142 : false::f (reg 142)=signedEncoding (s.output.windowBits : ℤ) := by
    rw [h142,←nat_signed_encoding]
    exact congrArg signedEncoding (congrArg (fun n : ℕ => (n : ℤ)) hw.symm)
  rw [copy22_frame_at]
  change _=signedEncoding (s.output.integers.getD i.val 0)
  fin_cases i
  · change f (reg 88)=signedEncoding s.output.ratio.num
    rw [hratio]; exact h88
  · change f (reg 89)=signedEncoding s.output.ratio.den
    rw [hratio]; exact h89
  · change f (reg 66)=signedEncoding s.output.lower.num
    rw [hlower]; exact h66
  · change f (reg 67)=signedEncoding s.output.lower.den
    rw [hlower]; exact h67
  · change f (reg 70)=signedEncoding s.output.roughRadius.num
    rw [hrough]; exact h70
  · change f (reg 71)=signedEncoding s.output.roughRadius.den
    rw [hrough]; exact h71
  · change f (reg 82)=signedEncoding s.output.sensitivity.num
    rw [hsens]; exact h82
  · change f (reg 83)=signedEncoding s.output.sensitivity.den
    rw [hsens]; exact h83
  · change f (reg 100)=signedEncoding s.output.frequency.num
    rw [hfreq]; exact h100
  · change f (reg 101)=signedEncoding s.output.frequency.den
    rw [hfreq]; exact h101
  · change f (reg 102)=signedEncoding s.output.phaseArgument.num
    rw [hphase]; exact h102
  · change f (reg 103)=signedEncoding s.output.phaseArgument.den
    rw [hphase]; exact h103
  · change f (reg 124)=signedEncoding s.output.tightLower.num
    rw [htlow]; exact h124
  · change f (reg 125)=signedEncoding s.output.tightLower.den
    rw [htlow]; exact h125
  · change f (reg 130)=signedEncoding s.output.tightRadius.num
    rw [htrad]; exact h130
  · change f (reg 131)=signedEncoding s.output.tightRadius.den
    rw [htrad]; exact h131
  · exact hk138
  · exact hs139
  · exact h149
  · exact hb141
  · exact hw142
  · exact h150

theorem structural_input_getD (A Ω T E Z : BinaryRationalInput) (i : Fin 10) :
    (structuralInputs A Ω T E Z).getD i.val []=rawScheduleStructuralInputs A Ω T E Z i := by
  have hi : i.val<(structuralInputs A Ω T E Z).length := by
    simpa only [structuralInputs,List.length_ofFn] using i.isLt
  rw [List.getD_eq_getElem (structuralInputs A Ω T E Z) [] hi]
  simp only [structuralInputs,List.getElem_ofFn]

theorem final_stage_original_at (A Ω T E Z : BinaryRationalInput) (f : TapeFrame)
    (hf : ProducerStage A Ω T E Z f 53 9) (r : Register)
    (hlo : 22≤r.val) (hhi : r.val<32) :
    f r=(structuralInputs A Ω T E Z).getD (r.val-22) [] := by
  let i : Fin 10 := ⟨r.val-22,by omega⟩
  have hre : reg (22+i.val)=r := by
    apply Fin.ext
    rw [register_val _ (by dsimp only [i]; omega)]
    dsimp only [i]
    omega
  rw [hf.base r (Or.inl hhi)]
  have h := init_frame_original A Ω T E Z i
  rw [hre] at h
  exact h.trans (structural_input_getD A Ω T E Z i).symm

theorem copy22_cleanup_frame (A Ω T E Z : BinaryRationalInput) (f : TapeFrame)
    (hf : ProducerStage A Ω T E Z f 53 9) :
    cleared (copy22Frame f) cleanupRegisters=
      dataOutputFrame A Ω T E Z (schedulePayloads A Ω T E Z).output := by
  funext r
  rw [cleanup_frame]
  change (if r.val<32 then copy22Frame f r else [])=
    (if r.val<22 then signedEncoding
      ((schedulePayloads A Ω T E Z).output.integers.getD r.val 0)
    else if r.val<32 then (structuralInputs A Ω T E Z).getD (r.val-22) [] else [])
  by_cases ho : r.val<22
  · have hm : r.val<32 := by omega
    simp only [if_pos ho,if_pos hm]
    let i : Fin 22 := ⟨r.val,ho⟩
    have hre : reg i.val=r := by
      apply Fin.ext
      exact register_val _ (by have hi := i.isLt; omega)
    have h := final_stage_output_at A Ω T E Z f hf i
    rw [hre] at h
    exact h
  · by_cases hm : r.val<32
    · simp only [if_neg ho,if_pos hm]
      rw [copy22_frame_off f r (by omega)]
      exact final_stage_original_at A Ω T E Z f hf r (by omega) hm
    · simp only [if_neg ho,if_neg hm]

theorem delivery_executes_endpoint {c : Command} {f g h : TapeFrame} {n : ℕ}
    (he : Executes c f g n) (heq : g=h) : Executes c f h n := by
  cases heq
  exact he

theorem copy22_cleanup_chain (A Ω T E Z : BinaryRationalInput) (f : TapeFrame)
    (hf : ProducerStage A Ω T E Z f 53 9) :
    ExecutionChain [copy22,clearWorkKeepInputs] f
      (dataOutputFrame A Ω T E Z (schedulePayloads A Ω T E Z).output)
      (copy22Cost f+clearingCost (copy22Frame f) cleanupRegisters) := by
  have hd : ∀ i : Fin 22,f (reg i.val)=[] := by
    intro i
    have hr : (reg i.val).val<22 := by
      rw [register_val _ (by have hi := i.isLt; omega)]
      exact i.isLt
    rw [hf.base (reg i.val) (Or.inl (by omega))]
    exact init_frame_empty A Ω T E Z _ (Or.inl hr)
  have he₁ := copy22_executes f hd (hf.dag.clean (reg 188) (by decide))
  have he₂ := cleanup_executes (copy22Frame f)
  have he₂' := delivery_executes_endpoint he₂ (copy22_cleanup_frame A Ω T E Z f hf)
  have hchain := ExecutionChain.cons he₁ (ExecutionChain.cons he₂' (ExecutionChain.nil _))
  simpa only [Nat.add_zero] using hchain

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
