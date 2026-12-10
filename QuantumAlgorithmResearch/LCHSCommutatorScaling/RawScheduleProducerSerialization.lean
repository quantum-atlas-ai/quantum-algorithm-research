import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerLayout
set_option backward.isDefEq.respectTransparency false
/-! Complete framed serialization and physical removal of retained inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
open BitStackMacro

theorem serialized_fields_point (rs : List Register) (f : TapeFrame)
    (hr : ∀ s∈rs,s≠reg 185) (r : Register) (h185 : r≠reg 185) :
    serializedFieldsFrame f rs r = if r∈rs then [] else f r := by
  induction rs generalizing f with
  | nil => simp only [serializedFieldsFrame,List.not_mem_nil,if_false]
  | cons s rs ih =>
    rw [serializedFieldsFrame,ih _ (fun j hj => hr j (List.mem_cons_of_mem s hj))]
    by_cases ht : r∈rs
    · simp [ht]
    · by_cases he : r=s
      · subst r
        simp [ht,h185]
      · simp [ht,he,h185]

theorem serialized_fields_stream (rs : List Register) (f : TapeFrame)
    (hd : rs.Nodup) (hr : ∀ s∈rs,s≠reg 185) :
    serializedFieldsFrame f rs (reg 185) =
      ((rs.map f).flatMap rawScheduleFrame).reverse ++ f (reg 185) := by
  induction rs generalizing f with
  | nil => simp only [serializedFieldsFrame,List.map_nil,List.flatMap_nil,
      List.reverse_nil,List.nil_append]
  | cons s rs ih =>
    let g := Function.update (Function.update f s []) (reg 185)
      ((rawScheduleFrame (f s)).reverse ++ f (reg 185))
    have hd' := List.nodup_cons.mp hd
    have hvals : rs.map g=rs.map f := by
      apply List.map_congr_left
      intro j hj
      have hj185 := hr j (List.mem_cons_of_mem s hj)
      have hjs : j≠s := by intro he; subst j; exact hd'.1 hj
      simp only [g,Function.update_of_ne hj185,Function.update_of_ne hjs]
    change serializedFieldsFrame g rs (reg 185)=_
    rw [ih g hd'.2 (fun j hj => hr j (List.mem_cons_of_mem s hj)),hvals]
    simp only [List.map_cons,List.flatMap_cons,List.reverse_append,List.append_assoc,
      g,Function.update_self]

theorem serialization_cost_le (rs : List Register) (f : TapeFrame) (B : ℕ)
    (hr : ∀ s∈rs,s≠reg 185) (hb : ∀ s∈rs,(f s).length≤B) :
    serializationCost f rs≤rs.length*(3*B+3)+1 := by
  induction rs generalizing f with
  | nil => simp only [serializationCost,List.length_nil,Nat.zero_mul,Nat.zero_add,le_refl]
  | cons s rs ih =>
    let g := Function.update (Function.update f s []) (reg 185)
      ((rawScheduleFrame (f s)).reverse ++ f (reg 185))
    have hbg : ∀ j∈rs,(g j).length≤B := by
      intro j hj
      have hj185 := hr j (List.mem_cons_of_mem s hj)
      by_cases hjs : j=s
      · subst j
        simp only [g,Function.update_of_ne hj185,Function.update_self,List.length_nil]
        omega
      · simpa only [g,Function.update_of_ne hj185,Function.update_of_ne hjs] using
          hb j (List.mem_cons_of_mem s hj)
    have hi := ih g (fun j hj => hr j (List.mem_cons_of_mem s hj)) hbg
    have hs := hb s (by simp)
    change 3*(f s).length+3+serializationCost g rs≤_
    simp only [List.length_cons]
    nlinarith

def outputRegisters : List Register := (List.range 22).map reg

def retainedInputRegisters : List Register := (List.range 10).map (fun i => reg (22+i))

def dataOutputFrame (A Ω T E Z : BinaryRationalInput) (r : RawGeneratedSchedule) :
    TapeFrame := fun i => outputTapes A Ω T E Z r ⟨i.val,by have hi := i.isLt; omega⟩

theorem output_registers_mem (r : Register) : r∈outputRegisters ↔ r.val<22 := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := List.mem_map.mp h
    have hib := List.mem_range.mp hi
    have hv := congrArg Fin.val he
    rw [register_val _ (by omega)] at hv
    omega
  · intro h
    refine List.mem_map.mpr ⟨r.val,List.mem_range.mpr h,?_⟩
    apply Fin.ext
    exact register_val _ r.isLt

theorem retained_input_registers_mem (r : Register) :
    r∈retainedInputRegisters ↔ 22≤r.val ∧ r.val<32 := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := List.mem_map.mp h
    have hib := List.mem_range.mp hi
    have hv := congrArg Fin.val he
    rw [register_val _ (by omega)] at hv
    omega
  · intro h
    refine List.mem_map.mpr ⟨r.val-22,List.mem_range.mpr (by omega),?_⟩
    apply Fin.ext
    rw [register_val _ (by omega)]
    omega

theorem output_registers_nodup : outputRegisters.Nodup := by decide

theorem output_registers_not_stream (r : Register) (hr : r∈outputRegisters) :
    r≠reg 185 := by
  have hb := (output_registers_mem r).mp hr
  intro h
  have hv := congrArg Fin.val h
  norm_num [reg] at hv
  omega

theorem serialize22_executes (f : TapeFrame) :
    Executes (seqs ((List.range 22).map (fun i => serializeField (reg i)))) f
      (serializedFieldsFrame f outputRegisters) (serializationCost f outputRegisters) := by
  simpa only [outputRegisters,List.map_map,Function.comp_def] using
    serialize_fields_executes outputRegisters f output_registers_not_stream

theorem data_output_stream_map (A Ω T E Z : BinaryRationalInput) (r : RawGeneratedSchedule) :
    (outputRegisters.map (dataOutputFrame A Ω T E Z r)).flatMap rawScheduleFrame =
      outputStream r := by
  rfl

theorem serialized_data_stream (A Ω T E Z : BinaryRationalInput) (r : RawGeneratedSchedule) :
    serializedFieldsFrame (dataOutputFrame A Ω T E Z r) outputRegisters (reg 185)=
      (outputStream r).reverse := by
  rw [serialized_fields_stream _ _ output_registers_nodup output_registers_not_stream,
    data_output_stream_map]
  have hz : dataOutputFrame A Ω T E Z r (reg 185)=[] := rfl
  rw [hz,List.append_nil]

def serializedDataFrame (r : RawGeneratedSchedule) : TapeFrame :=
  Function.update (fun _ => []) (reg 185) (outputStream r).reverse

theorem serialized_data_frame (A Ω T E Z : BinaryRationalInput) (r : RawGeneratedSchedule) :
    cleared (serializedFieldsFrame (dataOutputFrame A Ω T E Z r) outputRegisters)
      retainedInputRegisters = serializedDataFrame r := by
  funext i
  rw [cleared_apply]
  by_cases hs : i=reg 185
  · subst i
    have hn : reg 185∉retainedInputRegisters := by
      simp only [retained_input_registers_mem]
      decide
    simp only [if_neg hn,serializedDataFrame,Function.update_self,serialized_data_stream]
  · rw [serialized_fields_point _ _ output_registers_not_stream i hs]
    simp only [retained_input_registers_mem,output_registers_mem,serializedDataFrame,
      Function.update_of_ne hs]
    by_cases hlo : i.val<22
    · simp only [hlo,if_true]
      split_ifs <;> rfl
    · by_cases hmid : i.val<32
      · simp only [hlo,if_false,hmid,and_true]
        exact if_pos (by omega)
      · simp only [hmid,and_false,if_false,hlo,dataOutputFrame,outputTapes]

theorem clear_retained_inputs_executes (f : TapeFrame) :
    Executes (seqs ((List.range 10).map (fun i => clear (reg (22+i))))) f
      (cleared f retainedInputRegisters) (clearingCost f retainedInputRegisters) := by
  simpa only [retainedInputRegisters,List.map_map,Function.comp_def] using
    clear_many_executes f retainedInputRegisters

def serializationTail : Command := seqs
  [seqs ((List.range 22).map (fun i => serializeField (reg i))),
   seqs ((List.range 10).map (fun i => clear (reg (22+i))))]

def serializationTailCost (f : TapeFrame) : ℕ :=
  serializationCost f outputRegisters +
    (clearingCost (serializedFieldsFrame f outputRegisters) retainedInputRegisters+1)

theorem serialization_tail_executes (A Ω T E Z : BinaryRationalInput)
    (r : RawGeneratedSchedule) :
    Executes serializationTail (dataOutputFrame A Ω T E Z r) (serializedDataFrame r)
      (serializationTailCost (dataOutputFrame A Ω T E Z r)) := by
  have he := Executes.seq (serialize22_executes (dataOutputFrame A Ω T E Z r))
    (Executes.seq (clear_retained_inputs_executes
      (serializedFieldsFrame (dataOutputFrame A Ω T E Z r) outputRegisters))
        (Executes.skip _))
  rw [serialized_data_frame] at he
  exact he

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
