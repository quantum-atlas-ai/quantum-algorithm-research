import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerInitialValues
set_option backward.isDefEq.respectTransparency false
/-! Paid preprocessing has an exact linear original-input cost. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer

theorem framed_fields_length (xs : List (List Bool)) :
    (xs.flatMap rawScheduleFrame).length =
      2*(xs.map List.length).sum+xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,raw_schedule_frame_length,
      List.map_cons,List.sum_cons,List.length_cons,ih]
    omega

theorem structural_inputs_total_length (A Ω T E Z : BinaryRationalInput) :
    ((structuralInputs A Ω T E Z).map List.length).sum =
      A.bits+Ω.bits+T.bits+E.bits+Z.bits := by
  have hh := framed_fields_length (structuralInputs A Ω T E Z)
  change (inputStream A Ω T E Z).length =
    2*((structuralInputs A Ω T E Z).map List.length).sum+
      (structuralInputs A Ω T E Z).length at hh
  rw [raw_schedule_input_stream_length] at hh
  simp only [structuralInputs,List.length_ofFn] at hh
  unfold structuralInputs
  omega

theorem parse_ten_cost_exact (A Ω T E Z : BinaryRationalInput) :
    parseFieldsCost (structuralInputs A Ω T E Z)=
      5*(A.bits+Ω.bits+T.bits+E.bits+Z.bits)+31 := by
  rw [parse_fields_cost,structural_inputs_total_length]
  simp only [structuralInputs,List.length_ofFn]

theorem init_fractions_cost_formula (f : TapeFrame) :
    initFractionsCost f =
      5*(((f (reg 22)).length+(f (reg 23)).length+(f (reg 24)).length+(f (reg 25)).length+(f (reg 26)).length+(f (reg 27)).length+(f (reg 28)).length+(f (reg 29)).length+(f (reg 30)).length+(f (reg 31)).length)+
        6*(f (reg 152)).length+(f (reg 156)).length+(f (reg 153)).length+
          (f (reg 157)).length+(f (reg 154)).length)+86 := by
  simp [initFractionsCost,copyPairCost,copyPairFrame,reg]
  omega

theorem init_input_fractions_cost (A Ω T E Z : BinaryRationalInput) :
    initFractionsCost (loadedInputFrame A Ω T E Z)=
      5*(A.bits+Ω.bits+T.bits+E.bits+Z.bits)+271 := by
  have hlist : ((List.ofFn (fun i : Fin 10 =>
      loadedInputFrame A Ω T E Z (reg (22+i.val)))).map List.length).sum=
      A.bits+Ω.bits+T.bits+E.bits+Z.bits := by
    have hf : (fun i : Fin 10 => loadedInputFrame A Ω T E Z (reg (22+i.val)))=
        rawScheduleStructuralInputs A Ω T E Z := funext (loaded_input_at A Ω T E Z)
    rw [hf]
    exact structural_inputs_total_length A Ω T E Z
  change (loadedInputFrame A Ω T E Z (reg 22)).length+((loadedInputFrame A Ω T E Z (reg 23)).length+((loadedInputFrame A Ω T E Z (reg 24)).length+((loadedInputFrame A Ω T E Z (reg 25)).length+((loadedInputFrame A Ω T E Z (reg 26)).length+((loadedInputFrame A Ω T E Z (reg 27)).length+((loadedInputFrame A Ω T E Z (reg 28)).length+((loadedInputFrame A Ω T E Z (reg 29)).length+((loadedInputFrame A Ω T E Z (reg 30)).length+((loadedInputFrame A Ω T E Z (reg 31)).length)))))))))=A.bits+Ω.bits+T.bits+E.bits+Z.bits at hlist
  have hsrc : (loadedInputFrame A Ω T E Z (reg 22)).length+(loadedInputFrame A Ω T E Z (reg 23)).length+(loadedInputFrame A Ω T E Z (reg 24)).length+(loadedInputFrame A Ω T E Z (reg 25)).length+(loadedInputFrame A Ω T E Z (reg 26)).length+(loadedInputFrame A Ω T E Z (reg 27)).length+(loadedInputFrame A Ω T E Z (reg 28)).length+(loadedInputFrame A Ω T E Z (reg 29)).length+(loadedInputFrame A Ω T E Z (reg 30)).length+(loadedInputFrame A Ω T E Z (reg 31)).length=
      A.bits+Ω.bits+T.bits+E.bits+Z.bits := by omega
  have h152 : (loadedInputFrame A Ω T E Z (reg 152)).length=2 := by
    have hh := loaded_constants_at (parsedInputFrame A Ω T E Z) (1 : Fin 7)
    change loadedInputFrame A Ω T E Z (reg 152)=signedEncoding 1 at hh
    rw [hh]
    rfl
  have h156 : (loadedInputFrame A Ω T E Z (reg 156)).length=6 := by
    have hh := loaded_constants_at (parsedInputFrame A Ω T E Z) (5 : Fin 7)
    change loadedInputFrame A Ω T E Z (reg 156)=signedEncoding 16 at hh
    rw [hh]
    rfl
  have h153 : (loadedInputFrame A Ω T E Z (reg 153)).length=3 := by
    have hh := loaded_constants_at (parsedInputFrame A Ω T E Z) (2 : Fin 7)
    change loadedInputFrame A Ω T E Z (reg 153)=signedEncoding 2 at hh
    rw [hh]
    rfl
  have h157 : (loadedInputFrame A Ω T E Z (reg 157)).length=12 := by
    have hh := loaded_constants_at (parsedInputFrame A Ω T E Z) (6 : Fin 7)
    change loadedInputFrame A Ω T E Z (reg 157)=signedEncoding 1024 at hh
    rw [hh]
    rfl
  have h154 : (loadedInputFrame A Ω T E Z (reg 154)).length=4 := by
    have hh := loaded_constants_at (parsedInputFrame A Ω T E Z) (3 : Fin 7)
    change loadedInputFrame A Ω T E Z (reg 154)=signedEncoding 4 at hh
    rw [hh]
    rfl
  rw [init_fractions_cost_formula,hsrc,h152,h156,h153,h157,h154]
  omega

theorem setup_cost_exact (A Ω T E Z : BinaryRationalInput) :
    setupCost A Ω T E Z=14*(A.bits+Ω.bits+T.bits+E.bits+Z.bits)+398 := by
  rw [setupCost,raw_schedule_input_stream_length,parse_ten_cost_exact,
    init_input_fractions_cost]
  omega

theorem setup_cost_le (A Ω T E Z : BinaryRationalInput) :
    setupCost A Ω T E Z≤398*(A.bits+Ω.bits+T.bits+E.bits+Z.bits+1) := by
  rw [setup_cost_exact]
  omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
