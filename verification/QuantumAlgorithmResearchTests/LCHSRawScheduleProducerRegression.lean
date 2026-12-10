import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
set_option backward.isDefEq.respectTransparency false
/-! Independent complete G104 contract and literal regressions for all original
unreduced fields, retained input words, and reversed serialized output. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
noncomputable section
namespace Qatlib.Tests.LCHSRawScheduleProducer
open QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackMacro BitStackAssembly RawScheduleProducer

def G104 : Prop :=
  (∀ (K : ℕ) (c : Macro K),
    let C := compile c
    C.states = stateSize c + 1 ∧
    C.program C.exit = .halt ∧
    (∀ pc, C.program pc = .halt → pc = C.exit) ∧
    NoPushFresh C.program ∧
    (∀ (f : Fin K → List Bool) (i : Fin K), ¬ UsesPort c i → ∀ steps,
      (bitStackRun C.program steps ⟨C.entry, Fin.snoc f []⟩).tapes i.castSucc = f i) ∧
    (∀ (f h : Fin K → List Bool) (budget : ℕ), Executes c f h budget →
      let input : BitStackConfig C.states (K+1) := ⟨C.entry, Fin.snoc f []⟩
      let output : BitStackConfig C.states (K+1) := ⟨C.exit, Fin.snoc h []⟩
      (∃ steps ≤ budget, bitStackRun C.program steps input = output) ∧
      bitStackRun C.program budget input = output ∧
      (∀ extra, bitStackRun C.program (budget+extra) input = output) ∧
      (∀ j, (bitStackRun C.program j input).tapes (Fin.last K) = []) ∧
      (∀ j, j ≤ budget →
        bitStackStoredBits (bitStackRun C.program j input) ≤ bitStackStoredBits input+j))) ∧
  (∃ C : ℕ, 0 < C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0 < A.value → A.value < Ω.value → 0 < E.value → E.value ≤ 1 →
    0 < Z.value → Z.value < 1 →
    let r := (computedRawSchedule A Ω T E Z).value
    let L := A.bits + Ω.bits + T.bits + E.bits + Z.bits
    let W := L + r.frequencyBits + 1
    let fuel := C * W^3
    let first := rawInput fullCommands A Ω T E Z
    let last := primaryOutput A Ω T E Z r
    bitStackRun rawScheduleProgram fuel first = last ∧
    rawScheduleProgram last.pc = .halt ∧
    (∀ extra, bitStackRun rawScheduleProgram (fuel+extra) first = last) ∧
    (∀ i : Fin 22, last.tapes ⟨i.val, by omega⟩ =
      signedEncoding (r.integers.getD i.val 0)) ∧
    (∀ i : Fin 10, last.tapes ⟨22+i.val, by omega⟩ =
      (structuralInputs A Ω T E Z).getD i.val []) ∧
    (∀ i : Fin 191, 32 ≤ i.val → last.tapes i = []) ∧
    (∀ j, (bitStackRun rawScheduleProgram j first).tapes 190 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun rawScheduleProgram j first)
      ≤ 2*L+10+fuel)) ∧
  (∃ C : ℕ, 0 < C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0 < A.value → A.value < Ω.value → 0 < E.value → E.value ≤ 1 →
    0 < Z.value → Z.value < 1 →
    let r := (computedRawSchedule A Ω T E Z).value
    let L := A.bits + Ω.bits + T.bits + E.bits + Z.bits
    let W := L + r.frequencyBits + 1
    let fuel := C * W^3
    let first := rawInput serializedCommands A Ω T E Z
    let last := serializedOutput r
    bitStackRun rawScheduleSerializedProgram fuel first = last ∧
    rawScheduleSerializedProgram last.pc = .halt ∧
    (∀ extra, bitStackRun rawScheduleSerializedProgram (fuel+extra) first = last) ∧
    last.tapes 185 = (outputStream r).reverse ∧
    (∀ i : Fin 191, i ≠ 185 → last.tapes i = []) ∧
    (∀ j, (bitStackRun rawScheduleSerializedProgram j first).tapes 190 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits
      (bitStackRun rawScheduleSerializedProgram j first) ≤ 2*L+10+fuel))

example : G104 ↔ RawScheduleProducerPackage := Iff.rfl
example : G104 := raw_schedule_producer_execution
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer.raw_schedule_producer_execution

private def halfInput : BinaryRationalInput := ⟨1,2⟩
private def oneInput : BinaryRationalInput := ⟨1,1⟩
private def timeInput (negative : Bool) : BinaryRationalInput :=
  if negative then ⟨-1,1⟩ else ⟨0,1⟩

private def expectedPayloads (negative : Bool) : List ℤ :=
  if negative then
    [3,4,3,4,18,6,306,54,444,512,-444,512,443,512,2422,886,9,1,12,14,5,8]
  else
    [3,4,3,4,18,6,144,54,111,128,0,128,110,128,604,220,7,0,10,14,5,8]

private def expectedSources (negative : Bool) : List (List Bool) :=
  [[false,true],[false,true],[false,true],[true],
    if negative then [true,true] else [false],
    [true],[false,true],[true],[false,true],[false,true]]

/-- Literal whole-output checks distinguish the original unreduced payloads
from equal rational values, including a zero numerator with denominator 128. -/
theorem all_payloads (negative : Bool) :
    (computedRawSchedule halfInput oneInput (timeInput negative) oneInput halfInput).value.integers =
      expectedPayloads negative := by
  cases negative <;> decide

theorem literal_input_words (negative : Bool) :
    structuralInputs halfInput oneInput (timeInput negative) oneInput halfInput =
      expectedSources negative := by
  cases negative <;> decide

theorem framed_input_lengths :
    (inputStream halfInput oneInput (timeInput false) oneInput halfInput).length = 42 ∧
    (inputStream halfInput oneInput (timeInput true) oneInput halfInput).length = 44 := by
  decide

/-- Consume the actual complete producer for both fixtures. Every one of the
22 output words and all ten retained source words are compared with literals. -/
theorem actual_primary_cases (negative : Bool) :
    ∃ fuel : ℕ,
      let run := bitStackRun rawScheduleProgram fuel
        (rawInput fullCommands halfInput oneInput (timeInput negative) oneInput halfInput)
      (∀ i : Fin 22, run.tapes ⟨i.val, by omega⟩ =
        signedEncoding ((expectedPayloads negative).getD i.val 0)) ∧
      (∀ i : Fin 10, run.tapes ⟨22+i.val, by omega⟩ =
        (expectedSources negative).getD i.val []) ∧
      (∀ i : Fin 191, 32 ≤ i.val → run.tapes i = []) ∧
      rawScheduleProgram run.pc = .halt := by
  obtain ⟨C, _, hC⟩ := (show G104 from raw_schedule_producer_execution).2.1
  have h := hC halfInput oneInput (timeInput negative) oneInput halfInput
    (by norm_num [halfInput, BinaryRationalInput.value])
    (by
      norm_num [halfInput, oneInput, BinaryRationalInput.value]
      change ((1 : ℚ) + 1)⁻¹ < 1
      norm_num)
    (by norm_num [oneInput, BinaryRationalInput.value])
    (by norm_num [oneInput, BinaryRationalInput.value])
    (by norm_num [halfInput, BinaryRationalInput.value])
    (by
      norm_num [halfInput, BinaryRationalInput.value]
      change ((1 : ℚ) + 1)⁻¹ < 1
      norm_num)
  dsimp only at h
  refine ⟨C * ((halfInput.bits + oneInput.bits + (timeInput negative).bits +
    oneInput.bits + halfInput.bits) +
    (computedRawSchedule halfInput oneInput (timeInput negative) oneInput halfInput).value.frequencyBits +
    1)^3, ?_⟩
  dsimp only
  rw [h.1]
  refine ⟨?_, ?_, h.2.2.2.2.2.1, h.2.1⟩
  · intro i
    simpa only [all_payloads negative] using h.2.2.2.1 i
  · intro i
    simpa only [literal_input_words negative] using h.2.2.2.2.1 i

/-- The serialized actual run has exactly one nonempty port, containing the
reverse of the framed 22 literal payload words required by the raw compiler. -/
theorem actual_serialized_cases (negative : Bool) :
    ∃ fuel : ℕ,
      let run := bitStackRun rawScheduleSerializedProgram fuel
        (rawInput serializedCommands halfInput oneInput (timeInput negative) oneInput halfInput)
      run.tapes 185 =
        (((expectedPayloads negative).map rawScheduleSignedEncoding).flatMap rawScheduleFrame).reverse ∧
      (∀ i : Fin 191, i ≠ 185 → run.tapes i = []) ∧
      rawScheduleSerializedProgram run.pc = .halt := by
  obtain ⟨C, _, hC⟩ := (show G104 from raw_schedule_producer_execution).2.2
  have h := hC halfInput oneInput (timeInput negative) oneInput halfInput
    (by norm_num [halfInput, BinaryRationalInput.value])
    (by
      norm_num [halfInput, oneInput, BinaryRationalInput.value]
      change ((1 : ℚ) + 1)⁻¹ < 1
      norm_num)
    (by norm_num [oneInput, BinaryRationalInput.value])
    (by norm_num [oneInput, BinaryRationalInput.value])
    (by norm_num [halfInput, BinaryRationalInput.value])
    (by
      norm_num [halfInput, BinaryRationalInput.value]
      change ((1 : ℚ) + 1)⁻¹ < 1
      norm_num)
  dsimp only at h
  refine ⟨C * ((halfInput.bits + oneInput.bits + (timeInput negative).bits +
    oneInput.bits + halfInput.bits) +
    (computedRawSchedule halfInput oneInput (timeInput negative) oneInput halfInput).value.frequencyBits +
    1)^3, ?_⟩
  dsimp only
  rw [h.1]
  refine ⟨?_, h.2.2.2.2.1, h.2.1⟩
  simpa only [outputStream, rawScheduleOutputStream, all_payloads negative] using h.2.2.2.1

/-- Actual parsing preserves the remaining stream and restores field order. -/
theorem parser_direction_fixture :
    bitStackRun rawScheduleParseFieldProgram 17
      ⟨0, ![rawScheduleFrame [false,true,true] ++ [true,false],[],[]]⟩ =
      ⟨7, ![[true,false],[],[false,true,true]]⟩ := by
  apply congrArg (BitStackConfig.mk (7 : Fin 9))
  funext i
  fin_cases i <;> decide

/-- The serializer prepends reversed framing, including its final delimiter. -/
theorem serializer_direction_fixture :
    bitStackRun rawScheduleSerializeFieldProgram 11
      ⟨0, ![[false,true,true],[true,false]]⟩ =
      ⟨6, ![[],[false,true,true,true,true,false,true,true,false]]⟩ := by
  apply congrArg (BitStackConfig.mk (6 : Fin 7))
  funext i
  fin_cases i <;> decide

theorem reverse_suffix_fixture :
    bitStackRun rawScheduleReverseProgram 7
      ⟨0, ![[true,true,false],[false]]⟩ =
      ⟨3, ![[],[false,true,true,false]]⟩ := by
  apply congrArg (BitStackConfig.mk (3 : Fin 4))
  funext i
  fin_cases i <;> decide

/-- Missing data after a true tag enters the real nonhalting pop sink. -/
theorem malformed_parser_sink :
    bitStackRun rawScheduleParseFieldProgram 2 ⟨0, ![[true],[],[]]⟩ =
      ⟨8, ![[],[],[]]⟩ ∧
    rawScheduleParseFieldProgram 8 ≠ .halt ∧
    (∀ extra, bitStackRun rawScheduleParseFieldProgram (2+extra)
      ⟨0, ![[true],[],[]]⟩ = ⟨8, ![[],[],[]]⟩) := by
  have h : bitStackRun rawScheduleParseFieldProgram 2 ⟨0, ![[true],[],[]]⟩ =
      ⟨8, ![[],[],[]]⟩ := by
    apply congrArg (BitStackConfig.mk (8 : Fin 9))
    funext i
    fin_cases i <;> decide
  refine ⟨h, by decide, ?_⟩
  intro extra
  rw [Nat.add_comm 2 extra, BitStackAssembly.run_add, h]
  exact Function.iterate_fixed (by rfl) extra

#print axioms all_payloads
#print axioms framed_input_lengths
#print axioms actual_primary_cases
#print axioms actual_serialized_cases
#print axioms parser_direction_fixture
#print axioms serializer_direction_fixture
#print axioms reverse_suffix_fixture
#print axioms malformed_parser_sink

end Qatlib.Tests.LCHSRawScheduleProducer
