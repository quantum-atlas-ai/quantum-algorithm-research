import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWord
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA

/-! Independent complete G106 contract, literal encoding boundaries and
consumers of one actual original-input producer/loader/kernel run. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
noncomputable section
namespace Qatlib.Tests.LCHSRawSchedulePreparedWord
open QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackMacro BitStackComposition RawScheduleProducer RawSchedulePreparedWord
open Matrix

/-- Independently complete expected endpoint, with every original conjunct. -/
def G106 : Prop :=
  ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    let r := (computedRawSchedule A Ω T E Z).value
    let L := A.bits+Ω.bits+T.bits+E.bits+Z.bits
    let W := L+r.frequencyBits+1
    let fuel := C*W^5
    let first := initial A Ω T E Z
    let run := bitStackRun program fuel first
    let view := backendView run
    run=final A Ω T E Z ∧
    view=referenceOutput A Ω T E Z ∧
    (∀ i : Fin 32,run.tapes (retainedPort i)=
      outputTapes A Ω T E Z r (retainedPort i)) ∧
    (∀ i : Fin 191, 128 ≤ i.val → run.tapes i=[]) ∧
    program run.pc=.halt ∧
    (∀ extra,bitStackRun program (fuel+extra) first=run) ∧
    (∀ j,(bitStackRun program j first).tapes 190=[]) ∧
    (∀ j,j≤fuel → bitStackStoredBits (bitStackRun program j first)≤2*L+10+fuel) ∧
    preparedWordDataView view=(
      let p := parameters A Ω T E Z
      binaryPhaseWeightPrepareOutput p.negative p.numerator p.denominator
        p.precision p.scale p.prepare p.signs p.magnitudes) ∧
    preparedWordSelectView view=(
      let p := parameters A Ω T E Z
      binarySelectPhaseOutput (phaseWeightCoefficients p.negative p.numerator
        p.denominator p.precision p.scale p.signs p.magnitudes)) ∧
    let c := rationalGeneratedCoefficients A.value Ω.value T.value E.value
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ),
      let actual := preparedPhysicalAAWord n p q view i₀ rounds
      let plain := localPhysicalAAWord n p q c.1 c.2.1 c.2.2 r.prepareBits i₀ rounds
      actual=plain ∧
      adjointQueryCount actual=2*rounds+1 ∧
      adjointGateCount actual=(2*rounds+1)*(2*n+5)+rounds*
        ((localSourceSteps (2+n) (localDataJoin n (explicitThreeLabelCode none,i₀))).length+1) ∧
      (∀ (O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
        (ψ : Qatlib.Foundations.PureStateMath.QState (LocalPhysicalRegister n)),
        evaluate O actual *ᵥ ψ=evaluate O plain *ᵥ ψ)

example : G106 ↔ RawSchedulePreparedWordSpecification := Iff.rfl
example : G106 := raw_schedule_prepared_word_execution
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWord.raw_schedule_prepared_word_execution

private def halfInput : BinaryRationalInput := ⟨1,2⟩
private def oneInput : BinaryRationalInput := ⟨1,1⟩
private def unreducedHalfInput : BinaryRationalInput := ⟨2,4⟩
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

private def kernelInputPorts : List (Fin 96) := [0,1,2,3,36,37,38,39,40,41,43]

/-- Literal expectations distinguish signed phase/coefficient words from the
unsigned denominator, precision, scale and PREPARE fields. -/
private def expectedKernelFields (negative : Bool) : List (List Bool) :=
  if negative then
    [true :: (444 : ℕ).bits,(512 : ℕ).bits,(12 : ℕ).bits,[true],
      [false,true],[false,false,true],[false,true],[false,true],
      false :: (444 : ℕ).bits,false :: (512 : ℕ).bits,(14 : ℕ).bits]
  else
    [[false],(128 : ℕ).bits,(10 : ℕ).bits,[],
      [false,true],[false,false,true],[false,true],[false,true],
      false :: (111 : ℕ).bits,false :: (128 : ℕ).bits,(14 : ℕ).bits]

theorem all_original_payloads (negative : Bool) :
    (computedRawSchedule halfInput oneInput (timeInput negative) oneInput halfInput).value.integers =
      expectedPayloads negative := by
  cases negative <;> decide

theorem all_original_source_words (negative : Bool) :
    structuralInputs halfInput oneInput (timeInput negative) oneInput halfInput =
      expectedSources negative := by
  cases negative <;> decide

/-- This is the old kernel's complete nonempty input boundary. In particular,
the frequency denominator at local41 keeps a false sign bit. -/
theorem eleven_kernel_input_fields (negative : Bool) :
    kernelInputPorts.map
      ((referenceInput halfInput oneInput (timeInput negative) oneInput halfInput).tapes) =
      expectedKernelFields negative := by
  cases negative <;> decide

theorem source_input_lengths_and_widths :
    (rawScheduleInputStream halfInput oneInput (timeInput false) oneInput halfInput).length = 42 ∧
    (rawScheduleInputStream halfInput oneInput (timeInput true) oneInput halfInput).length = 44 ∧
    halfInput.bits+oneInput.bits+(timeInput false).bits+oneInput.bits+halfInput.bits+
      (computedRawSchedule halfInput oneInput (timeInput false) oneInput halfInput).value.frequencyBits+1 = 24 ∧
    halfInput.bits+oneInput.bits+(timeInput true).bits+oneInput.bits+halfInput.bits+
      (computedRawSchedule halfInput oneInput (timeInput true) oneInput halfInput).value.frequencyBits+1 = 27 := by
  decide

/-- Exact loader fees include scratch restoration, all six header changes,
and the final skip. They are not only payload-size estimates. -/
theorem literal_loader_budgets :
    loaderBudget (primaryFrame halfInput oneInput (timeInput false) oneInput halfInput
      (computedRawSchedule halfInput oneInput (timeInput false) oneInput halfInput).value) = 271 ∧
    loaderBudget (primaryFrame halfInput oneInput (timeInput true) oneInput halfInput
      (computedRawSchedule halfInput oneInput (timeInput true) oneInput halfInput).value) = 351 := by
  decide

/-- Equal rational values need not have equal original source bytes. -/
theorem unreduced_source_boundary :
    unreducedHalfInput.value = halfInput.value ∧
    (referenceInput unreducedHalfInput oneInput (timeInput false) oneInput halfInput).tapes 36 =
      [false,false,true] ∧
    (referenceInput unreducedHalfInput oneInput (timeInput false) oneInput halfInput).tapes 37 =
      [false,false,false,true] ∧
    (primaryFrame unreducedHalfInput oneInput (timeInput false) oneInput halfInput
      (computedRawSchedule unreducedHalfInput oneInput (timeInput false) oneInput halfInput).value) 22 =
      [false,false,true] ∧
    (primaryFrame unreducedHalfInput oneInput (timeInput false) oneInput halfInput
      (computedRawSchedule unreducedHalfInput oneInput (timeInput false) oneInput halfInput).value) 23 =
      [false,false,true] := by
  constructor
  · change ((1 : ℚ)+1) / (((1 : ℚ)+1)+((1 : ℚ)+1)) = 1/((1 : ℚ)+1)
    norm_num
  · decide

/-- Reuse the exact physical-domain proof that passed the G104/G105 fixtures;
the PosNum2 cast reduces to1+1 rather than directly to the rational numeral2. -/
theorem fixture_physical_domain :
    0 < halfInput.value ∧ halfInput.value < oneInput.value ∧
    0 < oneInput.value ∧ oneInput.value ≤ 1 ∧
    0 < halfInput.value ∧ halfInput.value < 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [halfInput, BinaryRationalInput.value]
  · norm_num [halfInput, oneInput, BinaryRationalInput.value]
    change ((1 : ℚ) + 1)⁻¹ < 1
    norm_num
  · norm_num [oneInput, BinaryRationalInput.value]
  · norm_num [oneInput, BinaryRationalInput.value]
  · norm_num [halfInput, BinaryRationalInput.value]
  · norm_num [halfInput, BinaryRationalInput.value]
    change ((1 : ℚ) + 1)⁻¹ < 1
    norm_num


/-- Both literal inputs consume the same global fixed program. The actual
96-stack view, all retained32 source/payload words, cleanup, prefix resources,
data/SELECT views and original finite word belong to this one run. -/
theorem actual_original_input_cases (negative : Bool) :
    ∃ fuel : ℕ,
      let r := (computedRawSchedule halfInput oneInput (timeInput negative) oneInput halfInput).value
      let L := halfInput.bits+oneInput.bits+(timeInput negative).bits+oneInput.bits+halfInput.bits
      let first := initial halfInput oneInput (timeInput negative) oneInput halfInput
      let run := bitStackRun program fuel first
      let view := backendView run
      run = final halfInput oneInput (timeInput negative) oneInput halfInput ∧
      view = referenceOutput halfInput oneInput (timeInput negative) oneInput halfInput ∧
      (∀ i : Fin 22, run.tapes (retainedPort ⟨i.val, by omega⟩) =
        signedEncoding ((expectedPayloads negative).getD i.val 0)) ∧
      (∀ i : Fin 10, run.tapes (retainedPort ⟨22+i.val, by omega⟩) =
        (expectedSources negative).getD i.val []) ∧
      (∀ i : Fin 191, 128 ≤ i.val → run.tapes i = []) ∧
      program run.pc = .halt ∧
      (∀ extra, bitStackRun program (fuel+extra) first = run) ∧
      (∀ j, (bitStackRun program j first).tapes 190 = []) ∧
      (∀ j, j ≤ fuel →
        bitStackStoredBits (bitStackRun program j first) ≤ 2*L+10+fuel) ∧
      preparedWordDataView view = (
        let p := parameters halfInput oneInput (timeInput negative) oneInput halfInput
        binaryPhaseWeightPrepareOutput p.negative p.numerator p.denominator
          p.precision p.scale p.prepare p.signs p.magnitudes) ∧
      preparedWordSelectView view = (
        let p := parameters halfInput oneInput (timeInput negative) oneInput halfInput
        binarySelectPhaseOutput (phaseWeightCoefficients p.negative p.numerator
          p.denominator p.precision p.scale p.signs p.magnitudes)) ∧
      let c := rationalGeneratedCoefficients halfInput.value oneInput.value
        (timeInput negative).value oneInput.value
      ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ),
        let actual := preparedPhysicalAAWord n p q view i₀ rounds
        let plain := localPhysicalAAWord n p q c.1 c.2.1 c.2.2 r.prepareBits i₀ rounds
        actual = plain ∧
        adjointQueryCount actual = 2*rounds+1 ∧
        adjointGateCount actual = (2*rounds+1)*(2*n+5)+rounds*
          ((localSourceSteps (2+n)
            (localDataJoin n (explicitThreeLabelCode none,i₀))).length+1) ∧
        (∀ (O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
          (ψ : Qatlib.Foundations.PureStateMath.QState (LocalPhysicalRegister n)),
          evaluate O actual *ᵥ ψ = evaluate O plain *ᵥ ψ) := by
  obtain ⟨C, _, hC⟩ := (show G106 from raw_schedule_prepared_word_execution)
  rcases fixture_physical_domain with ⟨ha, haw, he, he₁, hz, hz₁⟩
  have h := hC halfInput oneInput (timeInput negative) oneInput halfInput
    ha haw he he₁ hz hz₁
  dsimp only at h
  rcases h with
    ⟨hfinal, hview, hretained, hclean, hhalt, hpadding, hfresh, hspace,
      hdata, hselect, hword⟩
  refine ⟨C * ((halfInput.bits+oneInput.bits+(timeInput negative).bits+
    oneInput.bits+halfInput.bits) +
    (computedRawSchedule halfInput oneInput (timeInput negative) oneInput halfInput).value.frequencyBits+
    1)^5, ?_⟩
  dsimp only
  refine ⟨hfinal, hview, ?_, ?_, hclean, hhalt, hpadding, hfresh, hspace,
    hdata, hselect, hword⟩
  · intro i
    let k : Fin 32 := ⟨i.val, by omega⟩
    have hi := hretained k
    simpa only [k, retainedPort, outputTapes, ite_eq_left i.isLt,
      all_original_payloads negative] using hi
  · intro i
    let k : Fin 32 := ⟨22+i.val, by omega⟩
    have hi := hretained k
    have hnot : ¬22+i.val<22 := by omega
    have hlt : 22+i.val<32 := by omega
    have hindex : 22+i.val-22=i.val := by omega
    simpa only [k, retainedPort, outputTapes, ite_eq_right hnot, ite_eq_left hlt,
      hindex, all_original_source_words negative] using hi

#print axioms all_original_payloads
#print axioms all_original_source_words
#print axioms eleven_kernel_input_fields
#print axioms source_input_lengths_and_widths
#print axioms literal_loader_budgets
#print axioms unreduced_source_boundary
#print axioms fixture_physical_domain
#print axioms actual_original_input_cases

end Qatlib.Tests.LCHSRawSchedulePreparedWord
