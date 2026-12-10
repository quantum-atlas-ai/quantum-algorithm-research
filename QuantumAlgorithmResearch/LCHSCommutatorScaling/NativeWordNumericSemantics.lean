import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordDenotationModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordCodecModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWordLoader
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! The native integer fields and phases are read from the original G106
physical output. These bridges do not replace the actual producer execution. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
open Matrix
attribute [local irreducible] computedRawSchedule RawSchedulePreparedWord.parameters
  RawSchedulePreparedWord.referenceOutput

 theorem binaryValue_eq_lsb (bits : Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits=binaryLSBValue bits := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    cases b <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue,binaryLSBValue] at ih ⊢ <;> omega

 theorem numeric_backend_projection (A Ω T E Z : BinaryRationalInput) (i : Fin 96) :
    numericTapes A Ω T E Z (RawSchedulePreparedWord.backendPorts i).castSucc=
      (RawSchedulePreparedWord.referenceOutput A Ω T E Z).tapes i := by
  have h := congrArg (fun x : BitStackConfig 7489 96 => x.tapes i)
    (RawSchedulePreparedWord.backend_view_final A Ω T E Z)
  change (RawSchedulePreparedWord.final A Ω T E Z).tapes
    (RawSchedulePreparedWord.backendPorts i).castSucc=_ at h
  exact h

attribute [local irreducible] numericTapes

 theorem numeric_read_cs (A Ω T E Z : BinaryRationalInput) (j : Fin 2) :
    ((payload (numericTapes A Ω T E Z) (if j=0 then 89 else 100) : ℚ)/
       (payload (numericTapes A Ω T E Z) (if j=0 then 91 else 102) : ℚ),
     (payload (numericTapes A Ω T E Z) (if j=0 then 90 else 101) : ℚ)/
       (payload (numericTapes A Ω T E Z) (if j=0 then 91 else 102) : ℚ))=
      preparedWordReadCS (RawSchedulePreparedWord.referenceOutput A Ω T E Z) j := by
  fin_cases j
  · change ((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue (numericTapes A Ω T E Z 89) : ℚ)/
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue (numericTapes A Ω T E Z 91) : ℚ),
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue (numericTapes A Ω T E Z 90) : ℚ)/
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue (numericTapes A Ω T E Z 91) : ℚ))=
      ((binaryLSBValue ((RawSchedulePreparedWord.referenceOutput A Ω T E Z).tapes 57) : ℚ)/
        (binaryLSBValue ((RawSchedulePreparedWord.referenceOutput A Ω T E Z).tapes 59) : ℚ),
       (binaryLSBValue ((RawSchedulePreparedWord.referenceOutput A Ω T E Z).tapes 58) : ℚ)/
        (binaryLSBValue ((RawSchedulePreparedWord.referenceOutput A Ω T E Z).tapes 59) : ℚ))
    have hC := numeric_backend_projection A Ω T E Z 57
    change numericTapes A Ω T E Z 89=(RawSchedulePreparedWord.referenceOutput A Ω T E Z).tapes 57 at hC
    have hS := numeric_backend_projection A Ω T E Z 58
    change numericTapes A Ω T E Z 90=(RawSchedulePreparedWord.referenceOutput A Ω T E Z).tapes 58 at hS
    have hD := numeric_backend_projection A Ω T E Z 59
    change numericTapes A Ω T E Z 91=(RawSchedulePreparedWord.referenceOutput A Ω T E Z).tapes 59 at hD
    rw [hC,hS,hD]
    simp only [binaryValue_eq_lsb]
  · change ((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue (numericTapes A Ω T E Z 100) : ℚ)/
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue (numericTapes A Ω T E Z 102) : ℚ),
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue (numericTapes A Ω T E Z 101) : ℚ)/
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue (numericTapes A Ω T E Z 102) : ℚ))=
      ((binaryLSBValue ((RawSchedulePreparedWord.referenceOutput A Ω T E Z).tapes 68) : ℚ)/
        (binaryLSBValue ((RawSchedulePreparedWord.referenceOutput A Ω T E Z).tapes 70) : ℚ),
       (binaryLSBValue ((RawSchedulePreparedWord.referenceOutput A Ω T E Z).tapes 69) : ℚ)/
        (binaryLSBValue ((RawSchedulePreparedWord.referenceOutput A Ω T E Z).tapes 70) : ℚ))
    have hC := numeric_backend_projection A Ω T E Z 68
    change numericTapes A Ω T E Z 100=(RawSchedulePreparedWord.referenceOutput A Ω T E Z).tapes 68 at hC
    have hS := numeric_backend_projection A Ω T E Z 69
    change numericTapes A Ω T E Z 101=(RawSchedulePreparedWord.referenceOutput A Ω T E Z).tapes 69 at hS
    have hD := numeric_backend_projection A Ω T E Z 70
    change numericTapes A Ω T E Z 102=(RawSchedulePreparedWord.referenceOutput A Ω T E Z).tapes 70 at hD
    rw [hC,hS,hD]
    simp only [binaryValue_eq_lsb]

 theorem phase_code_decode (a b : Bool) :
    phaseCodeValue ⟨Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue [a,b]%4,Nat.mod_lt _ (by decide)⟩=
      selectPhaseCodeValue [a,b] := by
  cases a <;> cases b <;> decide

 theorem payoff_integer_circle (N : ℤ) (D k : ℕ) :
    let w := integerDyadicPayoff N D k
    w.cosine*w.cosine+w.sine*w.sine=w.den*w.den := by
  dsimp only [integerDyadicPayoff,IntegerDyadicCall.value]
  ring

theorem numeric_weight_view (A Ω T E Z : BinaryRationalInput) :
    phaseWeightPrepareView (preparedWordDataView
      (RawSchedulePreparedWord.referenceOutput A Ω T E Z))=(
      let p := RawSchedulePreparedWord.parameters A Ω T E Z
      phaseWeightPrepareOutput p.negative p.numerator p.denominator p.precision
        p.scale p.prepare p.signs p.magnitudes) := by
  rw [RawSchedulePreparedWord.reference_data_view]
  let p := RawSchedulePreparedWord.parameters A Ω T E Z
  have h := binary_phase_weight_prepare_execution p.negative p.numerator p.denominator
    p.precision p.scale p.prepare p.signs p.magnitudes
    (RawSchedulePreparedWord.reference_denominator_pos A Ω T E Z)
  have hv := h.2.2.1
  rw [h.1] at hv
  exact hv

theorem numeric_weight_tape (A Ω T E Z : BinaryRationalInput) (i : Fin 50) :
    numericTapes A Ω T E Z
      (RawSchedulePreparedWord.backendPorts
        (preparedWordLeftPorts (phaseWeightRightPorts i).castSucc).castSucc).castSucc=(
      let p := RawSchedulePreparedWord.parameters A Ω T E Z
      (phaseWeightPrepareOutput p.negative p.numerator p.denominator p.precision
        p.scale p.prepare p.signs p.magnitudes).tapes i) := by
  rw [numeric_backend_projection]
  exact congrArg (fun x : BitStackConfig 2897 50 => x.tapes i)
    (numeric_weight_view A Ω T E Z)

def rotationPort (j : Fin 2) (field : Fin 3) : Fin 191 :=
  ⟨(if j=0 then 89 else 100)+field.val,by have := field.isLt; split_ifs <;> omega⟩

def rotationReference (A Ω T E Z : BinaryRationalInput) (j : Fin 2) :
    BitStackConfig 1397 32 :=
  let p := RawSchedulePreparedWord.parameters A Ω T E Z
  weightPrepareReference (phaseWeightMagnitudes p.negative p.numerator p.denominator
    p.precision p.scale p.signs p.magnitudes) p.prepare j

attribute [local irreducible] weightPrepareReference phaseWeightMagnitudes

theorem rotation_tape_eq (A Ω T E Z : BinaryRationalInput) (j : Fin 2) (field : Fin 3) :
    numericTapes A Ω T E Z (rotationPort j field)=
      (rotationReference A Ω T E Z j).tapes ⟨26+field.val,by omega⟩ := by
  fin_cases j <;> fin_cases field
  · exact numeric_weight_tape A Ω T E Z 17
  · exact numeric_weight_tape A Ω T E Z 18
  · exact numeric_weight_tape A Ω T E Z 19
  · exact numeric_weight_tape A Ω T E Z 28
  · exact numeric_weight_tape A Ω T E Z 29
  · exact numeric_weight_tape A Ω T E Z 30

theorem rotation_tape_canonical (A Ω T E Z : BinaryRationalInput)
    (j : Fin 2) (field : Fin 3) :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue (numericTapes A Ω T E Z (rotationPort j field))).bits=
      numericTapes A Ω T E Z (rotationPort j field) := by
  rw [rotation_tape_eq]
  have hbits : ∃ value : ℕ,
      (rotationReference A Ω T E Z j).tapes ⟨26+field.val,by omega⟩=value.bits := by
    unfold rotationReference weightPrepareReference
    fin_cases field <;> exact ⟨_,rfl⟩
  obtain ⟨value,hvalue⟩ := hbits
  rw [hvalue,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits]

 theorem numeric_select_tape (A Ω T E Z : BinaryRationalInput) (j : Fin 3) :
    numericTapes A Ω T E Z ⟨123+j.val,by omega⟩=
      (preparedWordSelectView (RawSchedulePreparedWord.referenceOutput A Ω T E Z)).tapes
        ⟨3+j.val,by omega⟩ := by
  fin_cases j
  · exact numeric_backend_projection A Ω T E Z 91
  · exact numeric_backend_projection A Ω T E Z 92
  · exact numeric_backend_projection A Ω T E Z 93

 theorem numeric_select_shape (A Ω T E Z : BinaryRationalInput) (j : Fin 3) :
    numericTapes A Ω T E Z ⟨123+j.val,by omega⟩=(
      let p := RawSchedulePreparedWord.parameters A Ω T E Z
      selectPhaseCode (phaseWeightCoefficients p.negative p.numerator p.denominator
        p.precision p.scale p.signs p.magnitudes) j) := by
  rw [numeric_select_tape,RawSchedulePreparedWord.reference_select_view]
  fin_cases j <;> rfl

 theorem numeric_select_length (A Ω T E Z : BinaryRationalInput) (j : Fin 3) :
    (numericTapes A Ω T E Z ⟨123+j.val,by omega⟩).length=2 := by
  rw [numeric_select_shape]
  fin_cases j <;> simp [selectPhaseCode]
  split <;> rfl

private theorem phase_code_of_length (bits : Bits) (h : bits.length=2) :
    phaseCodeValue ⟨Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits%4,Nat.mod_lt _ (by decide)⟩=
      selectPhaseCodeValue bits := by
  cases bits with
  | nil => simp at h
  | cons a bits =>
    cases bits with
    | nil => simp at h
    | cons b bits =>
      cases bits with
      | nil => exact phase_code_decode a b
      | cons c bits => simp at h

 theorem numeric_phase_value (A Ω T E Z : BinaryRationalInput) (j : Fin 3) :
    phaseCodeValue (phaseCode (numericTapes A Ω T E Z) ⟨123+j.val,by omega⟩)=
      selectPhaseCodeValue
        ((preparedWordSelectView (RawSchedulePreparedWord.referenceOutput A Ω T E Z)).tapes
          ⟨3+j.val,by omega⟩) := by
  unfold phaseCode payload
  rw [← numeric_select_tape]
  exact phase_code_of_length _ (numeric_select_length A Ω T E Z j)

 theorem numeric_phase_table (A Ω T E Z : BinaryRationalInput) :
    nativePhaseTable (phaseCode (numericTapes A Ω T E Z) 123)
      (phaseCode (numericTapes A Ω T E Z) 124)
      (phaseCode (numericTapes A Ω T E Z) 125)=
      selectPhaseTableData (preparedWordSelectView
        (RawSchedulePreparedWord.referenceOutput A Ω T E Z)) := by
  have h0 := numeric_phase_value A Ω T E Z 0
  have h1 := numeric_phase_value A Ω T E Z 1
  have h2 := numeric_phase_value A Ω T E Z 2
  change phaseCodeValue (phaseCode (numericTapes A Ω T E Z) 123)=
    selectPhaseCodeValue ((preparedWordSelectView
      (RawSchedulePreparedWord.referenceOutput A Ω T E Z)).tapes 3) at h0
  change phaseCodeValue (phaseCode (numericTapes A Ω T E Z) 124)=
    selectPhaseCodeValue ((preparedWordSelectView
      (RawSchedulePreparedWord.referenceOutput A Ω T E Z)).tapes 4) at h1
  change phaseCodeValue (phaseCode (numericTapes A Ω T E Z) 125)=
    selectPhaseCodeValue ((preparedWordSelectView
      (RawSchedulePreparedWord.referenceOutput A Ω T E Z)).tapes 5) at h2
  funext x y
  simp only [nativePhaseTable,selectPhaseTableData,h0,h1,h2]

theorem numeric_rotation_den_pos (A Ω T E Z : BinaryRationalInput) (j : Fin 2) :
    0 < payload (numericTapes A Ω T E Z) (if j=0 then 91 else 102) := by
  let p := RawSchedulePreparedWord.parameters A Ω T E Z
  have h := binary_phase_weight_prepare_execution p.negative p.numerator p.denominator
    p.precision p.scale p.prepare p.signs p.magnitudes
    (RawSchedulePreparedWord.reference_denominator_pos A Ω T E Z)
  have h0 := h.2.2.2.2.1
  have h1 := h.2.2.2.2.2.1
  rw [h.2.2.1] at h0 h1
  have ht0 := numeric_weight_tape A Ω T E Z 19
  have ht1 := numeric_weight_tape A Ω T E Z 30
  change numericTapes A Ω T E Z 91=_ at ht0
  change numericTapes A Ω T E Z 102=_ at ht1
  fin_cases j
  · change 0 < Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue (numericTapes A Ω T E Z 91)
    rw [ht0,binaryValue_eq_lsb]
    exact h0
  · change 0 < Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue (numericTapes A Ω T E Z 102)
    rw [ht1,binaryValue_eq_lsb]
    exact h1

theorem reference_cs_circle (A Ω T E Z : BinaryRationalInput) (j : Fin 2) :
    (preparedWordReadCS (RawSchedulePreparedWord.referenceOutput A Ω T E Z) j).1^2+
      (preparedWordReadCS (RawSchedulePreparedWord.referenceOutput A Ω T E Z) j).2^2=1 := by
  let p := RawSchedulePreparedWord.parameters A Ω T E Z
  have h := binary_phase_weight_prepare_execution p.negative p.numerator p.denominator
    p.precision p.scale p.prepare p.signs p.magnitudes
    (RawSchedulePreparedWord.reference_denominator_pos A Ω T E Z)
  have hc := phase_weight_prepare_machine_data p.negative p.numerator p.denominator
    p.precision p.scale p.prepare p.signs p.magnitudes
    (RawSchedulePreparedWord.reference_denominator_pos A Ω T E Z) j
  rw [h.2.2.1] at hc
  unfold preparedWordReadCS
  rw [numeric_weight_view,hc.1]
  exact rationalPayoffCS_circle _ _

theorem rotationFrom_legal (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (j : Fin 2) (inv : Bool) :
    (rotationFrom (numericTapes A Ω T E Z) j inv).Legal n := by
  let c := payload (numericTapes A Ω T E Z) (if j=0 then 89 else 100)
  let s := payload (numericTapes A Ω T E Z) (if j=0 then 90 else 101)
  let d := payload (numericTapes A Ω T E Z) (if j=0 then 91 else 102)
  have hd : 0<d := numeric_rotation_den_pos A Ω T E Z j
  have hdq : (d : ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hcs : ((c : ℚ)/(d : ℚ))^2+((s : ℚ)/(d : ℚ))^2=1 := by
    calc
      _ = (preparedWordReadCS (RawSchedulePreparedWord.referenceOutput A Ω T E Z) j).1^2+
          (preparedWordReadCS (RawSchedulePreparedWord.referenceOutput A Ω T E Z) j).2^2 :=
        congrArg (fun cs : ℚ×ℚ => cs.1^2+cs.2^2) (numeric_read_cs A Ω T E Z j)
      _ = 1 := reference_cs_circle A Ω T E Z j
  rw [div_pow,div_pow,←add_div] at hcs
  have hrat : (c : ℚ)^2+(s : ℚ)^2=(d : ℚ)^2 :=
    (div_eq_one_iff_eq (pow_ne_zero 2 hdq)).mp hcs
  have hnat : c^2+s^2=d^2 := by exact_mod_cast hrat
  exact ⟨hd,by simpa only [pow_two] using hnat⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
