import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordNumericSemantics
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Emitter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Complete independent G107 endpoint and concrete consumers of the actual
original-input native machine. The literal fixtures retain every charged
record and the actual unreduced numerical fields. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
noncomputable section
namespace Qatlib.Tests.LCHSNativeWordEndpoint
open Turing Matrix QuantumAlgorithmResearch.LCHSCommutatorScaling
open NativeWord


/-- Independent complete generated semantics, for a separate alignment check. -/
def GeneratedSemanticsExpected (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) : Prop :=
  let r := (computedRawSchedule A Ω T E Z).value
  let c := rationalGeneratedCoefficients A.value Ω.value T.value E.value
  let ops := expectedOps A Ω T E Z n p q i₀ rounds
  let actual := denote n ops
  let plain := localPhysicalAAWord n p q c.1 c.2.1 c.2.2 r.prepareBits i₀ rounds
  decode (expectedOutput A Ω T E Z n p q i₀ rounds)=some (n,ops) ∧
  Legal n ops ∧
  actual=plain ∧
  adjointQueryCount actual=2*rounds+1 ∧
  adjointGateCount actual=(2*rounds+1)*(2*n+5)+rounds*
    ((localSourceSteps (2+n) (localDataJoin n (explicitThreeLabelCode none,i₀))).length+1) ∧
  ops.length=adjointQueryCount actual+adjointGateCount actual ∧
  (∀ op ∈ ops,match denoteOpcode n op with
    | .gate U => U ∈ Matrix.unitaryGroup (LocalPhysicalRegister n) ℂ
    | _ => True) ∧
  (∀ (O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (LocalPhysicalRegister n)),
    evaluate O actual *ᵥ ψ=evaluate O plain *ᵥ ψ) ∧
  (∀ O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ,
    O ∈ Matrix.unitaryGroup (LocalPhysicalRegister n) ℂ →
    evaluate O actual ∈ Matrix.unitaryGroup (LocalPhysicalRegister n) ℂ)

example (A Ω T E Z : BinaryRationalInput) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (rounds : ℕ) :
    GeneratedSemanticsExpected A Ω T E Z n p q i₀ rounds ↔
      GeneratedSemantics A Ω T E Z n p q i₀ rounds := Iff.rfl

/-- The complete two-layer endpoint with GeneratedSemantics expanded inline.
No main specification, codec theorem or semantic package abbreviates a layer. -/
def G107 : Prop :=
  ∃ (q₀ : ℕ) (N : TM0.Machine (Option Bool) (Fin (q₀+1))) (C : ℕ),
    0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ),
    let H := budgetParameter A Ω T E Z n p q i₀ rounds
    let first := NativeWordMachine.initial A Ω T E Z n p q i₀ rounds
    let output := expectedOutput A Ω T E Z n p q i₀ rounds
    ∃ (numericSteps builderSteps emitterSteps steps : ℕ)
      (numericVar finalVar : NativeWordMachine.Local)
      (builderCfg emitterCfg : StackConfig),
      0<numericSteps ∧ numericSteps<builderSteps ∧ builderSteps<emitterSteps ∧
      emitterSteps<steps ∧ steps≤C*H^12 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program numericSteps first=
        some (numericCheckpoint A Ω T E Z n p q i₀ rounds numericVar) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program builderSteps first=some builderCfg ∧
      builderCfg.l=some .seed ∧
      (∀ i : Fin 7,builderCfg.stk (.builder (NativeWordBuilder.outputBank i))=
        (expectedBuffer A Ω T E Z n p q i₀ rounds i).reverse) ∧
      (∀ i : Fin 191,builderCfg.stk (.builder (.numeric i))=numericTapes A Ω T E Z i) ∧
      (∀ i : Fin 5,builderCfg.stk (.builder (.meta i))=metadata n p q i₀ rounds i ∧
        builderCfg.stk (.metadataReverse i)=(metadata n p q i₀ rounds i).reverse) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program emitterSteps first=some emitterCfg ∧
      emitterCfg.l=some (.emitter (.start 0)) ∧
      (∀ s : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Emitter.Slot,emitterCfg.stk (.emitter s)=
        (Function.update (fun _ => []) (.inl .tag)
          (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emitterInput fixedPlan (expectedParameters A Ω T E Z n p q i₀ rounds) 0).reverse) s) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program steps first=
        some (NativeWordMachine.final output finalVar) ∧
      TM2.step NativeWordMachine.program (NativeWordMachine.final output finalVar)=none ∧
      (∀ j<steps,∃ cfg : StackConfig,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program j first=some cfg ∧ cfg.l≠none) ∧
      (∀ extra,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program (steps+1+extra) first=none) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock NativeWordMachine.program steps first≤C*H^12 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock NativeWordMachine.program steps first≤C*H^12 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight NativeWordMachine.program steps first≤C*H^12 ∧
      1+(combinedInput A Ω T E Z n p q i₀ rounds).length+output.length≤C*H ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Runs N (combinedInput A Ω T E Z n p q i₀ rounds) output
        (C*H^12) (C*H^12) ∧
      let r := (computedRawSchedule A Ω T E Z).value
      let c := rationalGeneratedCoefficients A.value Ω.value T.value E.value
      let ops := expectedOps A Ω T E Z n p q i₀ rounds
      let actual := denote n ops
      let plain := localPhysicalAAWord n p q c.1 c.2.1 c.2.2 r.prepareBits i₀ rounds
      decode (expectedOutput A Ω T E Z n p q i₀ rounds)=some (n,ops) ∧
      Legal n ops ∧
      actual=plain ∧
      adjointQueryCount actual=2*rounds+1 ∧
      adjointGateCount actual=(2*rounds+1)*(2*n+5)+rounds*
        ((localSourceSteps (2+n) (localDataJoin n (explicitThreeLabelCode none,i₀))).length+1) ∧
      ops.length=adjointQueryCount actual+adjointGateCount actual ∧
      (∀ op ∈ ops,match denoteOpcode n op with
        | .gate U => U ∈ Matrix.unitaryGroup (LocalPhysicalRegister n) ℂ
        | _ => True) ∧
      (∀ (O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
        (ψ : Qatlib.Foundations.PureStateMath.QState (LocalPhysicalRegister n)),
        evaluate O actual *ᵥ ψ=evaluate O plain *ᵥ ψ) ∧
      (∀ O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ,
        O ∈ Matrix.unitaryGroup (LocalPhysicalRegister n) ℂ →
        evaluate O actual ∈ Matrix.unitaryGroup (LocalPhysicalRegister n) ℂ)

example : G107 ↔ NativeWordSpecification := Iff.rfl

private def halfInput : BinaryRationalInput := ⟨1,2⟩
private def oneInput : BinaryRationalInput := ⟨1,1⟩
private def zeroTime : BinaryRationalInput := ⟨0,1⟩
private def emptyPauli : Fin 0 → Fin 4 := fun i => Fin.elim0 i
private def emptyBasis : Reg 0 := fun i => Fin.elim0 i
private def pauliY : Fin 1 → Fin 4 := fun _ => 2
private def pauliZ : Fin 1 → Fin 4 := fun _ => 3
private def trueBasis : Reg 1 := fun _ => true

/-- At k=14 the sqrt(1) lower endpoint is (2^14-1)/2^14, so the
unreduced common denominator is (2^15-1)^2=1073676289.
Actual unsigned payoff fields at t0 retain their unreduced common
denominator. Replacing them with1,0,1 would change the emitted bytes. -/
def UnreducedRotationFieldsTarget : Prop :=
  let x := RawSchedulePreparedWord.referenceOutput halfInput oneInput zeroTime oneInput halfInput
  x.tapes 57 = (1073676289 : ℕ).bits ∧ x.tapes 58 = [] ∧ x.tapes 59 = (1073676289 : ℕ).bits ∧
  x.tapes 68 = (1073676289 : ℕ).bits ∧ x.tapes 69 = [] ∧ x.tapes 70 = (1073676289 : ℕ).bits

private def expectedZeroW : List QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.Opcode :=
  [.rotation 0 (1073676289) 0 (1073676289) true,
   .rotation 1 (1073676289) 0 (1073676289) true,
   .phase 0 0 0 false,
   .rotation 1 (1073676289) 0 (1073676289) false,
   .rotation 0 (1073676289) 0 (1073676289) false]

private def expectedZeroWadj : List QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.Opcode :=
  [.rotation 0 (1073676289) 0 (1073676289) true,
   .rotation 1 (1073676289) 0 (1073676289) true,
   .phase 0 0 0 true,
   .rotation 1 (1073676289) 0 (1073676289) false,
   .rotation 0 (1073676289) 0 (1073676289) false]

/-- Independent38-record literal: correction, descending data flips,
elementwise-adjoint Toffoli, central Z, reverse Toffoli, descending flips. -/
private def expectedZeroSource : List QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.Opcode :=
  [.x 2,.rzPi 2,.x 2,.x 1,.x 0,
   .h 2,.cx 1 2,.t 2,.cx 0 2,.tdg 2,.cx 1 2,.t 2,.cx 0 2,
   .tdg 1,.tdg 2,.h 2,.cx 0 1,.tdg 0,.t 1,.cx 0 1,
   .rzPi 2,
   .cx 0 1,.tdg 1,.t 0,.cx 0 1,.h 2,.t 2,.t 1,.cx 0 2,
   .tdg 2,.cx 1 2,.t 2,.cx 0 2,.tdg 2,.cx 1 2,.h 2,
   .x 1,.x 0]

private def expectedZeroRoundOne : List QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.Opcode :=
  expectedZeroW ++ [.forward] ++ expectedZeroSource ++ [.backward] ++
    expectedZeroWadj ++ [.mark] ++ expectedZeroW ++ [.forward]

/-- All native records remain, including the four identity rotations and
identity SELECT phase at t0. These targets do not optimize away charged gates. -/
def ZeroDataZeroRoundMachineTarget : Prop :=
  let bits := NativeWord.encode 0 (expectedZeroW ++ [.forward])
  let first := NativeWordMachine.initial halfInput oneInput zeroTime oneInput halfInput
    0 emptyPauli emptyPauli emptyBasis 0
  ∃ (ticks : ℕ) (v : NativeWordMachine.Local),
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program ticks first =
      some (NativeWordMachine.final bits v) ∧
    TM2.step NativeWordMachine.program (NativeWordMachine.final bits v) = none ∧
    (∀ extra, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program (ticks+1+extra) first = none)

def ZeroDataOneRoundMachineTarget : Prop :=
  let bits := NativeWord.encode 0 expectedZeroRoundOne
  let first := NativeWordMachine.initial halfInput oneInput zeroTime oneInput halfInput
    0 emptyPauli emptyPauli emptyBasis 1
  ∃ (ticks : ℕ) (v : NativeWordMachine.Local),
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program ticks first =
      some (NativeWordMachine.final bits v) ∧
    TM2.step NativeWordMachine.program (NativeWordMachine.final bits v) = none ∧
    (∀ extra, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program (ticks+1+extra) first = none)

/-- The nonempty metadata case retains Y's imaginary phase, both distinct
label controls, the actual basis flip and three charged query directions. -/
def OneDataTrueBasisMachineTarget : Prop :=
  let W : List QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.Opcode :=
    [.rotation 0 (1073676289) 0 (1073676289) true,
     .rotation 1 (1073676289) 0 (1073676289) true,.phase 0 0 0 false,
     .pauli 1 2 3,.pauli 0 2 2,
     .rotation 1 (1073676289) 0 (1073676289) false,
     .rotation 0 (1073676289) 0 (1073676289) false]
  let bits := NativeWord.encode 1 (NativeWord.physicalAA W (NativeWord.source trueBasis) 1)
  let first := NativeWordMachine.initial halfInput oneInput zeroTime oneInput halfInput
    1 pauliY pauliZ trueBasis 1
  ∃ (ticks : ℕ) (v : NativeWordMachine.Local),
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program ticks first =
      some (NativeWordMachine.final bits v) ∧
    TM2.step NativeWordMachine.program (NativeWordMachine.final bits v) = none

def SourceAndRecordCountTargets : Prop :=
  NativeWord.source emptyBasis = expectedZeroSource ∧
  expectedZeroSource.length = 38 ∧
  (expectedZeroW ++ [QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.Opcode.forward]).length = 6 ∧
  expectedZeroRoundOne.length = 57 ∧
  (NativeWord.source trueBasis).length = 72 ∧
  (NativeWord.physicalAA
    [.rotation 0 (1073676289) 0 (1073676289) true,.rotation 1 (1073676289) 0 (1073676289) true,
     .phase 0 0 0 false,.pauli 1 2 3,.pauli 0 2 2,
     .rotation 1 (1073676289) 0 (1073676289) false,.rotation 0 (1073676289) 0 (1073676289) false]
    (NativeWord.source trueBasis) 1).length = 97

end Qatlib.Tests.LCHSNativeWordEndpoint

namespace Qatlib.Tests.LCHSNativeWordEndpoint
theorem source_and_record_counts : SourceAndRecordCountTargets := by
  unfold SourceAndRecordCountTargets
  decide
theorem unreduced_rotation_fields : UnreducedRotationFieldsTarget := by
  unfold UnreducedRotationFieldsTarget
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have hb := (QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.numeric_backend_projection halfInput oneInput zeroTime oneInput halfInput 57).symm
    change (QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWord.referenceOutput halfInput oneInput zeroTime oneInput halfInput).tapes 57=
      QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.numericTapes halfInput oneInput zeroTime oneInput halfInput 89 at hb
    rw [hb]
    change QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.numericTapes halfInput oneInput zeroTime oneInput halfInput
      (QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.rotationPort 0 0)=_
    rw [QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.rotation_tape_eq]
    decide
  · have hb := (QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.numeric_backend_projection halfInput oneInput zeroTime oneInput halfInput 58).symm
    change (QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWord.referenceOutput halfInput oneInput zeroTime oneInput halfInput).tapes 58=
      QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.numericTapes halfInput oneInput zeroTime oneInput halfInput 90 at hb
    rw [hb]
    change QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.numericTapes halfInput oneInput zeroTime oneInput halfInput
      (QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.rotationPort 0 1)=_
    rw [QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.rotation_tape_eq]
    decide
  · have hb := (QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.numeric_backend_projection halfInput oneInput zeroTime oneInput halfInput 59).symm
    change (QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWord.referenceOutput halfInput oneInput zeroTime oneInput halfInput).tapes 59=
      QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.numericTapes halfInput oneInput zeroTime oneInput halfInput 91 at hb
    rw [hb]
    change QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.numericTapes halfInput oneInput zeroTime oneInput halfInput
      (QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.rotationPort 0 2)=_
    rw [QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.rotation_tape_eq]
    decide
  · have hb := (QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.numeric_backend_projection halfInput oneInput zeroTime oneInput halfInput 68).symm
    change (QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWord.referenceOutput halfInput oneInput zeroTime oneInput halfInput).tapes 68=
      QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.numericTapes halfInput oneInput zeroTime oneInput halfInput 100 at hb
    rw [hb]
    change QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.numericTapes halfInput oneInput zeroTime oneInput halfInput
      (QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.rotationPort 1 0)=_
    rw [QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.rotation_tape_eq]
    decide
  · have hb := (QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.numeric_backend_projection halfInput oneInput zeroTime oneInput halfInput 69).symm
    change (QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWord.referenceOutput halfInput oneInput zeroTime oneInput halfInput).tapes 69=
      QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.numericTapes halfInput oneInput zeroTime oneInput halfInput 101 at hb
    rw [hb]
    change QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.numericTapes halfInput oneInput zeroTime oneInput halfInput
      (QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.rotationPort 1 1)=_
    rw [QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.rotation_tape_eq]
    decide
  · have hb := (QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.numeric_backend_projection halfInput oneInput zeroTime oneInput halfInput 70).symm
    change (QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWord.referenceOutput halfInput oneInput zeroTime oneInput halfInput).tapes 70=
      QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.numericTapes halfInput oneInput zeroTime oneInput halfInput 102 at hb
    rw [hb]
    change QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.numericTapes halfInput oneInput zeroTime oneInput halfInput
      (QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.rotationPort 1 2)=_
    rw [QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.rotation_tape_eq]
    decide

open QuantumAlgorithmResearch.LCHSCommutatorScaling NativeWord
attribute [local irreducible] numericTapes

theorem fixture_rotation_tapes (j : Fin 2) (field : Fin 3) :
    numericTapes halfInput oneInput zeroTime oneInput halfInput (rotationPort j field)=
      (if field=1 then [] else (1073676289 : ℕ).bits) := by
  rw [rotation_tape_eq]
  fin_cases j <;> fin_cases field <;> decide

theorem fixture_rotation_from (j : Fin 2) (inv : Bool) :
    rotationFrom (numericTapes halfInput oneInput zeroTime oneInput halfInput) j inv=
      .rotation j 1073676289 0 1073676289 inv := by
  fin_cases j
  · have hc := fixture_rotation_tapes 0 0
    have hs := fixture_rotation_tapes 0 1
    have hd := fixture_rotation_tapes 0 2
    change numericTapes halfInput oneInput zeroTime oneInput halfInput 89=(1073676289 : ℕ).bits at hc
    change numericTapes halfInput oneInput zeroTime oneInput halfInput 90=[] at hs
    change numericTapes halfInput oneInput zeroTime oneInput halfInput 91=(1073676289 : ℕ).bits at hd
    change QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.Opcode.rotation 0 (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue (numericTapes halfInput oneInput zeroTime oneInput halfInput 89))
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue (numericTapes halfInput oneInput zeroTime oneInput halfInput 90))
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue (numericTapes halfInput oneInput zeroTime oneInput halfInput 91)) inv=_
    rw [hc,hs,hd,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits]
    rfl
  · have hc := fixture_rotation_tapes 1 0
    have hs := fixture_rotation_tapes 1 1
    have hd := fixture_rotation_tapes 1 2
    change numericTapes halfInput oneInput zeroTime oneInput halfInput 100=(1073676289 : ℕ).bits at hc
    change numericTapes halfInput oneInput zeroTime oneInput halfInput 101=[] at hs
    change numericTapes halfInput oneInput zeroTime oneInput halfInput 102=(1073676289 : ℕ).bits at hd
    change QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.Opcode.rotation 1 (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue (numericTapes halfInput oneInput zeroTime oneInput halfInput 100))
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue (numericTapes halfInput oneInput zeroTime oneInput halfInput 101))
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue (numericTapes halfInput oneInput zeroTime oneInput halfInput 102)) inv=_
    rw [hc,hs,hd,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits]
    rfl

theorem fixture_select_tapes (j : Fin 3) :
    numericTapes halfInput oneInput zeroTime oneInput halfInput ⟨123+j.val,by omega⟩=[false,false] := by
  rw [numeric_select_shape]
  fin_cases j <;> decide

theorem fixture_phase_from (inv : Bool) :
    phaseFrom (numericTapes halfInput oneInput zeroTime oneInput halfInput) inv=
      .phase 0 0 0 inv := by
  have h0 := fixture_select_tapes 0
  have h1 := fixture_select_tapes 1
  have h2 := fixture_select_tapes 2
  change numericTapes halfInput oneInput zeroTime oneInput halfInput 123=[false,false] at h0
  change numericTapes halfInput oneInput zeroTime oneInput halfInput 124=[false,false] at h1
  change numericTapes halfInput oneInput zeroTime oneInput halfInput 125=[false,false] at h2
  unfold phaseFrom phaseCode payload
  simp only [h0,h1,h2]
  rfl

theorem fixture_zero_W :
    expectedW (numericTapes halfInput oneInput zeroTime oneInput halfInput)
      emptyPauli emptyPauli=expectedZeroW := by
  simp [expectedW,fixture_rotation_from,fixture_phase_from,expectedZeroW]

theorem fixture_physical_domain :
    0 < halfInput.value ∧ halfInput.value < oneInput.value ∧
    0 < oneInput.value ∧ oneInput.value ≤ 1 ∧
    0 < halfInput.value ∧ halfInput.value < 1 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · norm_num [halfInput,BinaryRationalInput.value]
  · norm_num [halfInput,oneInput,BinaryRationalInput.value]
    change ((1 : ℚ)+1)⁻¹ < 1
    norm_num
  · norm_num [oneInput,BinaryRationalInput.value]
  · norm_num [oneInput,BinaryRationalInput.value]
  · norm_num [halfInput,BinaryRationalInput.value]
  · norm_num [halfInput,BinaryRationalInput.value]
    change ((1 : ℚ)+1)⁻¹ < 1
    norm_num

end Qatlib.Tests.LCHSNativeWordEndpoint

namespace Qatlib.Tests.LCHSNativeWordEndpoint
open Turing QuantumAlgorithmResearch.LCHSCommutatorScaling NativeWord

attribute [local irreducible] numericTapes

private theorem fixture_final_run (hSpec : NativeWordSpecification)
    (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) :
    ∃ ticks v,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program ticks
        (NativeWordMachine.initial halfInput oneInput zeroTime oneInput halfInput n p q i₀ rounds)=
          some (NativeWordMachine.final
            (expectedOutput halfInput oneInput zeroTime oneInput halfInput n p q i₀ rounds) v) ∧
      TM2.step NativeWordMachine.program
        (NativeWordMachine.final
          (expectedOutput halfInput oneInput zeroTime oneInput halfInput n p q i₀ rounds) v)=none ∧
      (∀ extra,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program (ticks+1+extra)
        (NativeWordMachine.initial halfInput oneInput zeroTime oneInput halfInput n p q i₀ rounds)=none) := by
  obtain ⟨q₀,N,C,_,hMachine⟩ := hSpec
  obtain ⟨ha,haw,he,he1,hz,hz1⟩ := fixture_physical_domain
  obtain ⟨_,_,_,ticks,_,v,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hFinal,hStop,_,hExtra,_⟩ :=
    hMachine halfInput oneInput zeroTime oneInput halfInput ha haw he he1 hz hz1 n p q i₀ rounds
  exact ⟨ticks,v,hFinal,hStop,hExtra⟩

theorem fixture_zero_adjoint : adjoint expectedZeroW=expectedZeroWadj := by decide

theorem zero_data_zero_round : ZeroDataZeroRoundMachineTarget := by
  obtain ⟨ticks,v,hr,hs,he⟩ := fixture_final_run native_word 0 emptyPauli emptyPauli emptyBasis 0
  have hout : expectedOutput halfInput oneInput zeroTime oneInput halfInput
      0 emptyPauli emptyPauli emptyBasis 0=
      NativeWord.encode 0 (expectedZeroW++[.forward]) := by
    simp only [expectedOutput,expectedOps,fixture_zero_W,physicalAA,List.replicate_zero,
      List.flatten_nil,List.nil_append]
  rw [hout] at hr hs
  exact ⟨ticks,v,hr,hs,he⟩

theorem zero_data_one_round : ZeroDataOneRoundMachineTarget := by
  obtain ⟨ticks,v,hr,hs,he⟩ := fixture_final_run native_word 0 emptyPauli emptyPauli emptyBasis 1
  have hout : expectedOutput halfInput oneInput zeroTime oneInput halfInput
      0 emptyPauli emptyPauli emptyBasis 1=NativeWord.encode 0 expectedZeroRoundOne := by
    simp only [expectedOutput,expectedOps,fixture_zero_W,physicalAA,
      source_and_record_counts.1,fixture_zero_adjoint]
    rfl
  rw [hout] at hr hs
  exact ⟨ticks,v,hr,hs,he⟩

theorem fixture_one_W :
    expectedW (numericTapes halfInput oneInput zeroTime oneInput halfInput) pauliY pauliZ=
      [.rotation 0 1073676289 0 1073676289 true,
       .rotation 1 1073676289 0 1073676289 true,.phase 0 0 0 false,
       .pauli 1 2 3,.pauli 0 2 2,
       .rotation 1 1073676289 0 1073676289 false,
       .rotation 0 1073676289 0 1073676289 false] := by
  simp only [expectedW,fixture_rotation_from,fixture_phase_from]
  rfl

theorem one_data_true_basis : OneDataTrueBasisMachineTarget := by
  obtain ⟨ticks,v,hr,hs,_⟩ := fixture_final_run native_word 1 pauliY pauliZ trueBasis 1
  simp only [expectedOutput,expectedOps,fixture_one_W] at hr hs
  exact ⟨ticks,v,hr,hs⟩

theorem parser_rejects_bad_streams :
    decode (NativeWord.encode 0 [.forward]++[true])=none ∧
    decode (header 0++([13] : List ℕ).flatMap Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits++Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 0)=none ∧
    decode (header 0++([7,2,1,0,1,0] : List ℕ).flatMap Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits++Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 0)=none ∧
    decode (header 0++([9,0,0,0,2] : List ℕ).flatMap Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits++Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 0)=none ∧
    decode (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed [false]++Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 0)=none := by
  decide

theorem complete_native_stream : G107 := native_word

#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord.native_word
#print axioms complete_native_stream
#print axioms zero_data_zero_round
#print axioms zero_data_one_round
#print axioms one_data_true_basis
#print axioms unreduced_rotation_fields
#print axioms parser_rejects_bad_streams

end Qatlib.Tests.LCHSNativeWordEndpoint
