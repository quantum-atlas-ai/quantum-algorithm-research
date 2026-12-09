import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordCodecModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordDenotationModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachineModel
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Emitter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Complete original-input endpoint for the one fixed native machine.
The numerical checkpoint, seven buffers and real emitter input occur on the
same trace. The external output is an exact flat, one-record-per-gate stream.
The raw TM0 and all coefficients precede every numerical or quantum metadata
input. This is a proposed contract, not an execution theorem. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
open Turing Matrix


abbrev StackConfig := TM2.Cfg (fun _ : NativeWordMachine.Bank => Bool)
  NativeWordMachine.Label NativeWordMachine.Local

def metadata (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) :
    Fin 5 → Bits := ![n.bits,pauliBits p,pauliBits q,basisBits i₀,rounds.bits]

def numericCheckpointStore (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) :
    NativeWordMachine.Bank → Bits
  | .builder (.numeric i) => numericTapes A Ω T E Z i
  | .builder (.meta i) => metadata n p q i₀ rounds i
  | .metadataReverse i => (metadata n p q i₀ rounds i).reverse
  | _ => []

def numericCheckpoint (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ)
    (v : NativeWordMachine.Local) : StackConfig :=
  ⟨some (.builder NativeWordBuilder.entry),v,
    numericCheckpointStore A Ω T E Z n p q i₀ rounds⟩

def expectedParameters (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) : List Bits :=
  planParameters n (expectedW (numericTapes A Ω T E Z) p q) (source i₀) rounds

def expectedBuffer (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (_rounds : ℕ) : Fin 7 → Bits :=
  ![header n,encodeBlock (expectedW (numericTapes A Ω T E Z) p q),
    encodeBlock (adjoint (expectedW (numericTapes A Ω T E Z) p q)),
    encodeBlock (source i₀),encodeBlock [.mark],
    encodeBlock [.forward],encodeBlock [.backward]]

def GeneratedSemantics (A Ω T E Z : BinaryRationalInput) (n : ℕ)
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

/-- A single fixed program consumes only the six real framed original fields.
No Plan, numerical output, circuit, width, trace or clock is a caller premise.
The selected finite-round trial word is emitted; randomized trial selection,
measurement, reset and retry scheduling remain a separate parent obligation. -/
def NativeWordSpecification : Prop :=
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
      GeneratedSemantics A Ω T E Z n p q i₀ rounds

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
