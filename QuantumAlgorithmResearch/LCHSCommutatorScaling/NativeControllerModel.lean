import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerAssemblyModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeDispatchModel
import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
import Qatlib.Concepts.BitWordCompiler.WordComposition.NativeModels
import Qatlib.Papers.GroverAES15.GroverLedger
import Qatlib.Papers.ProjectorQAOA26.StageStability.ActualWord
open Qatlib.Papers.ProjectorQAOA26.StageStability
open Qatlib.Papers.GroverAES15.GroverLedger
open Qatlib.Concepts.BitWordCompiler.WordComposition
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Fixed concrete capped native controller. No run or cost theorem is asserted.
All callee tables are fixed before the original input. There is no runtime Nat,
Plan, Opcode, word list, matrix, or processor in the local state. The only quantum
actions are Assembly requests. The source language is exactly the five framed
fields of HybridController.inputBits.

G105's raw sentinel framing is deliberately parsed by rawScheduleParseFieldProgram,
not by FramedTake. Both signed-natural headers are physically popped. Original
fields are retained in reverse orientation for paid six-field G107 packaging.
Raw and chronological snapshots are paid copies of actual output tapes.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
open Turing


abbrev Local := HybridController.Local
abbrev Bits := List Bool

inductive Bank where
  | input | reader
  | original (i : Fin 5)
  | frameWork (s : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Slot)
  | schedule (i : Fin 191)
  | scalarReader | scalarScratch | discard
  | window | cap | remaining | dimension | qubits
  | resetCount | coinCount | sampleReverse | active | rounds | roundsReverse
  | maskScan | trim | counterTemporary | copyTemporary | copyRestore | packed
  | rawSnapshot | chronologicalSnapshot
  | operand (i : Fin 5)
  | packWork (s : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.Slot)
  | native (s : NativeWordMachine.Bank)
  | chronology (s : NativeChronology.Parser.Bank)
  | dispatch (s : NativeDispatch.Bank)
  deriving DecidableEq, Fintype

inductive CopyJob where
  | schedule | qubits | remaining | resetCount | coinCount
  deriving DecidableEq, Fintype
inductive EmitJob where
  | dimension | mask | roundsReverse | rawSnapshot | chronologicalSnapshot
  deriving DecidableEq, Fintype
inductive TransferJob where
  | boot | scalar | sample | packed
  deriving DecidableEq, Fintype
inductive IncrementJob where
  | qubits1 | qubits2 | qubits3 | resetAddress | maskAddress
  deriving DecidableEq, Fintype
inductive DecrementJob where
  | resetCount | coinCount | remaining
  deriving DecidableEq, Fintype
inductive NormalizeJob where
  | rounds | remaining
  deriving DecidableEq, Fintype

def trialCleanup : List Bank :=
  [.rounds,.roundsReverse,.sampleReverse,.active,.coinCount,.resetCount,
   .maskScan,.rawSnapshot,.chronologicalSnapshot,.chronology .output,
   .trim,.discard] ++ (List.finRange 5).map Bank.operand

/-- Finite static code-generation enumeration; no runtime list is loaded. -/
def finalCleanup : List Bank := (Finset.univ : Finset Bank).toList

inductive DrainJob where
  | scalar (i : Fin 20)
  | trial (i : Fin trialCleanup.length)
  | resetCount | maskAddress | coinCount | inactiveSample
  | terminal (accepted : Bool) (i : Fin finalCleanup.length)
  deriving DecidableEq, Fintype

inductive Label where
  | transfer (job : TransferJob) (l : Fin 1)
  | parse (i : Fin 5) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Label)
  | copy (job : CopyJob) (l : BitStackTM2.Label 9)
  | schedule (l : RawScheduleMachine.Control)
  | scalar (i : Fin 22) (l : BitStackTM2.Label 9)
  | scalarDone (i : Fin 22)
  | windowSign | capSign
  | emit (job : EmitJob) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label)
  | qubitsShift
  | increment (job : IncrementJob) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment.Label)
  | decrement (job : DecrementJob) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.Label)
  | drain (job : DrainJob) (l : Fin 1)
  | setupDone | trialBegin
  | resetTest | resetMeasure | resetX
  | maskInitialize | maskRead | maskX
  | coinTest | sampleCoin | activeCoin | activeRead
  | normalizeReverse (job : NormalizeJob) (l : Fin 1)
  | normalizeTrim (job : NormalizeJob) (l : Fin 1)
  | normalizeRestore (job : NormalizeJob) (l : Fin 1)
  | pack (i : Fin 6) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.Label)
  | nativeStart | native (l : NativeWordMachine.Label)
  | parserStart | parser (l : NativeChronology.Parser.Label)
  | parserDone | wordReady
  | dispatch (l : NativeDispatch.Label)
  | label0 | label0Result (value : Bool)
  | label1 | label1Result (value : Bool)
  | readoutDone | testLabels | remainingTest
  | accept | reject
  deriving DecidableEq, Fintype

instance : Inhabited Label := ⟨.transfer .boot 0⟩

abbrev Statement := TM2.Stmt (fun _ : Bank => Bool) Label Local
abbrev Instruction := NativeControllerAssembly.Instruction Bank Label

def getIO (v : Local) : Option Bool := v.io
def putIO (v : Local) (s : Option Bool) : Local := {v with io := s}
def getFrame (v : Local) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Local := v.native.parse
def putFrame (v : Local) (s : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Local) : Local :=
  {v with native := {v.native with parse := s}}
def getCounter (v : Local) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.Local := v.native.builder.counter
def putCounter (v : Local) (s : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.Local) : Local :=
  {v with native := {v.native with builder := {v.native.builder with counter := s}}}
def putFirst (v : Local) (b : Bool) : Local :=
  {v with native := {v.native with builder := {v.native.builder with first := b}}}
def putSecond (v : Local) (b : Bool) : Local :=
  {v with native := {v.native with builder := {v.native.builder with second := b}}}

def jump (next : Label) : Instruction := .classical (.goto (fun _ => next))
def pair (a b : Bank) : Fin 2 → Bank := ![a,b]
def drainCode (b : Bank) (_ : Fin 1) : Bank := b

def parseCode (i : Fin 5) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Slot → Bank
  | .reader => .reader
  | .output => .original i
  | s => .frameWork s
def afterParse (i : Fin 5) : Label :=
  if h : i.val+1<5 then .parse ⟨i.val+1,h⟩ (.read (.read .unary))
  else .copy .schedule none

def copyBanks : CopyJob → Fin 3 → Bank
  | .schedule => ![.original 0,.schedule 184,.copyTemporary]
  | .qubits => ![.dimension,.qubits,.copyTemporary]
  | .remaining => ![.cap,.remaining,.copyTemporary]
  | .resetCount => ![.qubits,.resetCount,.copyTemporary]
  | .coinCount => ![.window,.coinCount,.copyTemporary]
def afterCopy : CopyJob → Label
  | .schedule => .schedule none
  | .qubits => .qubitsShift
  | .remaining => .setupDone
  | .resetCount => .decrement .resetCount .borrow
  | .coinCount => .decrement .coinCount .borrow

def scalarDestination (i : Fin 22) : Bank :=
  if i.val=20 then .window else if i.val=21 then .cap else .discard
def scalarCode (i : Fin 22) : Fin 3 → Bank :=
  ![.scalarReader,.scalarScratch,scalarDestination i]
def afterScalar (i : Fin 22) : Label :=
  if h : i.val<20 then .drain (.scalar ⟨i.val,h⟩) 0
  else if i.val=20 then .windowSign else .capSign

def transferBanks : TransferJob → Fin 2 → Bank
  | .boot => pair .input .reader
  | .scalar => pair (.schedule 185) .scalarReader
  | .sample => pair .sampleReverse .rounds
  | .packed => pair .packed (.native .input)
def afterTransfer : TransferJob → Label
  | .boot => .parse 0 (.read (.read .unary))
  | .scalar => .scalar 0 none
  | .sample => .normalizeReverse .rounds 0
  | .packed => .nativeStart

def emitBanks : EmitJob → Fin 3 → Bank
  | .dimension => ![.original 1,.copyRestore,.dimension]
  | .mask => ![.original 4,.copyRestore,.maskScan]
  | .roundsReverse => ![.rounds,.copyRestore,.roundsReverse]
  | .rawSnapshot => ![.native NativeWordMachine.outputBank,.copyRestore,.rawSnapshot]
  | .chronologicalSnapshot => ![.chronology .output,.copyRestore,.chronologicalSnapshot]
def afterEmit : EmitJob → Label
  | .dimension => .copy .qubits none
  | .mask => .maskRead
  | .roundsReverse => .pack 5 (.copy false .emit)
  | .rawSnapshot => .parserStart
  | .chronologicalSnapshot => .wordReady

def incrementBank : IncrementJob → Bank
  | .qubits1 | .qubits2 | .qubits3 => .qubits
  | .resetAddress | .maskAddress => .operand 0
def afterIncrement : IncrementJob → Label
  | .qubits1 => .increment .qubits2 .carry
  | .qubits2 => .increment .qubits3 .carry
  | .qubits3 => .copy .remaining none
  | .resetAddress => .decrement .resetCount .borrow
  | .maskAddress => .maskRead
def decrementBank : DecrementJob → Bank
  | .resetCount => .resetCount
  | .coinCount => .coinCount
  | .remaining => .remaining
def afterDecrement : DecrementJob → Label
  | .resetCount => .resetTest
  | .coinCount => .coinTest
  | .remaining => .normalizeReverse .remaining 0
def normalizeBank : NormalizeJob → Bank
  | .rounds => .rounds
  | .remaining => .remaining
def afterNormalize : NormalizeJob → Label
  | .rounds => .emit .roundsReverse .emit
  | .remaining => .remainingTest

def drainBank : DrainJob → Bank
  | .scalar _ => .discard
  | .trial i => trialCleanup[i.val]'i.isLt
  | .resetCount => .resetCount
  | .maskAddress => .operand 0
  | .coinCount => .coinCount
  | .inactiveSample => .sampleReverse
  | .terminal _ i => finalCleanup[i.val]'i.isLt
def terminalEntry (accepted : Bool) : Label :=
  if h : 0<finalCleanup.length then .drain (.terminal accepted ⟨0,h⟩) 0
  else if accepted then .accept else .reject
def trialEntry : Label :=
  if h : 0<trialCleanup.length then .drain (.trial ⟨0,h⟩) 0
  else .trialBegin
def afterDrain : DrainJob → Label
  | .scalar i => .scalar ⟨i.val+1,by have hi := i.isLt; omega⟩ none
  | .trial i =>
    if h : i.val+1<trialCleanup.length then .drain (.trial ⟨i.val+1,h⟩) 0
    else .trialBegin
  | .resetCount => .drain .maskAddress 0
  | .maskAddress => .maskInitialize
  | .coinCount => .activeCoin
  | .inactiveSample => .emit .roundsReverse .emit
  | .terminal accepted i =>
    if h : i.val+1<finalCleanup.length then .drain (.terminal accepted ⟨i.val+1,h⟩) 0
    else if accepted then .accept else .reject

def parameterSource (i : Fin 6) : Bank :=
  if h : i.val<5 then .original ⟨i.val,h⟩ else .roundsReverse
def packCode (i : Fin 6) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.Slot → Bank
  | .source => parameterSource i
  | .output => .packed
  | s => .packWork s
def afterPack (i : Fin 6) : Label :=
  if h : (0 : ℕ) < i.val then
    Label.pack ⟨i.val - 1, by have hi := i.isLt; omega⟩ (.copy false .emit)
  else .transfer .packed 0

def nativeCode (b : NativeWordMachine.Bank) : Bank := .native b
def parserCode : NativeChronology.Parser.Bank → Bank
  | .input => .native NativeWordMachine.outputBank
  | b => .chronology b
def dispatchCode : NativeDispatch.Bank → Bank
  | .input => .chronology .output
  | .dimension => .dimension
  | .operand j => .operand j
  | b => .dispatch b

/-- This fixed table contains actual callee bodies and explicit interactions.
No branch computes a payload from an expected word or from host input values. -/
def code : Label → Instruction
  | .transfer job l => .classical
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (transferBanks job) (Label.transfer job) (afterTransfer job)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l))
  | .parse i l => .classical
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (parseCode i) (Label.parse i) (afterParse i)
      getFrame putFrame (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.program l))
  | .copy job l => .classical
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyBanks job) (Label.copy job) (afterCopy job)
      getIO putIO (BitStackTM2.program binaryCopyProgram 0 l))
  | .schedule l => .classical
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Bank.schedule Label.schedule (.transfer .scalar 0)
      getIO putIO (RawScheduleMachine.rawScheduleTM2 l))
  | .scalar i l => .classical
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (scalarCode i) (Label.scalar i) (.scalarDone i)
      getIO putIO (BitStackTM2.program rawScheduleParseFieldProgram 0 l))
  | .scalarDone i => jump (afterScalar i)
  | .windowSign => .classical
    (.pop .window putIO (.branch (fun v => decide (v.io=some false))
      (.goto (fun _ => .scalar 21 none)) (.goto (fun _ => terminalEntry false))))
  | .capSign => .classical
    (.pop .cap putIO (.branch (fun v => decide (v.io=some false))
      (.goto (fun _ => .emit .dimension .emit)) (.goto (fun _ => terminalEntry false))))
  | .emit job l => .classical
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (emitBanks job) (Label.emit job) (afterEmit job)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l))
  | .qubitsShift => .classical
    (.push .qubits (fun _ => false) (.goto (fun _ => .increment .qubits1 .carry)))
  | .increment job l => .classical
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (pair (incrementBank job) .counterTemporary)
      (Label.increment job) (afterIncrement job) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment.program l))
  | .decrement job l => .classical
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (pair (decrementBank job) .counterTemporary)
      (Label.decrement job) (afterDecrement job) getCounter putCounter (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.program l))
  | .drain job l => .classical
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (drainCode (drainBank job)) (Label.drain job) (afterDrain job)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l))
  | .setupDone => .note .setupDone trialEntry
  | .trialBegin => .note .trialBegin (.copy .resetCount none)
  | .resetTest => .classical
    (.branch (fun v => v.native.builder.counter.1)
      (.goto (fun _ => .resetMeasure)) (.goto (fun _ => .drain .resetCount 0)))
  | .resetMeasure => .measure (.increment .resetAddress .carry) .resetX
  | .resetX => .known .x (.increment .resetAddress .carry)
  | .maskInitialize => .classical
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits (.operand 0) [true,false] (.goto (fun _ => .emit .mask .emit)))
  | .maskRead => .classical
    (.pop .maskScan putIO (.branch (fun v => v.io.isSome)
      (.branch (fun v => v.io.getD false)
        (.goto (fun _ => .maskX)) (.goto (fun _ => .increment .maskAddress .carry)))
      (.goto (fun _ => .copy .coinCount none))))
  | .maskX => .known .x (.increment .maskAddress .carry)
  | .coinTest => .classical
    (.branch (fun v => v.native.builder.counter.1)
      (.goto (fun _ => .sampleCoin)) (.goto (fun _ => .drain .coinCount 0)))
  | .sampleCoin => .coin .sampleReverse (.decrement .coinCount .borrow)
  | .activeCoin => .coin .active .activeRead
  | .activeRead => .classical
    (.pop .active putIO (.branch (fun v => v.io.getD false)
      (.goto (fun _ => .transfer .sample 0)) (.goto (fun _ => .drain .inactiveSample 0))))
  | .normalizeReverse job l => .classical
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (pair (normalizeBank job) .trim) (Label.normalizeReverse job)
      (.normalizeTrim job 0) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l))
  | .normalizeTrim job l => .classical
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (drainCode .trim) (Label.normalizeTrim job)
      (.normalizeRestore job 0) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.program l))
  | .normalizeRestore job l => .classical
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (pair .trim (normalizeBank job)) (Label.normalizeRestore job)
      (afterNormalize job) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l))
  | .pack i l => .classical
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (packCode i) (Label.pack i) (afterPack i)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.program l))
  | .nativeStart => .classical
    (.load (fun v => {v with native := default})
      (.goto (fun _ => .native (.boot 0))))
  | .native l => .classical
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt nativeCode Label.native (.emit .rawSnapshot .emit)
      HybridController.getNative
      HybridController.putNative (NativeWordMachine.program l))
  | .parserStart => .classical
    (.load (fun v => {v with parser := default})
      (.goto (fun _ => .parser (.boot 0))))
  | .parser l => .classical
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt parserCode Label.parser .parserDone
      HybridController.getParser
      HybridController.putParser (NativeChronology.Parser.program l))
  | .parserDone => .classical
    (.branch (fun v => v.parser.accepted)
      (.goto (fun _ => .emit .chronologicalSnapshot .emit))
      (.goto (fun _ => terminalEntry false)))
  | .wordReady => .note .wordReady (.dispatch (.boot .emit))
  | .dispatch .done => jump .label0
  | .dispatch .reject => jump (terminalEntry false)
  | .dispatch l => NativeControllerAssembly.mapInstruction dispatchCode Label.dispatch
    (NativeDispatch.code l)
  | .label0 => .measure (.label0Result false) (.label0Result true)
  | .label0Result b => .classical
    (.load (fun v => putFirst v b)
      (.push (.operand 0) (fun _ => true) (.goto (fun _ => .label1))))
  | .label1 => .measure (.label1Result false) (.label1Result true)
  | .label1Result b => .classical
    (.load (fun v => putSecond v b) (.goto (fun _ => .readoutDone)))
  | .readoutDone => .note .readoutDone .testLabels
  | .testLabels => .classical
    (.branch (fun v => (!v.native.builder.first)&&(!v.native.builder.second))
      (.goto (fun _ => terminalEntry true))
      (.goto (fun _ => .decrement .remaining .borrow)))
  | .remainingTest => .classical
    (.peek .remaining putIO (.branch (fun v => v.io.isSome)
      (.goto (fun _ => trialEntry)) (.goto (fun _ => terminalEntry false))))
  | .accept => .halt true
  | .reject => .halt false

/-- The actual fixed program, rather than a processor or an assumed run. -/
def program : NativeControllerAssembly.Program Bank Label where
  code := code
  entry := .transfer .boot 0
  initialLocal := default
  input := .input
  operands := Bank.operand
  window := .window
  retries := .cap
  rounds := .rounds
  rawWord := .rawSnapshot
  chronologicalWord := .chronologicalSnapshot

def lowered := program.lower

/-- Only a proposed theorem type. The code above is present, but its complete
dataflow, first-halt, fine-physical-state and resource proof is not supplied here. -/
def Specification : Prop :=
  NativeChronology.Parser.Specification ∧
    HybridController.CappedControllerSpecification lowered

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
