import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeInitializedWord
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Fixed chronological-record machine and its complete proposed specification.
No correctness or resource theorem is asserted in this model.
The accepted domain below is the actual canonical G107 language. The rejection
path is explicit, but a complete all-malformed-input specification is deferred.
Every local type, label type and bank type is independent of n and input size.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeChronology
open Turing

abbrev Bits := List Bool

namespace Parser

inductive Bank where
  | input | reader | header | markers | payload | value | temporary
  | scratch | records | output
  deriving DecidableEq, Fintype

structure Local where
  read : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local
  io : Symbol
  tag : Fin 16
  accepted : Bool
  deriving Fintype, Inhabited

def getRead (v : Local) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local := v.read
def putRead (v : Local) (s : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := {v with read := s}
def getIO (v : Local) : Symbol := v.io
def putIO (v : Local) (s : Symbol) : Local := {v with io := s}

def cleanupBanks : List Bank :=
  [.input, .reader, .header, .markers, .payload, .value,
    .temporary, .scratch, .records]

inductive Label where
  | boot (l : Fin 1)
  | seed
  | header (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
  | headerDone
  | headerValue (l : Fin 1)
  | readTag (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
  | tagReady
  | tag (bit : Fin 5)
  | dispatch
  | field (more : Fin 5) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
  | fieldDone (more : Fin 5)
  | fieldValue (more : Fin 5) (l : Fin 1)
  | commit (l : Fin 1)
  | terminator (l : Fin 1)
  | eof
  | prependHeader (l : Fin 1)
  | output (l : Fin 1)
  | reject (l : Fin 1)
  | cleanup (accepted : Bool) (i : Fin cleanupBanks.length) (l : Fin 1)
  | done (accepted : Bool)
  deriving DecidableEq, Fintype

instance : Inhabited Label := ⟨.boot 0⟩

def cleanupEntry (ok : Bool) : Label :=
  if h : 0 < cleanupBanks.length then .cleanup ok ⟨0, h⟩ 0 else .done ok

def afterCleanup (ok : Bool) (i : Fin cleanupBanks.length) : Label :=
  if h : i.val + 1 < cleanupBanks.length then .cleanup ok ⟨i.val + 1, h⟩ 0
  else .done ok

/-- `more` counts only the remaining fields after this particular read. -/
def afterField (more : Fin 5) : Label :=
  if h : more.val = 0 then .commit 0
  else .field ⟨more.val - 1, by have hm := more.isLt; omega⟩ (.read .unary)

def bootCode : Fin 2 → Bank := ![.input, .reader]
def transferCode : Fin 2 → Bank := ![.scratch, .records]
def headerTransferCode : Fin 2 → Bank := ![.header, .records]
def outputCode : Fin 2 → Bank := ![.records, .output]

/-- Header bytes are retained separately; ordinary fields form one scratch
record in reverse bit order, never an expanded list in the local register. -/
def readCode (isHeader : Bool) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Bank
  | .reader => .reader
  | .markers => .markers
  | .payload => .payload
  | .value => .value
  | .temporary => .temporary
  | .output => if isHeader then .header else .scratch

def drainCode (bank : Bank) (_ : Fin 1) : Bank := bank
def cleanupCode (i : Fin cleanupBanks.length) (_ : Fin 1) : Bank :=
  cleanupBanks[i.val]'i.isLt

def addTagBit (v : Local) (bit : Fin 5) : Local :=
  {v with tag := ⟨(v.tag.val + if v.io.getD false then 2 ^ bit.val else 0) % 16,
    Nat.mod_lt _ (by decide)⟩}

/-- A finite lookup, not a natural-number runtime processor. Each supported
tag has the fixed arity of NativeWord.arity, including zero-arity queries. -/
def dispatchLabel (tag : Fin 16) : Label :=
  match tag.val with
  | 0 => .terminator 0
  | 1 | 2 | 3 | 4 | 5 => .field 0 (.read .unary)
  | 6 => .field 1 (.read .unary)
  | 7 => .field 4 (.read .unary)
  | 8 => .field 2 (.read .unary)
  | 9 => .field 3 (.read .unary)
  | 10 | 11 | 12 => .commit 0
  | _ => .reject 0

def program : Label → TM2.Stmt (fun _ : Bank => Bool) Label Local
  | .boot l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt bootCode Label.boot .seed
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .seed => .push .records (fun _ => false)
      (.goto (fun _ => .header (.read .unary)))
  | .header l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode true) Label.header .headerDone
      getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
  | .headerDone => .branch (fun v => v.read.1.1)
      (.goto (fun _ => .headerValue 0)) (.goto (fun _ => .reject 0))
  | .headerValue l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (drainCode .value) Label.headerValue
      (.readTag (.read .unary)) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .readTag l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode false) Label.readTag .tagReady
      getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
  | .tagReady => .branch (fun v => v.read.1.1)
      (.load (fun v => {v with tag := 0}) (.goto (fun _ => .tag 0)))
      (.goto (fun _ => .reject 0))
  | .tag bit =>
      .pop .value (fun v b => {v with io := b})
        (if h : bit.val < 4 then
          .branch (fun v => v.io.isSome)
            (.load (fun v => addTagBit v bit)
              (.goto (fun _ => .tag ⟨bit.val + 1, by omega⟩)))
            (.goto (fun _ => .dispatch))
         else .branch (fun v => v.io.isSome)
           (.goto (fun _ => .reject 0)) (.goto (fun _ => .dispatch)))
  | .dispatch => .goto (fun v => dispatchLabel v.tag)
  | .field more l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode false) (Label.field more)
      (.fieldDone more) getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
  | .fieldDone more => .branch (fun v => v.read.1.1)
      (.goto (fun _ => .fieldValue more 0)) (.goto (fun _ => .reject 0))
  | .fieldValue more l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (drainCode .value) (Label.fieldValue more)
      (afterField more) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .commit l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.commit (.readTag (.read .unary))
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .terminator l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (drainCode .scratch) Label.terminator .eof
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .eof => .peek .reader (fun v b => {v with io := b})
      (.branch (fun v => v.io.isSome)
        (.goto (fun _ => .reject 0)) (.goto (fun _ => .prependHeader 0)))
  | .prependHeader l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt headerTransferCode Label.prependHeader (.output 0)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .output l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt outputCode Label.output (cleanupEntry true)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .reject l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (drainCode .output) Label.reject (cleanupEntry false)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .cleanup ok i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (cleanupCode i) (Label.cleanup ok i)
      (afterCleanup ok i) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .done ok => .load (fun v => {v with accepted := ok}) .halt

abbrev Config := TM2.Cfg (fun _ : Bank => Bool) Label Local
def initial (bytes : Bits) : Config := TM2.init .input bytes.reverse
def final (bytes : Bits) (v : Local) : Config :=
  ⟨none, v, Function.update (fun _ => []) .output bytes.reverse⟩

def chronologicalBytes (n : ℕ) (ops : List NativeWord.Opcode) : Bits :=
  NativeWord.encode n ops.reverse

/-- The output is already chronological: there is deliberately no reverse. -/
def dispatchedRecords (n : ℕ) (bytes : Bits) : List NativeWord.Opcode :=
  match NativeWord.decode bytes with
  | some (m, ops) => if m = n then ops else []
  | none => []

noncomputable def dispatchedSteps (n : ℕ) (bytes : Bits) :=
  (dispatchedRecords n bytes).map (NativeWord.denoteOpcode n)

/-- Complete theorem type. The canonical `encode` input is a generic reusable
consumer; the original-input controller eliminates it through its G107 call.
No promise of runtime wire/Pythagorean validation of arbitrary data is made. -/
def Specification : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (ops : List NativeWord.Opcode),
    let input := NativeWord.encode n ops
    let output := chronologicalBytes n ops
    let B := 1 + input.length
    ∃ (ticks : ℕ) (v : Local),
      0 < ticks ∧ ticks ≤ C * B ^ 3 ∧ v.accepted = true ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks (initial input) = some (final output v) ∧
      TM2.step program (final output v) = none ∧
      (∀ j < ticks, ∃ cfg : Config,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program j (initial input) = some cfg ∧ cfg.l ≠ none) ∧
      (∀ extra, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (ticks + 1 + extra) (initial input) = none) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (initial input) ≤ C * B ^ 3 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock program ticks (initial input) ≤ C * B ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight program ticks (initial input) ≤ C * B ∧
      output.length = input.length ∧
      NativeWord.decode output = some (n, ops.reverse) ∧
      dispatchedRecords n output = ops.reverse

end Parser

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeChronology
