import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerAssemblyModel
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Fixed paid chronological native dispatcher.

`input` contains a chronological native stream in reversed external-stack
representation and is preserved by a real readonly copy. `dimension` contains
the original canonical n.bits in normal little-endian order and is preserved.
The header is actually read and compared with this public dimension tape.
All field values go directly to one of five operand ports through NatReadEmit.
No decode, Opcode, matrix, list, natural counter, or processor is a local value.
The done/reject labels are explicit exits for the enclosing finite controller.
This file declares an actual table, not an execution or cost proof.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeDispatch
open Turing


abbrev Local := HybridController.Local
abbrev Bits := List Bool
abbrev GateTag := HybridController.GateTag

inductive Bank where
  | input | dimension | reader | headerValue | tagValue
  | markers | payload | temporary | discard | copyRestore
  | compareReverse | compareNormal
  | operand (i : Fin 5)
  deriving DecidableEq, Fintype

inductive Request where
  | known (tag : GateTag)
  | forward | backward
  deriving DecidableEq, Fintype

def cleanupBanks : List Bank :=
  [.reader, .headerValue, .tagValue, .markers, .payload,
    .temporary, .discard, .copyRestore, .compareReverse, .compareNormal] ++
    (List.finRange 5).map Bank.operand

inductive Label where
  | boot (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label)
  | header (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
  | headerDone
  | headerDiscard (l : Fin 1)
  | copyDimension (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label)
  | dimensionNormal (l : Fin 1)
  | compareHeader
  | clearPorts (i : Fin 5) (l : Fin 1)
  | readTag (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
  | tagReady
  | tag (i : Fin 5)
  | dispatch
  | tagDiscard (request : Option Request) (fields : Fin 6) (l : Fin 1)
  | field (request : Request) (slot more : Fin 5) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
  | fieldDone (request : Request) (slot more : Fin 5)
  | fieldDiscard (request : Request) (slot more : Fin 5) (l : Fin 1)
  | issue (request : Request)
  | eof
  | cleanup (ok : Bool) (i : Fin cleanupBanks.length) (l : Fin 1)
  | done | reject
  deriving DecidableEq, Fintype

instance : Inhabited Label := ⟨.boot .emit⟩

def getRead (v : Local) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local := v.parser.read
def putRead (v : Local) (s : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local :=
  {v with parser := {v.parser with read := s}}
def getIO (v : Local) : Symbol := v.io
def putIO (v : Local) (s : Symbol) : Local := {v with io := s}
def putParserIO (v : Local) (s : Symbol) : Local :=
  {v with parser := {v.parser with io := s}}
def resetTag (v : Local) : Local :=
  {v with parser := {v.parser with tag := 0}}

def addTagBit (v : Local) (bit : Fin 5) : Local :=
  {v with parser := {v.parser with
    tag := ⟨(v.parser.tag.val + if v.io.getD false then 2 ^ bit.val else 0) % 16,
      Nat.mod_lt _ (by decide)⟩}}

def bootCode : Fin 3 → Bank := ![.input, .copyRestore, .reader]
def dimensionCopyCode : Fin 3 → Bank := ![.dimension, .copyRestore, .compareReverse]
def dimensionTransferCode : Fin 2 → Bank := ![.compareReverse, .compareNormal]
def drainCode (bank : Bank) (_ : Fin 1) : Bank := bank
def cleanupCode (i : Fin cleanupBanks.length) (_ : Fin 1) : Bank :=
  cleanupBanks[i.val]'i.isLt

/-- Header and tag each have a dedicated value bank. A record field instead
lands directly in its static operand port in normal little-endian bit order.
The emitted source code goes to discard and is actually drained after a read. -/
def readCode (destination : Bank) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Bank
  | .reader => .reader
  | .markers => .markers
  | .payload => .payload
  | .value => destination
  | .temporary => .temporary
  | .output => .discard

def cleanupEntry (ok : Bool) : Label :=
  if h : 0 < cleanupBanks.length then .cleanup ok ⟨0, h⟩ 0
  else if ok then .done else .reject

def afterCleanup (ok : Bool) (i : Fin cleanupBanks.length) : Label :=
  if h : i.val + 1 < cleanupBanks.length then .cleanup ok ⟨i.val + 1, h⟩ 0
  else if ok then .done else .reject

def afterClear (i : Fin 5) : Label :=
  if h : i.val + 1 < 5 then .clearPorts ⟨i.val + 1, h⟩ 0
  else .readTag (.read .unary)

def afterField (request : Request) (slot more : Fin 5) : Label :=
  if more.val = 0 then .issue request
  else if h : slot.val + 1 < 5 then
    .field request ⟨slot.val + 1, h⟩
      ⟨more.val - 1, by have hm := more.isLt; omega⟩ (.read .unary)
  else cleanupEntry false

/-- The first read is the first field; `fields` is a bounded static arity.
`none,0` is exactly the end marker. No field is inferred from an empty port. -/
def afterTagDiscard (request : Option Request) (fields : Fin 6) : Label :=
  match request with
  | none => .eof
  | some r =>
    if fields.val = 0 then .issue r
    else .field r 0 ⟨fields.val - 1, by have hf := fields.isLt; omega⟩ (.read .unary)

def dispatchLabel (tag : Fin 16) : Label :=
  match tag.val with
  | 0 => .tagDiscard none 0 0
  | 1 => .tagDiscard (some (.known .h)) 1 0
  | 2 => .tagDiscard (some (.known .x)) 1 0
  | 3 => .tagDiscard (some (.known .t)) 1 0
  | 4 => .tagDiscard (some (.known .tdg)) 1 0
  | 5 => .tagDiscard (some (.known .rzPi)) 1 0
  | 6 => .tagDiscard (some (.known .cx)) 2 0
  | 7 => .tagDiscard (some (.known .rotation)) 5 0
  | 8 => .tagDiscard (some (.known .pauli)) 3 0
  | 9 => .tagDiscard (some (.known .phase)) 4 0
  | 10 => .tagDiscard (some (.known .mark)) 0 0
  | 11 => .tagDiscard (some .forward) 0 0
  | 12 => .tagDiscard (some .backward) 0 0
  | _ => cleanupEntry false

abbrev Instruction := NativeControllerAssembly.Instruction Bank Label

/-- Exactly one hardware interaction is issued for one complete record.
The unknown input's inverse is a backward request, never a known gate. -/
def requestInstruction : Request → Instruction
  | .known gate => .known gate (.clearPorts 0 0)
  | .forward => .forward (.clearPorts 0 0)
  | .backward => .backward (.clearPorts 0 0)

/-- Complete fixed code table. All dynamic bit strings are read through
paid stack instructions. In particular no readout function or pure native
decoder is called by this table. -/
def code : Label → Instruction
  | .boot l => .classical
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt bootCode Label.boot (.header (.read .unary))
        getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l))
  | .header l => .classical
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode .headerValue) Label.header .headerDone
        getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l))
  | .headerDone => .classical
      (.branch (fun v => v.parser.read.1.1)
        (.goto (fun _ => .headerDiscard 0))
        (.goto (fun _ => cleanupEntry false)))
  | .headerDiscard l => .classical
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (drainCode .discard) Label.headerDiscard (.copyDimension .emit)
        getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l))
  | .copyDimension l => .classical
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt dimensionCopyCode Label.copyDimension (.dimensionNormal 0)
        getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l))
  | .dimensionNormal l => .classical
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt dimensionTransferCode Label.dimensionNormal .compareHeader
        getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l))
  | .compareHeader => .classical
      (.pop .headerValue (fun v b => putIO v b)
        (.pop .compareNormal (fun v b => putParserIO v b)
          (.branch (fun v => decide (v.io = v.parser.io))
            (.branch (fun v => v.io.isSome)
              (.goto (fun _ => .compareHeader))
              (.goto (fun _ => .clearPorts 0 0)))
            (.goto (fun _ => cleanupEntry false)))))
  | .clearPorts i l => .classical
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (drainCode (.operand i)) (Label.clearPorts i) (afterClear i)
        getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l))
  | .readTag l => .classical
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode .tagValue) Label.readTag .tagReady
        getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l))
  | .tagReady => .classical
      (.branch (fun v => v.parser.read.1.1)
        (.load resetTag (.goto (fun _ => .tag 0)))
        (.goto (fun _ => cleanupEntry false)))
  | .tag bit => .classical
      (.pop .tagValue (fun v b => putIO v b)
        (if h : bit.val < 4 then
          .branch (fun v => v.io.isSome)
            (.load (fun v => addTagBit v bit)
              (.goto (fun _ => .tag ⟨bit.val + 1, by omega⟩)))
            (.goto (fun _ => .dispatch))
         else .branch (fun v => v.io.isSome)
           (.goto (fun _ => cleanupEntry false))
           (.goto (fun _ => .dispatch))))
  | .dispatch => .classical (.goto (fun v => dispatchLabel v.parser.tag))
  | .tagDiscard request fields l => .classical
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (drainCode .discard) (Label.tagDiscard request fields)
        (afterTagDiscard request fields) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l))
  | .field request slot more l => .classical
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode (.operand slot)) (Label.field request slot more)
        (.fieldDone request slot more) getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l))
  | .fieldDone request slot more => .classical
      (.branch (fun v => v.parser.read.1.1)
        (.goto (fun _ => .fieldDiscard request slot more 0))
        (.goto (fun _ => cleanupEntry false)))
  | .fieldDiscard request slot more l => .classical
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (drainCode .discard) (Label.fieldDiscard request slot more)
        (afterField request slot more) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l))
  | .issue request => requestInstruction request
  | .eof => .classical
      (.peek .reader (fun v b => putIO v b)
        (.branch (fun v => v.io.isSome)
          (.goto (fun _ => cleanupEntry false))
          (.goto (fun _ => cleanupEntry true))))
  | .cleanup ok i l => .classical
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (cleanupCode i) (Label.cleanup ok i) (afterCleanup ok i)
        getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l))
  | .done => .halt true
  | .reject => .halt false

def entry : Label := .boot .emit
def operandPort (i : Fin 5) : Bank := .operand i
def persistentBanks : List Bank := [.input, .dimension]

/-- Pure initial-store notation only. The caller must obtain both real tapes
by its actual paid preprocessing. `dimension` is canonical n.bits in normal
order; `input` is the reversed serialization, not a reverse record operation. -/
def inputStore (chronological : Bits) (n : ℕ) : Bank → Bits
  | .input => chronological.reverse
  | .dimension => n.bits
  | _ => []

/-- The persistent sources survive a complete dispatch and all operand/work
banks are empty at the explicit return labels. This is target notation, not a
theorem or a host-state update executed by code. -/
def clearedStore (chronological : Bits) (n : ℕ) : Bank → Bits :=
  inputStore chronological n

/-!
Stable embedding boundary:

* Map `Bank.operand i` to the enclosing Hybrid Program.operands i exactly.
* Map input/dimension to distinct protected tapes in the stated orientations.
* Rename all other fixed banks injectively to fresh enclosing work banks.
* Override Label.done by a classical goto to the two-label readout continuation.
* Override Label.reject by a classical goto to the enclosing fault continuation.
  Merely mapInstruction-renaming these labels preserves .halt and is wrong.

Only one record's five real ports are consulted by an interaction. The source
serialized word is retained, but it is never decoded by a host callback.
No DescriptorReady/runs/cost premise is a parameter of this concrete code.
The eventual consumer must prove these properties for original G107 output.
-/

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeDispatch
