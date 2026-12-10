import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordSyntaxModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordBuilderMachineModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWordModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackTM2Model
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Emitter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Temporary concrete outer table, not a frozen endpoint or a proved run.

Its per-gate source dependency is the independently authored concrete
NativeWordBuilder table. Every call below is to that table or an existing
proved finite program; no desired execution or cost is a runtime argument.
The actual original input is split before G106, metadata are outside its191
stacks, and the fixed Plan is packaged on work stacks rather than supplied.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine
open Turing


inductive Bank where
  | builder (b : NativeWordBuilder.Bank)
  | metadataReverse (i : Fin 5)
  | input
  | reader
  | packed
  | parseWork (s : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Slot)
  | frameWork (s : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.Slot)
  | copyRestore
  | emitter (s : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Emitter.Slot)
  deriving DecidableEq,Fintype

/-- All state components are finite. Unbounded counters and fields occupy
the explicit stacks; neither a Nat nor a Plan is a local-state component. -/
structure Local where
  parse : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Local
  builder : NativeWordBuilder.Local
  emitter : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Emitter.Local
  io : Symbol
  deriving Fintype,Inhabited

def getParse (v : Local) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Local := v.parse
def putParse (v : Local) (s : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Local) : Local := {v with parse := s}
def getBuilder (v : Local) : NativeWordBuilder.Local := v.builder
def putBuilder (v : Local) (s : NativeWordBuilder.Local) : Local := {v with builder := s}
def getEmitter (v : Local) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Emitter.Local := v.emitter
def putEmitter (v : Local) (s : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Emitter.Local) : Local := {v with emitter := s}
def getIO (v : Local) : Symbol := v.io
def putIO (v : Local) (s : Symbol) : Local := {v with io := s}

abbrev NumericLabel := BitStackTM2.Label RawSchedulePreparedWord.compiled.states

/-- Lower the already fixed entire G106 instruction table, including its
actual boot and one true stopped transition. -/
def numericProgram : NumericLabel →
    TM2.Stmt (fun _ : Fin 191 => Bool) NumericLabel Symbol :=
  BitStackTM2.program RawSchedulePreparedWord.program RawSchedulePreparedWord.compiled.entry

/-- Only the builder's banks and retained reversed metadata need an outer
drain. The parser, copier, frame packager and emitter clear their own work
banks in their actual complete theorems; raw input/reader/packed are consumed. -/
def cleanupBanks : List Bank :=
  NativeWordBuilder.banks.map Bank.builder ++
    (List.finRange 5).map Bank.metadataReverse

inductive Label where
  | boot (l : Fin 1)
  | parse (i : Fin 6) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Label)
  | metadata (i : Fin 5) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label)
  | numeric (l : NumericLabel)
  | builder (l : NativeWordBuilder.Label)
  | seed
  | pack (i : Fin 8) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.Label)
  | prefix
  | toEmitter (l : Fin 1)
  | emitter (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Emitter.Label)
  | cleanup (i : Fin cleanupBanks.length) (l : Fin 1)
  | done
  deriving DecidableEq,Fintype

instance : Inhabited Label := ⟨.boot 0⟩

def afterParse (i : Fin 6) : Label :=
  if h : i.val+1<6 then .parse ⟨i.val+1,h⟩ (.read (.read .unary))
  else .metadata 0 .emit

def afterMetadata (i : Fin 5) : Label :=
  if h : i.val+1<5 then .metadata ⟨i.val+1,h⟩ .emit else .numeric none

def afterPack (i : Fin 8) : Label :=
  if i.val=0 then .prefix
  else .pack ⟨i.val-1,by have hi := i.isLt; omega⟩ (.copy false .emit)

def cleanupEntry : Label :=
  if h : 0<cleanupBanks.length then .cleanup ⟨0,h⟩ 0 else .done

def afterCleanup (i : Fin cleanupBanks.length) : Label :=
  if h : i.val+1<cleanupBanks.length then .cleanup ⟨i.val+1,h⟩ 0 else .done

def bootCode : Fin 2 → Bank := ![.input,.reader]

/-- FramedTake returns the actual reverse payload. The numerical blob lands
directly on G106's original input stack184 in its required orientation. -/
def parseDestination (i : Fin 6) : Bank :=
  if i.val=0 then .builder (.numeric 184)
  else .metadataReverse ⟨i.val-1,by have hi := i.isLt; omega⟩

def parseCode (i : Fin 6) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Slot → Bank
  | .reader => .reader
  | .output => parseDestination i
  | s => .parseWork s

/-- NatEmit's copy entry preserves each reversed field and emits its normal
bit order on the builder metadata bank. Round bits remain available in both
orders for numerical use and genuine FrameCopy packaging. -/
def metadataCode (i : Fin 5) : Fin 3 → Bank :=
  ![.metadataReverse i,.copyRestore,.builder (.meta i)]

def numericCode (i : Fin 191) : Bank := .builder (.numeric i)
def builderCode (b : NativeWordBuilder.Bank) : Bank := .builder b

/-- Fixed parameter order: header,W,Wadj,source,mark,F,B,rounds.bits.
Every source is a real reverse bit tape produced before the packager runs. -/
def parameterSource (i : Fin 8) : Bank :=
  if h : i.val<7 then .builder (NativeWordBuilder.outputBank ⟨i.val,h⟩)
  else .metadataReverse 4

def frameCode (i : Fin 8) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.Slot → Bank
  | .source => parameterSource i
  | .output => .packed
  | s => .frameWork s

def emitterCode (s : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Emitter.Slot) : Bank := .emitter s
def emitterInputBank : Bank := .emitter (.inl .tag)
def outputBank : Bank := .emitter (.inl .output)
def emitterTransferCode : Fin 2 → Bank := ![.packed,emitterInputBank]

def cleanupCode (i : Fin cleanupBanks.length) (_ : Fin 1) : Bank :=
  cleanupBanks[i.val]'i.isLt

/-- A statically fixed literal prefix is pushed in the order which leaves
the original literal at the head of the stack. No input-dependent bit list
is used in this constructor by the concrete outer table below. -/
def prependLiteral (bits : List Bool) (bank : Bank)
    (next : TM2.Stmt (fun _ : Bank => Bool) Label Local) :
    TM2.Stmt (fun _ : Bank => Bool) Label Local :=
  bits.foldl (fun stmt bit => .push bank (fun _ => bit) stmt) next

/-- The literal prefix encodes the fixed Plan and fixed table arity8. The
eight actual framed payloads and k=0 suffix are built on real work stacks. -/
def fixedPrefix : List Bool :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.planBits NativeWord.fixedPlan ++ Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 8

def program : Label → TM2.Stmt (fun _ : Bank => Bool) Label Local
  | .boot l =>
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt bootCode Label.boot (.parse 0 (.read (.read .unary)))
        getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .parse i l =>
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (parseCode i) (Label.parse i) (afterParse i)
        getParse putParse (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.program l)
  | .metadata i l =>
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (metadataCode i) (Label.metadata i) (afterMetadata i)
        getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l)
  | .numeric l =>
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt numericCode Label.numeric (.builder NativeWordBuilder.entry)
        getIO putIO (numericProgram l)
  | .builder l =>
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt builderCode Label.builder .seed
        getBuilder putBuilder (NativeWordBuilder.program l)
  | .seed =>
      .push .packed (fun _ => false) (.goto (fun _ => .pack 7 (.copy false .emit)))
  | .pack i l =>
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (frameCode i) (Label.pack i) (afterPack i)
        getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.program l)
  | .prefix =>
      prependLiteral fixedPrefix .packed (.goto (fun _ => .toEmitter 0))
  | .toEmitter l =>
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt emitterTransferCode Label.toEmitter (.emitter (.start 0))
        getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .emitter l =>
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt emitterCode Label.emitter cleanupEntry
        getEmitter putEmitter (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Emitter.program l)
  | .cleanup i l =>
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (cleanupCode i) (Label.cleanup i) (afterCleanup i)
        getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .done => .halt

/-- This is the only runtime input. In particular it contains neither Plan
data nor numeric output fields, base templates, a gate list or a matrix. -/
def initial (A Ω T E Z : BinaryRationalInput) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (rounds : ℕ) : TM2.Cfg (fun _ : Bank => Bool) Label Local :=
  TM2.init Bank.input (NativeWord.combinedInput A Ω T E Z n p q i₀ rounds).reverse

def final (bits : List Bool) (v : Local) : TM2.Cfg (fun _ : Bank => Bool) Label Local :=
  ⟨none,v,Function.update (fun _ => []) outputBank bits.reverse⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine
