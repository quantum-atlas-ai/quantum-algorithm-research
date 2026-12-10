import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordSyntaxModel
import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! A fixed native per-gate builder. Every unbounded value is a Bool stack.
The finite control only selects static banks, fixed tags and fifteen Toffoli
positions. Subroutine calls expand the existing real finite TM2 programs.
No Plan, native word, integer or input-dependent list is stored in Local. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordBuilder
open Turing


inductive Work where
  | header | word | adjointWord | source | mark | forward | backward
  | m | wire | count | a | b | target | scan | test | code
  | restore | copyBuffer | counterTemp | trimTemp | rejectScratch
  deriving DecidableEq,Fintype

inductive Bank where
  | numeric : Fin 191 → Bank
  | «meta» : Fin 5 → Bank
  | work : Work → Bank
  deriving DecidableEq,Fintype

def workList : List Work :=
  [.header,.word,.adjointWord,.source,.mark,.forward,.backward,
   .m,.wire,.count,.a,.b,.target,.scan,.test,.code,
   .restore,.copyBuffer,.counterTemp,.trimTemp,.rejectScratch]

def banks : List Bank :=
  (List.finRange 191).map Bank.numeric ++
    (List.finRange 5).map Bank.meta ++ workList.map Bank.work

def outputBank : Fin 7 → Bank :=
  ![.work .header,.work .word,.work .adjointWord,.work .source,
    .work .mark,.work .forward,.work .backward]

structure Local where
  io : Option Bool
  first : Bool
  second : Bool
  counter : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.Local
  deriving DecidableEq,Fintype,Inhabited

def getIO (v : Local) : Option Bool := v.io
def putIO (v : Local) (b : Option Bool) : Local := {v with io:=b}
def getCounter (v : Local) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.Local := v.counter
def putCounter (v : Local) (c : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.Local) : Local := {v with counter:=c}

/-- All stage parameters are finite code-generation data, never counters. -/
inductive Stage where
  | start
  | wordStart (adjoint : Bool)
  | pauliStart (adjoint secondString : Bool)
  | pauliLoop (adjoint secondString : Bool)
  | pauliEmit (adjoint secondString : Bool)
  | pauliDone (adjoint secondString : Bool)
  | wordFinish (adjoint : Bool)
  | sourceStart
  | basisStart (last : Bool)
  | basisLoop (last : Bool)
  | basisEmit (last : Bool)
  | basisAdvance (last : Bool)
  | zeroPrefix
  | flipStart (secondPass : Bool)
  | flipLoop (secondPass : Bool)
  | flipEmit (secondPass : Bool)
  | andUpStart
  | andUpLoop (firstStage : Bool)
  | andUpEmit (firstStage : Bool) (position : Fin 15)
  | andUpNext (firstStage : Bool)
  | central
  | andDownLoop
  | andDownTest
  | andDownFirst
  | andDownRegular
  | andDownEmit (position : Fin 15)
  | andDownNext
  | finish
  | done
  deriving DecidableEq,Fintype

abbrev PC := Stage × Fin 32

/-- Fixed instruction-table entries. Literal values have a finite bound;
arbitrary Nat metadata cannot occur in this instruction language. -/
inductive Action where
  | literal (out : Bank) (value : Fin 16)
  | emitNat (source out : Bank)
  | axis (reverse : Bool) (out : Bank)
  | copy (source destination : Bank) (reverse : Bool)
  | clear (bank : Bank)
  | set (bank : Bank) (value : Fin 16)
  | increment (bank : Bank)
  | decrement (bank : Bank)
  | normalize (bank : Bank)
  | pair (bank : Bank) (present empty : Stage)
  | bit (bank : Bank) (one zero empty : Stage)
  | branch (positive zero : Stage)
  | jump (next : Stage)
  | halt
  deriving DecidableEq

def outWord (adjoint : Bool) : Bank :=
  if adjoint then .work .adjointWord else .work .word

def rotation (out : Bank) (j : Fin 2) (adjoint : Bool) : List Action :=
  [.literal out 7,.literal out ⟨j.val,by omega⟩,
   .emitNat (.numeric (if j=0 then 89 else 100)) out,
   .emitNat (.numeric (if j=0 then 90 else 101)) out,
   .emitNat (.numeric (if j=0 then 91 else 102)) out,
   .literal out (if adjoint then 1 else 0)]

def phase (out : Bank) (adjoint : Bool) : List Action :=
  [.literal out 9,
   .copy (.numeric 123) (.work .code) false,
   .normalize (.work .code),.emitNat (.work .code) out,
   .copy (.numeric 124) (.work .code) false,
   .normalize (.work .code),.emitNat (.work .code) out,
   .copy (.numeric 125) (.work .code) false,
   .normalize (.work .code),.emitNat (.work .code) out,
   .literal out (if adjoint then 1 else 0)]

def oneGate (tag : Fin 16) (wire out : Bank) : List Action :=
  [.literal out tag,.emitNat wire out]

def cxGate (control target out : Bank) : List Action :=
  [.literal out 6,.emitNat control out,.emitNat target out]

/-- The actual fifteen elementary positions, in forward Toffoli order.
inverseEach adjoints each position without changing their order. -/
def toffoli (position : Fin 15) (inverseEach : Bool) : List Action :=
  let out : Bank := .work .source
  let a : Bank := .work .a
  let b : Bank := .work .b
  let t : Bank := .work .target
  let tg : Fin 16 := if inverseEach then 4 else 3
  let tdg : Fin 16 := if inverseEach then 3 else 4
  match position.val with
  | 0 => oneGate 1 t out
  | 1 => cxGate b t out
  | 2 => oneGate tdg t out
  | 3 => cxGate a t out
  | 4 => oneGate tg t out
  | 5 => cxGate b t out
  | 6 => oneGate tdg t out
  | 7 => cxGate a t out
  | 8 => oneGate tg b out
  | 9 => oneGate tg t out
  | 10 => oneGate 1 t out
  | 11 => cxGate a b out
  | 12 => oneGate tg a out
  | 13 => oneGate tdg b out
  | _ => cxGate a b out

/-- This finite table describes every live main block. Dynamic loops re-enter
these finite stages and update actual binary counter/scan stacks. -/
def table : Stage → List Action
  | .start =>
    [.emitNat (.meta 0) (.work .header),.jump (.wordStart false)]
  | .wordStart adj =>
    rotation (outWord adj) 0 true ++ rotation (outWord adj) 1 true ++
      (if adj then [] else phase (outWord adj) false) ++
      [.jump (.pauliStart adj (!adj))]
  | .pauliStart adj second =>
    [.copy (.meta (if second then 2 else 1)) (.work .scan) (!adj)] ++
      (if adj then [.set (.work .wire) 2]
       else [.copy (.meta 0) (.work .wire) false,.increment (.work .wire)]) ++
      [.jump (.pauliLoop adj second)]
  | .pauliLoop adj second =>
    [.pair (.work .scan) (.pauliEmit adj second) (.pauliDone adj second)]
  | .pauliEmit adj second =>
    [.literal (outWord adj) 8,.literal (outWord adj) (if second then 1 else 0),
     .emitNat (.work .wire) (outWord adj),.axis (!adj) (outWord adj)] ++
      (if adj then [.increment (.work .wire)]
       else [.decrement (.work .wire),.normalize (.work .wire)]) ++
      [.jump (.pauliLoop adj second)]
  | .pauliDone adj second =>
    [.jump (if second=adj then .wordFinish adj else .pauliStart adj (!second))]
  | .wordFinish adj =>
    (if adj then phase (outWord adj) true else []) ++
      rotation (outWord adj) 1 false ++ rotation (outWord adj) 0 false ++
      [.jump (if adj then .sourceStart else .wordStart true)]
  | .sourceStart =>
    [.copy (.meta 0) (.work .m) false,
     .increment (.work .m),.increment (.work .m),.jump (.basisStart false)]
  | .basisStart last =>
    [.copy (.meta 3) (.work .scan) true,
     .copy (.meta 0) (.work .wire) false,.increment (.work .wire),
     .jump (.basisLoop last)]
  | .basisLoop last =>
    [.bit (.work .scan) (.basisEmit last) (.basisAdvance last)
      (if last then .finish else .zeroPrefix)]
  | .basisEmit last =>
    oneGate 2 (.work .wire) (.work .source) ++ [.jump (.basisAdvance last)]
  | .basisAdvance last =>
    [.decrement (.work .wire),.normalize (.work .wire),.jump (.basisLoop last)]
  | .zeroPrefix =>
    oneGate 2 (.work .m) (.work .source) ++
      oneGate 5 (.work .m) (.work .source) ++
      oneGate 2 (.work .m) (.work .source) ++ [.jump (.flipStart false)]
  | .flipStart second =>
    [.copy (.work .m) (.work .count) false,.jump (.flipLoop second)]
  | .flipLoop second =>
    [.decrement (.work .count),
     .branch (.flipEmit second) (if second then .basisStart true else .andUpStart)]
  | .flipEmit second =>
    [.normalize (.work .count)] ++ oneGate 2 (.work .count) (.work .source) ++
      [.jump (.flipLoop second)]
  | .andUpStart =>
    [.copy (.meta 0) (.work .count) false,.increment (.work .count),
     .set (.work .a) 0,.set (.work .b) 1,
     .copy (.work .m) (.work .target) false,.jump (.andUpLoop true)]
  | .andUpLoop first =>
    [.decrement (.work .count),.branch (.andUpEmit first 0) .central]
  | .andUpEmit first i =>
    toffoli i true ++
      [.jump (if h : i.val<14 then .andUpEmit first ⟨i.val+1,by omega⟩
        else .andUpNext first)]
  | .andUpNext first =>
    (if first then [.set (.work .a) 2,.copy (.work .m) (.work .b) false]
     else [.increment (.work .a),.increment (.work .b)]) ++
      [.increment (.work .target),.jump (.andUpLoop false)]
  | .central =>
    [.decrement (.work .target),.normalize (.work .target),
     .decrement (.work .a),.normalize (.work .a),
     .decrement (.work .b),.normalize (.work .b)] ++
      oneGate 5 (.work .target) (.work .source) ++
      [.copy (.meta 0) (.work .count) false,.increment (.work .count),
       .jump .andDownLoop]
  | .andDownLoop =>
    [.decrement (.work .count),.branch .andDownTest (.flipStart true)]
  | .andDownTest =>
    [.normalize (.work .count),.copy (.work .count) (.work .test) false,
     .decrement (.work .test),.branch .andDownRegular .andDownFirst]
  | .andDownFirst =>
    [.set (.work .a) 0,.set (.work .b) 1,
     .copy (.work .m) (.work .target) false,.jump (.andDownEmit 14)]
  | .andDownRegular => [.jump (.andDownEmit 14)]
  | .andDownEmit i =>
    toffoli i false ++
      [.jump (if h : 0 < i.val then .andDownEmit ⟨i.val-1,by omega⟩
        else .andDownNext)]
  | .andDownNext =>
    [.decrement (.work .a),.normalize (.work .a),
     .decrement (.work .b),.normalize (.work .b),
     .decrement (.work .target),.normalize (.work .target),.jump .andDownLoop]
  | .finish =>
    [.literal (.work .mark) 10,.literal (.work .forward) 11,
     .literal (.work .backward) 12,.jump .done]
  | .done => [.halt]

/-- Only the current finite code address and a finite callee label are saved.
All operand banks are recovered from the fixed table at that address. -/
inductive Label where
  | main (pc : PC)
  | clear (pc : PC) (sub : Fin 1)
  | set (pc : PC) (sub : Fin 1)
  | emitNat (pc : PC) (sub : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label)
  | copyClear (pc : PC) (sub : Fin 1)
  | copyRead (pc : PC) (sub : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label)
  | copyFinish (pc : PC) (sub : Fin 1)
  | increment (pc : PC) (sub : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment.Label)
  | decrement (pc : PC) (sub : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.Label)
  | normalizeReverse (pc : PC) (sub : Fin 1)
  | normalizeTrim (pc : PC)
  | normalizeRestore (pc : PC) (sub : Fin 1)
  | reject
  deriving DecidableEq,Fintype

abbrev Statement := TM2.Stmt (fun _ : Bank => Bool) Label Local
def stagePC (s : Stage) : PC := (s,0)
def nextPC (p : PC) : PC := (p.1,⟨(p.2.val+1)%32,Nat.mod_lt _ (by decide)⟩)
def current (p : PC) : Action := (table p.1).getD p.2.val .halt
def entry : Label := .main (stagePC .start)
instance : Inhabited Label := ⟨entry⟩

def jump (p : PC) : Statement := .goto (fun _ => .main p)
def literal (out : Bank) (value : Fin 16) (next : PC) : Statement :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits out (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits value.val) (jump next)

def axis (reverse : Bool) (out : Bank) (next : PC) : Statement :=
  .branch Local.first
    (.branch Local.second (literal out 3 next)
      (literal out (if reverse then 2 else 1) next))
    (.branch Local.second (literal out (if reverse then 1 else 2) next)
      (literal out 0 next))

def emitCode (source out : Bank) : Fin 3 → Bank :=
  ![source,.work .restore,out]
def pairCode (source destination : Bank) : Fin 2 → Bank := ![source,destination]
def counterCode (bank : Bank) : Fin 2 → Bank := ![bank,.work .counterTemp]

def action (a : Action) (pc : PC) : Statement :=
  let next := nextPC pc
  match a with
  | .literal out value => literal out value next
  | .emitNat _ _ => .goto (fun _ => .emitNat pc .count)
  | .axis reverse out => axis reverse out next
  | .copy _ _ _ => .goto (fun _ => .copyClear pc 0)
  | .clear _ => .goto (fun _ => .clear pc 0)
  | .set _ _ => .goto (fun _ => .set pc 0)
  | .increment _ => .goto (fun _ => .increment pc .carry)
  | .decrement _ => .goto (fun _ => .decrement pc .borrow)
  | .normalize _ => .goto (fun _ => .normalizeReverse pc 0)
  | .pair bank present empty =>
    .pop bank (fun v b => {v with io:=b})
      (.branch (fun v => v.io.isSome)
        (.load (fun v => {v with first:=v.io.getD false})
          (.pop bank (fun v b => {v with io:=b})
            (.branch (fun v => v.io.isSome)
              (.load (fun v => {v with second:=v.io.getD false})
                (jump (stagePC present)))
              (.goto (fun _ => .reject)))))
        (jump (stagePC empty)))
  | .bit bank one zero empty =>
    .pop bank (fun v b => {v with io:=b})
      (.branch (fun v => v.io.isSome)
        (.branch (fun v => v.io.getD false) (jump (stagePC one))
          (jump (stagePC zero)))
        (jump (stagePC empty)))
  | .branch positive zero =>
    .branch (fun v => v.counter.1) (jump (stagePC positive)) (jump (stagePC zero))
  | .jump s => jump (stagePC s)
  | .halt => .halt

/-- The sole source table. Every load/goto/branch reads finite Local only;
the subroutines themselves perform all variable arithmetic/copy operations.
The fallback halt branches are unreachable after a correctly dispatched call,
because each saved PC still names its original fixed Action. -/
def program : Label → Statement
  | .main p => action (current p) p
  | .clear p l =>
    match current p with
    | .clear bank =>
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => bank) (Label.clear p) (.main (nextPC p))
        getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
    | _ => .halt
  | .set p _ =>
    match current p with
    | .set bank value =>
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => bank) (Label.set p)
        (.main (nextPC p)) getIO putIO
        (.pop 0 (fun _ b => b)
          (.branch Option.isSome (.goto (fun _ => 0))
            (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits 0 value.val.bits.reverse .halt)))
    | _ => .halt
  | .emitNat p l =>
    match current p with
    | .emitNat source out =>
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (emitCode source out) (Label.emitNat p)
        (.main (nextPC p)) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l)
    | _ => .halt
  | .copyClear p l =>
    match current p with
    | .copy _ destination _ =>
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => destination) (Label.copyClear p)
        (.copyRead p .emit) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
    | _ => .halt
  | .copyRead p l =>
    match current p with
    | .copy source destination reverse =>
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (emitCode source (if reverse then destination else .work .copyBuffer))
        (Label.copyRead p)
        (if reverse then .main (nextPC p) else .copyFinish p 0)
        getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l)
    | _ => .halt
  | .copyFinish p l =>
    match current p with
    | .copy _ destination _ =>
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (pairCode (.work .copyBuffer) destination)
        (Label.copyFinish p) (.main (nextPC p)) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
    | _ => .halt
  | .increment p l =>
    match current p with
    | .increment bank =>
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (counterCode bank) (Label.increment p) (.main (nextPC p))
        getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment.program l)
    | _ => .halt
  | .decrement p l =>
    match current p with
    | .decrement bank =>
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (counterCode bank) (Label.decrement p) (.main (nextPC p))
        getCounter putCounter (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.program l)
    | _ => .halt
  | .normalizeReverse p l =>
    match current p with
    | .normalize bank =>
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (pairCode bank (.work .trimTemp))
        (Label.normalizeReverse p) (.normalizeTrim p)
        getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
    | _ => .halt
  | .normalizeTrim p =>
    match current p with
    | .normalize bank =>
      .pop (.work .trimTemp) (fun v b => {v with io:=b})
        (.branch (fun v => v.io.isSome)
          (.branch (fun v => v.io.getD false)
            (.push bank (fun _ => true)
              (.goto (fun _ => .normalizeRestore p 0)))
            (.goto (fun _ => .normalizeTrim p)))
          (jump (nextPC p)))
    | _ => .halt
  | .normalizeRestore p l =>
    match current p with
    | .normalize bank =>
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (pairCode (.work .trimTemp) bank)
        (Label.normalizeRestore p) (.main (nextPC p)) getIO putIO
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
    | _ => .halt
  | .reject => .pop (.work .rejectScratch) (fun v b => {v with io:=b})
      (.goto (fun _ => .reject))

/-- Boundary input: the upstream and outer splitter physically supply these
tapes. Every builder work bank is initially empty; none is a supplied word. -/
def inputStore (numeric : Fin 191 → List Bool) (metadata : Fin 5 → List Bool) :
    Bank → List Bool
  | .numeric i => numeric i
  | .meta i => metadata i
  | .work _ => []

def initial (numeric : Fin 191 → List Bool) (metadata : Fin 5 → List Bool) :
    TM2.Cfg (fun _ : Bank => Bool) Label Local :=
  ⟨some entry,default,inputStore numeric metadata⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordBuilder
