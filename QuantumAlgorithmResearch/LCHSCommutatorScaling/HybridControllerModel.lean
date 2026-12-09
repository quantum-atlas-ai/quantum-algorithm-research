import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeChronologyModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeInitialized
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleMachine
import QuantumAlgorithmResearch.LCHSCommutatorScaling.InitializedRetry
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Papers.ProjectorQAOA26.StageStability.ActualWord
open Qatlib.Papers.ProjectorQAOA26.StageStability
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Fixed finite interactive execution model for the capped native controller.
The concrete input program is fixed separately in NativeControllerModel.

The classical program has fixed finite control and one fixed finite product local register.
It retains the genuine native and parser local states and a separate Option Bool IO.
All unbounded data are Bool stacks. A deterministic instruction is literally a
TM2 statement; its load/goto functions can inspect only that finite register.
Coin, forward/backward query, known native descriptor, and one-wire measurement
are separate interactions. Neither a word nor a decoder is a machine register.

The denotation of a native request reads the mathematical values of FIVE FIXED
operand ports, as a native hardware interface. Filling those ports from the
actual stream MUST be proved to occur through paid TM2 pop/push/transfer steps.
This is not a serial gate-hardware implementation or fixed-universal synthesis.
In particular gate denotation is not a classical transition, and the program
cannot call decode, evaluate, compute a whole word, or inspect an unknown oracle.

Internal quantum matrices are unnormalized CP branches, including zero leaves.
The original-input consumer begins with G109's density type. This avoids a
positive-mass premise and agrees with the observed mixed-state conventions.
No unitary-membership test is executed to totalize an illegal descriptor.
-/

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController

open Matrix Turing


open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

abbrev Bits := List Bool
abbrev Dimension := NativeInitialized.Dimension
abbrev Density := NativeInitialized.Density
/-- The product is fixed before every input, n, window and retry cap. No
unbounded payload is stored here. All three components already have finite
instances; the native component includes the existing builder/emitter states. -/
structure Local where
  native : NativeWordMachine.Local
  parser : NativeChronology.Parser.Local
  io : Option Bool
  deriving Fintype, Inhabited

def getNative (v : Local) : NativeWordMachine.Local := v.native
def putNative (v : Local) (s : NativeWordMachine.Local) : Local := {v with native := s}
def getParser (v : Local) : NativeChronology.Parser.Local := v.parser
def putParser (v : Local) (s : NativeChronology.Parser.Local) : Local :=
  {v with parser := s}
def getIO (v : Local) : Option Bool := v.io
def putIO (v : Local) (s : Option Bool) : Local := {v with io := s}

/-- The exact three lens laws used in framed StackCall composition. -/
theorem native_get_put (v : Local) (s : NativeWordMachine.Local) :
    getNative (putNative v s)=s := rfl
theorem native_put_put (v : Local) (s t : NativeWordMachine.Local) :
    putNative (putNative v s) t=putNative v t := rfl
theorem native_put_get (v : Local) : putNative v (getNative v)=v := rfl

theorem parser_get_put (v : Local) (s : NativeChronology.Parser.Local) :
    getParser (putParser v s)=s := rfl
theorem parser_put_put (v : Local) (s t : NativeChronology.Parser.Local) :
    putParser (putParser v s) t=putParser v t := rfl
theorem parser_put_get (v : Local) : putParser v (getParser v)=v := rfl

theorem io_get_put (v : Local) (s : Option Bool) : getIO (putIO v s)=s := rfl
theorem io_put_put (v : Local) (s t : Option Bool) :
    putIO (putIO v s) t=putIO v t := rfl
theorem io_put_get (v : Local) : putIO v (getIO v)=v := rfl

/-- Fixed finite tags, not NativeWord.Opcode with unbounded fields. -/
inductive GateTag where
  | h | x | t | tdg | rzPi | cx | rotation | pauli | phase | mark
  deriving DecidableEq, Fintype, Repr

/-- Proof-observation markers are fixed no-ops charged as classical dispatches. -/
inductive Mark where
  | setupDone | trialBegin | wordReady | readoutDone
  deriving DecidableEq, Fintype, Repr

inductive Stop where
  | running | success | failure | fault
  deriving DecidableEq, Fintype, Repr

abbrev TapeConfig (pc bankCount : ℕ) :=
  TM2.Cfg (fun _ : Fin bankCount => Bool) (Fin pc) Local

/-- All indices here have fixed, input-independent bounds. -/
inductive Instruction (pc bankCount : ℕ) where
  | classical (body : TM2.Stmt (fun _ : Fin bankCount => Bool) (Fin pc) Local)
  | coin (destination : Fin bankCount) (next : Fin pc)
  | forward (next : Fin pc)
  | backward (next : Fin pc)
  | known (tag : GateTag) (next : Fin pc)
  | measure (zero one : Fin pc)
  | note (mark : Mark) (next : Fin pc)
  | halt (accepted : Bool)

/-- Natural pc/bank counts are static code sizes, outside every original input. -/
structure Program (pc bankCount : ℕ) where
  code : Fin pc → Instruction pc bankCount
  entry : Fin pc
  initialLocal : Local
  input : Fin bankCount
  operands : Fin 5 → Fin bankCount
  window : Fin bankCount
  retries : Fin bankCount
  rounds : Fin bankCount
  rawWord : Fin bankCount
  chronologicalWord : Fin bankCount

structure Configuration (pc bankCount n : ℕ) where
  classical : TapeConfig pc bankCount
  quantum : Operator (Dimension n)
  stop : Stop

/-- Observer-only natural counters are never passed to the program. -/
structure Charge where
  classical : ℕ := 0
  fair : ℕ := 0
  forward : ℕ := 0
  backward : ℕ := 0
  gates : ℕ := 0
  measurements : ℕ := 0
  deriving DecidableEq, Repr

def Charge.add (a b : Charge) : Charge :=
  ⟨a.classical+b.classical,a.fair+b.fair,a.forward+b.forward,
    a.backward+b.backward,a.gates+b.gates,a.measurements+b.measurements⟩

/-- Only quantum/fair counters are compared with the G109 semantic reference. -/
structure PublicCharge where
  fair : ℕ
  forward : ℕ
  backward : ℕ
  gates : ℕ
  measurements : ℕ
  deriving DecidableEq, Repr

def Charge.public (c : Charge) : PublicCharge :=
  ⟨c.fair,c.forward,c.backward,c.gates,c.measurements⟩

def PublicCharge.add (a b : PublicCharge) : PublicCharge :=
  ⟨a.fair+b.fair,a.forward+b.forward,a.backward+b.backward,
    a.gates+b.gates,a.measurements+b.measurements⟩

def zeroPublic : PublicCharge := ⟨0,0,0,0,0⟩

/-- Checkpoint snapshots belong only to the external execution trace. Producing
one does not execute a host copy or make these lists available to the program. -/
structure Snapshot where
  window : Bits
  retries : Bits
  rounds : Bits
  rawWord : Bits
  chronologicalWord : Bits

/-- Event payloads are external mathematical traces, not machine local state. -/
inductive Event where
  | classical | coin (value : Bool) | forward | backward
  | known (tag : GateTag) (arguments : Fin 5 → Bits)
  | measure (address : Bits) (value : Bool)
  | note (mark : Mark) (snapshot : Snapshot) | halt (accepted : Bool) | fault

structure Execution (pc bankCount n : ℕ) where
  last : Configuration pc bankCount n
  charge : Charge
  events : List Event

def arguments {pc bankCount : ℕ} (P : Program pc bankCount)
    (c : TapeConfig pc bankCount) : Fin 5 → Bits := fun j => c.stk (P.operands j)

def snapshot {pc bankCount : ℕ} (P : Program pc bankCount)
    (c : TapeConfig pc bankCount) : Snapshot :=
  ⟨c.stk P.window,c.stk P.retries,c.stk P.rounds,
    c.stk P.rawWord,c.stk P.chronologicalWord⟩

/-- Register interpretation only: no BitWord or NativeWord stream is decoded. -/
def argumentValues (args : Fin 5 → Bits) : Fin 5 → ℕ :=
  fun j => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue (args j)

def fin2 (x : ℕ) : Fin 2 := ⟨x%2,Nat.mod_lt _ (by decide)⟩
def fin4 (x : ℕ) : Fin 4 := ⟨x%4,Nat.mod_lt _ (by decide)⟩

/-- Total native hardware denotation; legal reachable arguments are an obligation
of the whole consumer, not a caller-supplied certificate or a runtime test. -/
def descriptorOpcode (tag : GateTag) (v : Fin 5 → ℕ) : NativeWord.Opcode :=
  match tag with
  | .h => .h (v 0)
  | .x => .x (v 0)
  | .t => .t (v 0)
  | .tdg => .tdg (v 0)
  | .rzPi => .rzPi (v 0)
  | .cx => .cx (v 0) (v 1)
  | .rotation => .rotation (fin2 (v 0)) (v 1) (v 2) (v 3) (decide (v 4=1))
  | .pauli => .pauli (fin2 (v 0)) (v 1) (fin4 (v 2))
  | .phase => .phase (fin4 (v 0)) (fin4 (v 1)) (fin4 (v 2)) (decide (v 3=1))
  | .mark => .mark

def descriptorRanges (tag : GateTag) (v : Fin 5 → ℕ) : Prop :=
  match tag with
  | .rotation => v 0<2 ∧ v 4<2
  | .pauli => v 0<2 ∧ v 2<4
  | .phase => v 0<4 ∧ v 1<4 ∧ v 2<4 ∧ v 3<2
  | _ => True

def DescriptorReady (n : ℕ) (tag : GateTag) (args : Fin 5 → Bits) : Prop :=
  (∀ j,(argumentValues args j).bits=args j) ∧
  descriptorRanges tag (argumentValues args) ∧
  (descriptorOpcode tag (argumentValues args)).Legal n

def knownMatrix (n : ℕ) (tag : GateTag) (args : Fin 5 → Bits) : Operator (Dimension n) :=
  relabelGate (localPhysicalFinCode n)
    (instructionMatrix (1 : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
      (NativeWord.denoteOpcode n (descriptorOpcode tag (argumentValues args))))

def oracleMatrix (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ) : Operator (Dimension n) :=
  relabelGate (localPhysicalFinCode n) (localPhysicalInput n B)

/-- Reading a wire address is the mathematical interface of one native physical
measurement request. The paid classical parser/counter must already fill port0. -/
def wireReadout (n : ℕ) (address : Bits) : Fin (Dimension n) → Fin 2 :=
  if h : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue address<localPhysicalQubits n then
    wireResetLabel (localPhysicalQubits n) ⟨Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue address,h⟩
  else fun _ => 0

def measuredProjector (n : ℕ) (address : Bits) (b : Bool) : Operator (Dimension n) :=
  Qatlib.Foundations.InstrumentCore.Measurement.Projector
    (Finset.univ.filter fun x => wireReadout n address x=boolEquivFin2 b)

def classicalCode {pc bankCount : ℕ} (P : Program pc bankCount) :
    Fin pc → TM2.Stmt (fun _ : Fin bankCount => Bool) (Fin pc) Local := fun q =>
  match P.code q with
  | .classical body => body
  | _ => .halt

def advance {pc bankCount n : ℕ} (c : Configuration pc bankCount n)
    (next : Fin pc) (X : Operator (Dimension n)) : Configuration pc bankCount n :=
  { c with classical := {c.classical with l := some next},quantum := X }

def single {pc bankCount n : ℕ} (c : Configuration pc bankCount n)
    (price : Charge) (event : Event) : Execution pc bankCount n := ⟨c,price,[event]⟩

/-- One actual classical statement or one declared native interaction. No
gate/unitary decision, parser, integer normalization or complete-word fold occurs
in the control table. Classical statement cost is its genuine Stacks sweep cost.
The unit native dispatch cost is stated separately from gate/query/measurement. -/
def step {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (c : Configuration pc bankCount n) :
    List (Execution pc bankCount n) :=
  if c.stop≠.running then [⟨c,{},[]⟩] else
  match c.classical.l with
  | none => [single {c with stop := .fault} {classical := 1} .fault]
  | some q => match P.code q with
    | .classical body =>
      let price : Charge :=
        {classical := 1+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock body c.classical.var c.classical.stk}
      match TM2.step (classicalCode P) c.classical with
      | none => [single {c with stop := .fault} price .fault]
      | some d => [single {c with classical := d} price .classical]
    | .coin destination next =>
      [false,true].map fun b =>
        let write : TM2.Stmt (fun _ : Fin bankCount => Bool) (Fin pc) Local :=
          .push destination (fun _ => b) (.goto (fun _ => next))
        let d := advance c next (((1/2 : ℂ)) • c.quantum)
        let d := {d with classical := {d.classical with
          stk := Function.update d.classical.stk destination (b::d.classical.stk destination)}}
        single d {classical := 1+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock write c.classical.var c.classical.stk, fair := 1} (.coin b)
    | .forward next =>
      [single (advance c next (conjBranch (oracleMatrix n B) c.quantum))
        {classical := 1,forward := 1} .forward]
    | .backward next =>
      [single (advance c next (conjBranch (oracleMatrix n B)ᴴ c.quantum))
        {classical := 1,backward := 1} .backward]
    | .known tag next =>
      let args := arguments P c.classical;
      [single (advance c next (conjBranch (knownMatrix n tag args) c.quantum))
        {classical := 1,gates := 1} (.known tag args)]
    | .measure zero one =>
      let address := c.classical.stk (P.operands 0);
      [false,true].map fun b =>
        let d := advance c (if b then one else zero)
          (conjBranch (measuredProjector n address b) c.quantum)
        let d := {d with classical := {d.classical with var := putIO d.classical.var (some b)}}
        single d {classical := 1,measurements := 1} (.measure address b)
    | .note mark next =>
      [single (advance c next c.quantum) {classical := 1}
        (.note mark (snapshot P c.classical))]
    | .halt accepted =>
      [single {c with stop := if accepted then .success else .failure}
        {classical := 1} (.halt accepted)]

def run {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) :
    ℕ → Configuration pc bankCount n → List (Execution pc bankCount n)
  | 0,c => [⟨c,{},[]⟩]
  | t+1,c => (step P B c).flatMap fun first =>
      (run P B t first.last).map fun rest =>
        ⟨rest.last,first.charge.add rest.charge,first.events++rest.events⟩

def attempts (events : List Event) : ℕ :=
  (events.filter fun e => match e with | .note .trialBegin _ => true | _ => false).length

structure Observation where
  stop : Stop
  attempts : ℕ
  charge : PublicCharge
  labels : List FineLabel.Outcome
  deriving DecidableEq, Repr

def measurementEvents (events : List Event) : List (Bits × Bool) :=
  events.filterMap fun e => match e with | .measure address b => some (address,b) | _ => none

def isReadoutEnd (e : Event) : Bool :=
  match e with | .note .readoutDone _ => true | _ => false

def labelHistory : List Event → List FineLabel.Outcome
  | [] => []
  | .note .wordReady _::rest =>
      match measurementEvents (rest.takeWhile fun e => !isReadoutEnd e) with
      | [(_,a),(_,b)] => (a,b)::labelHistory rest
      | _ => labelHistory rest
  | _::rest => labelHistory rest

def observation {pc bankCount n : ℕ} (e : Execution pc bankCount n) : Observation :=
  ⟨e.last.stop,attempts e.events,e.charge.public,labelHistory e.events⟩

def outputOperator {pc bankCount n : ℕ}
    (xs : List (Execution pc bankCount n)) (o : Observation) : Operator (Dimension n) :=
  ((xs.filter fun e => observation e=o).map fun e => e.last.quantum).sum

def inputBits (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) : Bits :=
  [rawScheduleInputStream A Ω T E Z,n.bits,NativeWord.pauliBits p,
    NativeWord.pauliBits q,NativeWord.basisBits i₀].flatMap Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed

def initial {pc bankCount : ℕ} (P : Program pc bankCount)
    (input : Bits) (n : ℕ) (X : Operator (Dimension n)) : Configuration pc bankCount n :=
  ⟨⟨some P.entry,P.initialLocal,Function.update (fun _ => []) P.input input.reverse⟩,X,.running⟩

/-- The reference is defined by the already fixed concrete reset/mask/decoded
fold/fine instrument branch, not by an external J or arbitrary trial kernel. -/
structure ReferenceLeaf (n : ℕ) where
  quantum : Operator (Dimension n)
  accepted : Bool
  attempts : ℕ
  charge : PublicCharge
  labels : List FineLabel.Outcome

def trialCharge (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (r : ℕ) (κ : LocalResetLeaf n) : PublicCharge :=
  let word := NativeInitialized.emittedSteps A Ω T E Z n p q i₀ r
  let reset := observedLeaf 1 (wireResetProgram (localPhysicalQubits n)) κ
  ⟨NativeInitialized.windowBits A Ω T E Z+1,
    NativeInitialized.forwardCalls word,NativeInitialized.backwardCalls word,
    adjointGateCount word+reset.gates+(localPhysicalInitializationFlips n i₀).length,
    reset.measurements+2⟩

def reference (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ) :
    ℕ → Operator (Dimension n) → List (ReferenceLeaf n)
  | 0,X => [⟨X,false,0,zeroPublic,[]⟩]
  | cap+1,X =>
    let s := NativeInitialized.windowBits A Ω T E Z
    ((Finset.univ : Finset (Reg (s+1))).toList.map fun bits =>
      (List.ofFn fun κ : LocalResetLeaf n =>
        ((Finset.univ : Finset FineLabel.Outcome).toList.map fun z =>
          let r := (rationalWindowRound s bits).val
          let Y := ((1/(2:ℂ)^(s+1)) : ℂ) •
            NativeInitialized.initializedBranch A Ω T E Z n p q i₀ B r κ z X
          let price := trialCharge A Ω T E Z n p q i₀ r κ
          if FineLabel.accept z then [⟨Y,true,1,price,[z]⟩]
          else (reference A Ω T E Z n p q i₀ B cap Y).map fun rest =>
            ⟨rest.quantum,rest.accepted,rest.attempts+1,price.add rest.charge,
              z::rest.labels⟩).flatten).flatten).flatten

def referenceObservation {n : ℕ} (e : ReferenceLeaf n) : Observation :=
  ⟨if e.accepted then .success else .failure,e.attempts,e.charge,e.labels⟩

def referenceOutput {n : ℕ} (xs : List (ReferenceLeaf n)) (o : Observation) :
    Operator (Dimension n) :=
  ((xs.filter fun e => referenceObservation e=o).map ReferenceLeaf.quantum).sum

def expectedClassical {pc bankCount n : ℕ} (xs : List (Execution pc bankCount n)) : ℝ :=
  (xs.map fun e => (Matrix.trace e.last.quantum).re * (e.charge.classical : ℝ)).sum

def physicalMass {pc bankCount n : ℕ} (xs : List (Execution pc bankCount n))
    (s : Stop) : ℝ :=
  ((xs.filter fun e => e.last.stop=s).map fun e => (Matrix.trace e.last.quantum).re).sum

/-- These are semantic checks on actual reached requests, not computations in
step and not assumptions required of the original-input caller. -/
def legalEvents (n : ℕ) (events : List Event) : Prop :=
  ∀ e ∈ events,match e with
    | .known tag args => DescriptorReady n tag args
    | .measure address _ =>
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue address).bits=address ∧
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue address<localPhysicalQubits n
    | _ => True

def requestRecords : List Event → List NativeWord.Opcode
  | [] => []
  | .known tag args::rest =>
      descriptorOpcode tag (argumentValues args)::requestRecords rest
  | .forward::rest => .forward::requestRecords rest
  | .backward::rest => .backward::requestRecords rest
  | _::rest => requestRecords rest

def beforeReadout (events : List Event) : List Event :=
  events.takeWhile fun e => match e with | .note .readoutDone _ => false | _ => true

/-- Every entry is read directly from the actual traced request sequence. It
does not call a decoder to decide which quantum request the machine performs. -/
def wordSegments : List Event → List (Snapshot × List NativeWord.Opcode)
  | [] => []
  | .note .wordReady s::rest =>
      (s,requestRecords (beforeReadout rest))::wordSegments rest
  | _::rest => wordSegments rest

def actualReadouts (events : List Event) : List (List (Bits × Bool)) :=
  match events with
  | [] => []
  | .note .wordReady _::rest => measurementEvents (beforeReadout rest)::actualReadouts rest
  | _::rest => actualReadouts rest

def setupSnapshots (events : List Event) : List Snapshot :=
  events.filterMap fun e => match e with | .note .setupDone s => some s | _ => none

/-- Setup and each native word boundary must be witnessed on the actual trace.
The setup reader removes the signed-natural header and restores canonical bits.
The chronological buffer is consumed directly, never reversed a second time. -/
def paidDataFlow (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (events : List Event) : Prop :=
  let r := (computedRawSchedule A Ω T E Z).value
  (∃ s,setupSnapshots events=[s] ∧ s.window=r.windowBits.bits ∧
    s.retries=r.retryFuel.bits) ∧
  (wordSegments events).length=attempts events ∧
  (∀ bs ∈ actualReadouts events,∃ a b,
    bs=[((FineLabel.labelWire n 0).val.bits,a),((FineLabel.labelWire n 1).val.bits,b)]) ∧
  (∀ pair ∈ wordSegments events,
    let s := pair.1
    let rounds := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue s.rounds
    s.rounds=rounds.bits ∧ rounds<2^r.windowBits ∧
    s.window=r.windowBits.bits ∧ s.retries=r.retryFuel.bits ∧
    s.rawWord=NativeWord.expectedOutput A Ω T E Z n p q i₀ rounds ∧
    pair.2=NativeInitialized.chronologicalRecords n s.rawWord ∧
    s.chronologicalWord=NativeWord.encode n pair.2)

def storedBits {pc bankCount : ℕ} (c : TapeConfig pc bankCount) : ℕ :=
  ∑ i,(c.stk i).length

/-!
Remaining proof boundary, deliberately not hidden by an existential
parse certificate: NativeControllerModel fixes the complete concrete program.
Its paid parser proof must identify each known event's FIVE
ports with the fields of its actually read chronological record, and establish
that those records are the whole-record reversal of that attempt's G107 output.
The same path must contain the G105 setup and physical extraction of fields20/21.
The endpoint below already requires their consequences on ALL original inputs;
it does not take a machine run, width, Plan, round, descriptor, J, or probability
certificate as an external premise. The complete endpoint applies this type
to that fixed program, rather than asserting existence of an arbitrary one.
-/

/-- Whole finite-cap semantic/resource target for a FIXED proposed program P.
No fixed-universal-gate compilation or single raw-TM0 quantum simulation is meant.
The exponent16 is a conservative required cap, not an already proved estimate.
The actual classical counter charges genuine tape sweeps plus explicit unit
native dispatch; it is separate from fair bits, native gates and query counts.
All first-halt outputs, including the final fine failure state, are retained. -/
def CappedControllerSpecification {pc bankCount : ℕ} (P : Program pc bankCount) : Prop :=
  ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n)
      (B : Matrix (Reg n) (Reg n) ℂ),
    B ∈ Matrix.unitaryGroup (Reg n) ℂ →
    regPauliString n p*regPauliString n q=-(regPauliString n q*regPauliString n p) →
    let schedule := (computedRawSchedule A Ω T E Z).value
    let w := schedule.windowBits
    let cap := schedule.retryFuel
    let M := 2^w
    let H := NativeWord.budgetParameter A Ω T E Z n p q i₀ (M-1)+1
    let fuel := C*(cap+1)*H^16
    (∀ X : Operator (Dimension n),
      let xs := run P B fuel (initial P (inputBits A Ω T E Z n p q i₀) n X)
      let ys := reference A Ω T E Z n p q i₀ B cap X
      (∀ o,outputOperator xs o=referenceOutput ys o) ∧
      (∀ e ∈ xs,e.last.stop=.success ∨ e.last.stop=.failure) ∧
      (∀ e ∈ xs,∀ k,e.last.classical.stk k=[]) ∧
      (∀ e ∈ xs,legalEvents n e.events) ∧
      (∀ e ∈ xs,paidDataFlow A Ω T E Z n p q i₀ e.events) ∧
      (∀ e ∈ xs,e.charge.classical≤C*(cap+1)*H^16)) ∧
    (∀ (X : Operator (Dimension n)) (j : ℕ),j≤fuel →
      ∀ e ∈ run P B j (initial P (inputBits A Ω T E Z n p q i₀) n X),
        storedBits e.last.classical≤C*H^16) ∧
    (∀ ρ : Density n,
      let xs := run P B fuel (initial P (inputBits A Ω T E Z n p q i₀) n ρ.val)
      physicalMass xs .success≥1-(Z.value:ℝ) ∧
      expectedClassical xs≤(C*(H^16):ℕ))

end QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController
