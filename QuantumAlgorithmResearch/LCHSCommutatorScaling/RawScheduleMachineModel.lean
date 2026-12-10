import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackTM2Model
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerModel
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Complete original-input schedule production on TM2 and a fixed raw binary
TM0, with actual accumulated/maximal sweep costs and clean physical output.
These specifications retain all 22 original unreduced payload fields. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleMachine
open Turing

open RawScheduleProducer

abbrev Control := BitStackTM2.Label rawScheduleSerializedCompiled.states
abbrev Local := BitStackTM2.Local
abbrev StackConfig := TM2.Cfg (fun _ : Fin 191 => Bool) Control Local

/-- One fixed, finite TM2 table constructed solely from the frozen program. -/
def rawScheduleTM2 : Control → TM2.Stmt (fun _ : Fin 191 => Bool) Control Local :=
  BitStackTM2.program rawScheduleSerializedProgram rawScheduleSerializedCompiled.entry

def initial (A Ω T E Z : BinaryRationalInput) : StackConfig :=
  TM2.init (184 : Fin 191) (rawScheduleInputStream A Ω T E Z).reverse

def final (r : RawGeneratedSchedule) (v : Local) : StackConfig :=
  ⟨none,v,Function.update (fun _ => []) (185 : Fin 191) (rawScheduleOutputStream r).reverse⟩

/-- All original physical inputs and all 22 exact unreduced output fields.
The boot/default connection and first-stop clock are proof obligations here.
No runtime schedule, decoded rational, trace, fuel, or width certificate is an
input. T is unrestricted, including zero and negative time. -/
def RawScheduleTM2Specification : Prop :=
  ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    let r := (computedRawSchedule A Ω T E Z).value
    let L := A.bits+Ω.bits+T.bits+E.bits+Z.bits
    let W := L+r.frequencyBits+1
    ∃ (steps : ℕ) (v : Local),
      0<steps ∧ steps≤C*W^3 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun rawScheduleTM2 steps (initial A Ω T E Z)=some (final r v) ∧
      TM2.step rawScheduleTM2 (final r v)=none ∧
      (∀ j<steps,∃ c : StackConfig,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun rawScheduleTM2 j (initial A Ω T E Z)=some c ∧ c.l≠none) ∧
      (∀ extra,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun rawScheduleTM2 (steps+1+extra) (initial A Ω T E Z)=none) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock rawScheduleTM2 steps (initial A Ω T E Z)≤C*W^6 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock rawScheduleTM2 steps (initial A Ω T E Z)≤C*W^3 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight rawScheduleTM2 steps (initial A Ω T E Z)≤C*W^3

/-- The finite raw machine and both constants precede every original input.
Runs includes actual halt, zero final head position, exact right tape, blank
left tape, and visited-coordinate bounds. No quantum word is claimed. -/
def RawScheduleRawTM0Specification : Prop :=
  ∃ (q : ℕ) (N : TM0.Machine (Option Bool) (Fin (q+1))) (Ctime Cspace : ℕ),
    0<Ctime ∧ 0<Cspace ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    let r := (computedRawSchedule A Ω T E Z).value
    let L := A.bits+Ω.bits+T.bits+E.bits+Z.bits
    let W := L+r.frequencyBits+1
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Runs N (rawScheduleInputStream A Ω T E Z) (rawScheduleOutputStream r)
      (Ctime*W^6) (Cspace*W^3)

def RawScheduleMachinePackage : Prop :=
  BitStackTM2.AdapterSpecification ∧ RawScheduleTM2Specification ∧ RawScheduleRawTM0Specification

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleMachine
