import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackPreparedWordModel
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA

/-! One fixed source-stack program pays original schedule
production, the complete loader, and the existing G96 data kernel. All helper
parameters below describe expected configurations; none is a runtime input.
No quantum byte stream, metadata loader or controller is asserted here. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWord
open BitStackMacro BitStackComposition RawScheduleProducer
open Matrix

/-- The existing 96-stack kernel occupies fresh physical registers32..127. -/
def backendPorts : Fin 96 ↪ Register :=
  ⟨fun i => ⟨32+i.val,by omega⟩,
   by intro i j h; apply Fin.ext; have hv := congrArg Fin.val h
      change 32+i.val=32+j.val at hv
      omega⟩

/-- This flat list has eleven COPYs, four header DROPs and two false PUSHes.
The final skip introduced by seqs is paid as well. -/
def loader : Command := seqs
  [copy (reg 10) (reg 32),
   copy (reg 11) (reg 33),dropHead (reg 33),
   copy (reg 18) (reg 34),dropHead (reg 34),
   copy (reg 17) (reg 35),dropHead (reg 35),
   copy (reg 22) (reg 68),
   copy (reg 23) (reg 69),pushBit (reg 69) false,
   copy (reg 24) (reg 70),
   copy (reg 25) (reg 71),pushBit (reg 71) false,
   copy (reg 8) (reg 72),
   copy (reg 9) (reg 73),
   copy (reg 19) (reg 75),dropHead (reg 75)]

def kernel : Command :=
  .atom (globalAtom binaryPreparedWordProgram 0 backendPorts)

/-- One global assembly, fixed before every original runtime input. -/
def commands : Command := .seq fullCommands (.seq loader kernel)
def compiled : Compiled 190 := compile commands
def program : Fin compiled.states → BitStackInstruction compiled.states 191 :=
  compiled.program

abbrev Frame := Register → List Bool

def sourceFrame (A Ω T E Z : BinaryRationalInput) : Frame :=
  Function.update (fun _ => []) (reg 184)
    (rawScheduleInputStream A Ω T E Z).reverse

def primaryFrame (A Ω T E Z : BinaryRationalInput) (r : RawGeneratedSchedule) : Frame :=
  fun i => outputTapes A Ω T E Z r i.castSucc

/-- Proof-only descriptors of the original, already specified G96 boundary. -/
structure Parameters where
  negative : Bool
  numerator : List Bool
  denominator : List Bool
  precision : List Bool
  scale : List Bool
  prepare : List Bool
  signs : Fin 6 → Bool
  magnitudes : Fin 6 → List Bool

def parameters (A Ω T E Z : BinaryRationalInput) : Parameters :=
  let r := (computedRawSchedule A Ω T E Z).value
  let v := rawScheduleCoefficientFields A Ω r
  ⟨decide (r.phaseArgument.num<0),r.phaseArgument.num.natAbs.bits,
   r.phaseArgument.den.natAbs.bits,r.phasePrecision.bits,r.phaseScale.bits,
   r.prepareBits.bits,(fun i => decide (v i<0)),(fun i => (v i).natAbs.bits)⟩

def referenceInput (A Ω T E Z : BinaryRationalInput) : BitStackConfig 7489 96 :=
  let p := parameters A Ω T E Z
  binaryPreparedWordInput p.negative p.numerator p.denominator p.precision
    p.scale p.prepare p.signs p.magnitudes

def referenceOutput (A Ω T E Z : BinaryRationalInput) : BitStackConfig 7489 96 :=
  let p := parameters A Ω T E Z
  binaryPreparedWordOutput p.negative p.numerator p.denominator p.precision
    p.scale p.prepare p.signs p.magnitudes

def backendBudget (A Ω T E Z : BinaryRationalInput) : ℕ :=
  let p := parameters A Ω T E Z
  binaryPreparedWordBudget p.negative p.numerator p.denominator p.precision
    p.scale p.prepare p.signs p.magnitudes

def backendEnvelope (A Ω T E Z : BinaryRationalInput) : ℕ :=
  let p := parameters A Ω T E Z
  phaseWeightPrepareSourceBudget p.numerator p.denominator p.precision
    p.scale p.prepare p.magnitudes+15

def loaderBudget (f : Frame) : ℕ :=
  5*(([10,11,18,17,22,23,24,25,8,9,19] : List ℕ).map
    (fun i => (f (reg i)).length)).sum+46

/-- Proof-only exact accounting of the two sequence constructors. The extra
one is the actual atom continuation after the G96 local halt. -/
def sourceBudget (producerBudget : ℕ) (A Ω T E Z : BinaryRationalInput) : ℕ :=
  producerBudget+
    (loaderBudget (primaryFrame A Ω T E Z (computedRawSchedule A Ω T E Z).value)+
      (backendBudget A Ω T E Z+1))

def finalFrame (A Ω T E Z : BinaryRationalInput) : Frame :=
  framedTapes backendPorts (referenceOutput A Ω T E Z).tapes
    (primaryFrame A Ω T E Z (computedRawSchedule A Ω T E Z).value)

def initial (A Ω T E Z : BinaryRationalInput) :
    BitStackConfig compiled.states 191 :=
  ⟨compiled.entry,Fin.snoc (sourceFrame A Ω T E Z) []⟩

def final (A Ω T E Z : BinaryRationalInput) :
    BitStackConfig compiled.states 191 :=
  ⟨compiled.exit,Fin.snoc (finalFrame A Ω T E Z) []⟩

/-- Output projection: the local pc is the existing G96 final pc. -/
def backendView (x : BitStackConfig compiled.states 191) : BitStackConfig 7489 96 :=
  ⟨7488,fun i => x.tapes (backendPorts i).castSucc⟩

def retainedPort (i : Fin 32) : Fin 191 := ⟨i.val,by omega⟩

/-- The original five rationals are the only runtime data. Pauli labels,
basis and amplification rounds below remain arguments of a semantic readout,
with no assertion that their encodings or a gate stream have been produced. -/
def RawSchedulePreparedWordSpecification : Prop :=
  ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    let r := (computedRawSchedule A Ω T E Z).value
    let L := A.bits+Ω.bits+T.bits+E.bits+Z.bits
    let W := L+r.frequencyBits+1
    let fuel := C*W^5
    let first := initial A Ω T E Z
    let run := bitStackRun program fuel first
    let view := backendView run
    run=final A Ω T E Z ∧
    view=referenceOutput A Ω T E Z ∧
    (∀ i : Fin 32,run.tapes (retainedPort i)=
      outputTapes A Ω T E Z r (retainedPort i)) ∧
    (∀ i : Fin 191, 128 ≤ i.val → run.tapes i=[]) ∧
    program run.pc=.halt ∧
    (∀ extra,bitStackRun program (fuel+extra) first=run) ∧
    (∀ j,(bitStackRun program j first).tapes 190=[]) ∧
    (∀ j,j≤fuel → bitStackStoredBits (bitStackRun program j first)≤2*L+10+fuel) ∧
    preparedWordDataView view=(
      let p := parameters A Ω T E Z
      binaryPhaseWeightPrepareOutput p.negative p.numerator p.denominator
        p.precision p.scale p.prepare p.signs p.magnitudes) ∧
    preparedWordSelectView view=(
      let p := parameters A Ω T E Z
      binarySelectPhaseOutput (phaseWeightCoefficients p.negative p.numerator
        p.denominator p.precision p.scale p.signs p.magnitudes)) ∧
    let c := rationalGeneratedCoefficients A.value Ω.value T.value E.value
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ),
      let actual := preparedPhysicalAAWord n p q view i₀ rounds
      let plain := localPhysicalAAWord n p q c.1 c.2.1 c.2.2 r.prepareBits i₀ rounds
      actual=plain ∧
      adjointQueryCount actual=2*rounds+1 ∧
      adjointGateCount actual=(2*rounds+1)*(2*n+5)+rounds*
        ((localSourceSteps (2+n) (localDataJoin n (explicitThreeLabelCode none,i₀))).length+1) ∧
      (∀ (O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
        (ψ : Qatlib.Foundations.PureStateMath.QState (LocalPhysicalRegister n)),
        evaluate O actual *ᵥ ψ=evaluate O plain *ᵥ ψ)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWord
