import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDyadicModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssemblyModel
set_option backward.isDefEq.respectTransparency false
/-! Paid preservation wrapper for signed dyadic floor.
Two real copy programs copy the signed numerator and the supplied unary clock.
The same G64 program consumes those copies. Only the final state halts;
each component exit is replaced by one paid pop of fresh stack 7.
Ports 0/1 retain the original input tapes, port 2 is canonical output,
ports 3/4 are operand copies, 5/6 scratch, and 7 the empty connector.
No runtime whole-stack copy, permutation, arithmetic or clock production exists. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly

/-- Static finite-control addressing, not a runtime arithmetic operation. -/
def dyadicPreservePC {s : ℕ} (offset : ℕ) (h : offset+s ≤ 45) : Fin s ↪ Fin 45 :=
  ⟨fun i => ⟨offset+i.val, by omega⟩, by
    intro i j hij
    apply Fin.ext
    have hv := congrArg Fin.val hij
    change offset+i.val = offset+j.val at hv
    omega⟩

def dyadicPreserveCopyInputPorts : Fin 3 ↪ Fin 7 := ⟨![0,3,5], by decide⟩
def dyadicPreserveCopyClockPorts : Fin 3 ↪ Fin 7 := ⟨![1,4,5], by decide⟩
def dyadicPreserveFloorPorts : Fin 5 ↪ Fin 7 := ⟨![3,4,5,2,6], by decide⟩

def dyadicPreserveBlock {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 45) (ports : Fin k ↪ Fin 7)
    (next : Fin 45) (i : Fin s) : BitStackInstruction 45 8 :=
  match P i with
  | .halt => paidJump next
  | instr => mapInstruction (dyadicPreservePC offset h) (reservedPorts ports) instr

/-- COPY signed input; COPY clock; FLOOR on the copies; halt. -/
def binaryPreservedDyadicProgram : Fin 45 → BitStackInstruction 45 8 := fun pc =>
  if h0 : pc.val < 9 then
    dyadicPreserveBlock binaryCopyProgram 0 (by decide)
      dyadicPreserveCopyInputPorts 9 ⟨pc.val, h0⟩
  else if h1 : pc.val < 18 then
    dyadicPreserveBlock binaryCopyProgram 9 (by decide)
      dyadicPreserveCopyClockPorts 18 ⟨pc.val-9, by omega⟩
  else if h2 : pc.val < 44 then
    dyadicPreserveBlock binarySignedDyadicProgram 18 (by decide)
      dyadicPreserveFloorPorts 44 ⟨pc.val-18, by omega⟩
  else .halt

def binaryPreservedDyadicInput (neg : Bool) (xs clock : List Bool) :
    BitStackConfig 45 8 := ⟨0, ![neg::xs,clock,[],[],[],[],[],[]]⟩

/-- Specification only; both input tapes are restored by actual copying. -/
def binaryPreservedDyadicOutput (neg : Bool) (xs clock : List Bool) (z : ℤ) :
    BitStackConfig 45 8 :=
  ⟨44, ![neg::xs,clock,decide (z<0)::z.natAbs.bits,[],[],[],[],[]]⟩

/-- Includes physical copy of the sign, both input tapes, and three exits. -/
def binaryPreservedDyadicBudget (xs clock : List Bool) : ℕ :=
  13*(xs.length+clock.length)+36

/-- Full preservation and actual execution; supplied clocks may contain any digits. -/
def BinaryPreservedDyadicContract : Prop :=
  ∀ (neg : Bool) (xs clock : List Bool),
    let z := binarySignedValue neg xs / (2 : ℤ)^clock.length
    let fuel := binaryPreservedDyadicBudget xs clock
    let input := binaryPreservedDyadicInput neg xs clock
    let run := bitStackRun binaryPreservedDyadicProgram fuel input
    run = binaryPreservedDyadicOutput neg xs clock z ∧
    run.tapes 0 = neg::xs ∧ run.tapes 1 = clock ∧
    binarySignedTapeValue (run.tapes 2) = z ∧
    (run.tapes 2).length = 1+z.natAbs.size ∧
    (run.tapes 2).headD false = decide (z<0) ∧
    (∀ i : Fin 8, i ≠ 0 → i ≠ 1 → i ≠ 2 → run.tapes i = []) ∧
    binaryPreservedDyadicProgram run.pc = .halt ∧
    (∀ extra : ℕ,
      bitStackRun binaryPreservedDyadicProgram (fuel+extra) input =
        binaryPreservedDyadicOutput neg xs clock z) ∧
    (∀ k : ℕ, (bitStackRun binaryPreservedDyadicProgram k input).tapes 7 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binaryPreservedDyadicProgram k input) ≤
        xs.length+clock.length+1+fuel)

/-- All integer encodings are supplied inputs, not free conversion instructions. -/
def BinaryPreservedDyadicAllIntConsumer : Prop :=
  ∀ (x : ℤ) (clock : List Bool),
    let xs := x.natAbs.bits
    let neg := decide (x<0)
    let run := bitStackRun binaryPreservedDyadicProgram
      (binaryPreservedDyadicBudget xs clock) (binaryPreservedDyadicInput neg xs clock)
    run = binaryPreservedDyadicOutput neg xs clock (x / (2 : ℤ)^clock.length) ∧
    binarySignedTapeValue (run.tapes 2) = x / (2 : ℤ)^clock.length

def BinaryPreservedDyadicPackage : Prop :=
  BinaryPreservedDyadicContract ∧ BinaryPreservedDyadicAllIntConsumer
end QuantumAlgorithmResearch.LCHSCommutatorScaling
