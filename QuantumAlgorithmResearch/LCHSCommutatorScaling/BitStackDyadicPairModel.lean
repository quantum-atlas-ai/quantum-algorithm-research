import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDyadicPreserveModel
set_option backward.isDefEq.respectTransparency false
/-! A single finite machine performs two preserved signed dyadic divisions.
Numerator tapes 0/1 and common unary clock 2 are retained literally;
outputs occupy 3/4. Both calls reuse scratch5--9, and outer connector10
is separately charged. Two actual G65 programs are statically embedded.
This is a real sequential program, not a pair of separately initialized runs.
The numerator encodings and one original clock are supplied, not generated. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly

def dyadicPairPC (offset : ℕ) (h : offset+45 ≤ 91) : Fin 45 ↪ Fin 91 :=
  ⟨fun i => ⟨offset+i.val, by omega⟩, by
    intro i j hij
    apply Fin.ext
    have hv := congrArg Fin.val hij
    change offset+i.val = offset+j.val at hv
    omega⟩

def dyadicPairFirstPorts : Fin 8 ↪ Fin 10 := ⟨![0,2,3,5,6,7,8,9], by decide⟩
def dyadicPairSecondPorts : Fin 8 ↪ Fin 10 := ⟨![1,2,4,5,6,7,8,9], by decide⟩

def dyadicPairBlock (offset : ℕ) (h : offset+45 ≤ 91)
    (ports : Fin 8 ↪ Fin 10) (next : Fin 91) (i : Fin 45) :
    BitStackInstruction 91 11 :=
  match binaryPreservedDyadicProgram i with
  | .halt => paidJump next
  | instr => mapInstruction (dyadicPairPC offset h) (reservedPorts ports) instr

/-- Both invocations and outer transitions are part of one executed table. -/
def binaryDyadicPairProgram : Fin 91 → BitStackInstruction 91 11 := fun pc =>
  if h0 : pc.val < 45 then
    dyadicPairBlock 0 (by decide) dyadicPairFirstPorts 45 ⟨pc.val,h0⟩
  else if h1 : pc.val < 90 then
    dyadicPairBlock 45 (by decide) dyadicPairSecondPorts 90 ⟨pc.val-45,by omega⟩
  else .halt

def binaryDyadicPairInput (nx ny : Bool) (xs ys clock : List Bool) :
    BitStackConfig 91 11 :=
  ⟨0, ![nx::xs,ny::ys,clock,[],[],[],[],[],[],[],[]]⟩

def binaryDyadicPairOutput (nx ny : Bool) (xs ys clock : List Bool) (a b : ℤ) :
    BitStackConfig 91 11 :=
  ⟨90, ![nx::xs,ny::ys,clock,decide (a<0)::a.natAbs.bits,
    decide (b<0)::b.natAbs.bits,[],[],[],[],[],[]]⟩

/-- Both actual preservation calls and two outer paid continuations. -/
def binaryDyadicPairBudget (xs ys clock : List Bool) : ℕ :=
  13*(xs.length+ys.length+2*clock.length)+74

def BinaryDyadicPairContract : Prop :=
  ∀ (nx ny : Bool) (xs ys clock : List Bool),
    let a := binarySignedValue nx xs / (2 : ℤ)^clock.length
    let b := binarySignedValue ny ys / (2 : ℤ)^clock.length
    let fuel := binaryDyadicPairBudget xs ys clock
    let input := binaryDyadicPairInput nx ny xs ys clock
    let run := bitStackRun binaryDyadicPairProgram fuel input
    run = binaryDyadicPairOutput nx ny xs ys clock a b ∧
    run.tapes 0 = nx::xs ∧ run.tapes 1 = ny::ys ∧ run.tapes 2 = clock ∧
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) = (a,b) ∧
    (run.tapes 3).length = 1+a.natAbs.size ∧
    (run.tapes 4).length = 1+b.natAbs.size ∧
    (∀ i : Fin 11, 5 ≤ i.val → run.tapes i = []) ∧
    binaryDyadicPairProgram run.pc = .halt ∧
    (∀ extra : ℕ,
      bitStackRun binaryDyadicPairProgram (fuel+extra) input =
        binaryDyadicPairOutput nx ny xs ys clock a b) ∧
    (∀ k : ℕ, (bitStackRun binaryDyadicPairProgram k input).tapes 10 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binaryDyadicPairProgram k input) ≤
        xs.length+ys.length+clock.length+2+fuel)

def BinaryDyadicPairAllIntConsumer : Prop :=
  ∀ (x y : ℤ) (clock : List Bool),
    let xs := x.natAbs.bits
    let ys := y.natAbs.bits
    let nx := decide (x<0)
    let ny := decide (y<0)
    let run := bitStackRun binaryDyadicPairProgram
      (binaryDyadicPairBudget xs ys clock) (binaryDyadicPairInput nx ny xs ys clock)
    run = binaryDyadicPairOutput nx ny xs ys clock
      (x / (2 : ℤ)^clock.length) (y / (2 : ℤ)^clock.length) ∧
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) =
      (x / (2 : ℤ)^clock.length,y / (2 : ℤ)^clock.length)

def BinaryDyadicPairPackage : Prop :=
  BinaryDyadicPairContract ∧ BinaryDyadicPairAllIntConsumer
end QuantumAlgorithmResearch.LCHSCommutatorScaling
