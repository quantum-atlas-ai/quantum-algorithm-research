import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSquareNumeratorModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackClockedDyadicModel
set_option backward.isDefEq.respectTransparency false
/-! A complete single rounded-square step on supplied signed source values
and binary precision. The numerator and unary clock tapes start empty.
G69 forms both numerators; G68 generates the clock and divides those SAME tapes.
Two physical drain loops remove the retained numerator intermediates.
No whole-list operation or runtime arithmetic is added to the instruction set. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly

def roundedSquarePC {s : ℕ} (offset : ℕ) (h : offset+s ≤ 955) : Fin s ↪ Fin 955 :=
  ⟨fun i => ⟨offset+i.val, by omega⟩, by
    intro i j hij
    apply Fin.ext
    have hv := congrArg Fin.val hij
    change offset+i.val = offset+j.val at hv
    omega⟩

def roundedNumeratorPorts : Fin 16 ↪ Fin 20 :=
  ⟨![0,1,6,7,8,9,10,11,12,13,14,15,16,17,18,19], by decide⟩
def roundedClockedPorts : Fin 13 ↪ Fin 20 :=
  ⟨![6,7,2,5,3,4,8,9,10,11,12,13,14], by decide⟩

def roundedSquareBlock {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 955) (ports : Fin k ↪ Fin 20)
    (next : Fin 955) (i : Fin s) : BitStackInstruction 955 21 :=
  match P i with
  | .halt => paidJump next
  | instr => mapInstruction (roundedSquarePC offset h) (reservedPorts ports) instr

def binaryRoundedSquareProgram : Fin 955 → BitStackInstruction 955 21 := fun pc =>
  if h : pc.val < 843 then roundedSquareBlock binarySquareNumeratorProgram 0 (by decide)
    roundedNumeratorPorts 843 ⟨pc.val,h⟩
  else if h : pc.val < 952 then roundedSquareBlock binaryClockedDyadicProgram 843 (by decide)
    roundedClockedPorts 952 ⟨pc.val-843,by omega⟩
  else if pc.val = 952 then .pop 6 953 952 952
  else if pc.val = 953 then .pop 7 954 953 953
  else .halt

def binaryRoundedSquareInput (nx ny : Bool) (xs ys ps : List Bool) :
    BitStackConfig 955 21 :=
  ⟨0, ![nx::xs,ny::ys,ps,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩

def binaryRoundedSquareOutput (nx ny : Bool) (xs ys ps : List Bool) (a b : ℤ) :
    BitStackConfig 955 21 :=
  ⟨954, ![nx::xs,ny::ys,ps,decide (a<0)::a.natAbs.bits,decide (b<0)::b.natAbs.bits,
    List.replicate (binaryLSBValue ps) true,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩

/-- Includes numerator arithmetic, precision copying, clock generation,
all transfers and removal of the two intermediate numerator tapes. -/
def binaryRoundedSquareBudget (xs ys ps : List Bool) : ℕ :=
  1024*(xs.length+ys.length+1)^2 + binaryClockBudget ps + 5*ps.length +
    56*(xs.length+ys.length) + 26*binaryLSBValue ps + 113

def BinaryRoundedSquareContract : Prop :=
  ∀ (nx ny : Bool) (xs ys ps : List Bool),
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    let p := binaryLSBValue ps
    let a := (x*x-y*y) / (2 : ℤ)^p
    let b := (x*y+x*y) / (2 : ℤ)^p
    let fuel := binaryRoundedSquareBudget xs ys ps
    let input := binaryRoundedSquareInput nx ny xs ys ps
    let run := bitStackRun binaryRoundedSquareProgram fuel input
    run = binaryRoundedSquareOutput nx ny xs ys ps a b ∧
    run.tapes 0 = nx::xs ∧ run.tapes 1 = ny::ys ∧ run.tapes 2 = ps ∧
    run.tapes 5 = List.replicate p true ∧
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) = (a,b) ∧
    (run.tapes 3).length = 1+a.natAbs.size ∧
    (run.tapes 4).length = 1+b.natAbs.size ∧
    (∀ i : Fin 21, 6 ≤ i.val → run.tapes i = []) ∧
    binaryRoundedSquareProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binaryRoundedSquareProgram (fuel+extra) input =
      binaryRoundedSquareOutput nx ny xs ys ps a b) ∧
    (∀ k : ℕ, (bitStackRun binaryRoundedSquareProgram k input).tapes 20 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binaryRoundedSquareProgram k input) ≤
        xs.length+ys.length+ps.length+2+fuel)

def BinaryRoundedSquareAllIntConsumer : Prop :=
  ∀ (x y : ℤ) (p : ℕ),
    let xs := x.natAbs.bits
    let ys := y.natAbs.bits
    let nx := decide (x<0)
    let ny := decide (y<0)
    let run := bitStackRun binaryRoundedSquareProgram
      (binaryRoundedSquareBudget xs ys p.bits) (binaryRoundedSquareInput nx ny xs ys p.bits)
    run = binaryRoundedSquareOutput nx ny xs ys p.bits
      ((x*x-y*y)/(2 : ℤ)^p) ((x*y+x*y)/(2 : ℤ)^p) ∧
    run.tapes 5 = List.replicate p true ∧
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) =
      ((x*x-y*y)/(2 : ℤ)^p,(x*y+x*y)/(2 : ℤ)^p)

def BinaryRoundedSquarePackage : Prop :=
  BinaryRoundedSquareContract ∧ BinaryRoundedSquareAllIntConsumer
end QuantumAlgorithmResearch.LCHSCommutatorScaling
