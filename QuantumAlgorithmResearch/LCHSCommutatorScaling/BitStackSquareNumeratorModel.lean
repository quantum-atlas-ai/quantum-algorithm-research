import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSignedMulModel
set_option backward.isDefEq.respectTransparency false
/-! Actual formation of the two signed numerators of a complex square.
Sources 0/1 are preserved literally; outputs 2/3 are x*x-y*y and x*y+x*y.
Seven physical COPY calls, three signed MULs and two signed ADD/SUBs share
work ports 4--14. Port 15 is a distinct paid outer connector. All arithmetic
below describes the specification, not a runtime integer instruction. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly

def squareNumeratorPC {s : ℕ} (offset : ℕ) (h : offset+s ≤ 843) : Fin s ↪ Fin 843 :=
  ⟨fun i => ⟨offset+i.val, by omega⟩, by
    intro i j hij
    apply Fin.ext
    have hv := congrArg Fin.val hij
    change offset+i.val = offset+j.val at hv
    omega⟩

def squareCopyXL : Fin 3 ↪ Fin 15 := ⟨![0,4,6], by decide⟩
def squareCopyXR : Fin 3 ↪ Fin 15 := ⟨![0,5,6], by decide⟩
def squareCopyYL : Fin 3 ↪ Fin 15 := ⟨![1,4,6], by decide⟩
def squareCopyYR : Fin 3 ↪ Fin 15 := ⟨![1,5,6], by decide⟩
def squareCopyProduct : Fin 3 ↪ Fin 15 := ⟨![9,4,6], by decide⟩
def squareMulXX : Fin 9 ↪ Fin 15 := ⟨![4,5,6,7,10,11,12,13,14], by decide⟩
def squareMulYY : Fin 9 ↪ Fin 15 := ⟨![4,5,6,8,10,11,12,13,14], by decide⟩
def squareMulXY : Fin 9 ↪ Fin 15 := ⟨![4,5,6,9,10,11,12,13,14], by decide⟩
def squareSubPorts : Fin 8 ↪ Fin 15 := ⟨![7,8,6,4,5,2,10,14], by decide⟩
def squareAddPorts : Fin 8 ↪ Fin 15 := ⟨![9,4,6,5,7,3,10,14], by decide⟩

def squareNumeratorBlock {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 843) (ports : Fin k ↪ Fin 15)
    (next : Fin 843) (i : Fin s) : BitStackInstruction 843 16 :=
  match P i with
  | .halt => paidJump next
  | instr => mapInstruction (squareNumeratorPC offset h) (reservedPorts ports) instr

/-- The subtract entry is local state 1, hence the transition to 415. -/
def binarySquareNumeratorProgram : Fin 843 → BitStackInstruction 843 16 := fun pc =>
  if h : pc.val < 9 then squareNumeratorBlock binaryCopyProgram 0 (by decide)
    squareCopyXL 9 ⟨pc.val,h⟩
  else if h : pc.val < 18 then squareNumeratorBlock binaryCopyProgram 9 (by decide)
    squareCopyXR 18 ⟨pc.val-9,by omega⟩
  else if h : pc.val < 207 then squareNumeratorBlock binarySignedMulProgram 18 (by decide)
    squareMulXX 207 ⟨pc.val-18,by omega⟩
  else if h : pc.val < 216 then squareNumeratorBlock binaryCopyProgram 207 (by decide)
    squareCopyYL 216 ⟨pc.val-207,by omega⟩
  else if h : pc.val < 225 then squareNumeratorBlock binaryCopyProgram 216 (by decide)
    squareCopyYR 225 ⟨pc.val-216,by omega⟩
  else if h : pc.val < 414 then squareNumeratorBlock binarySignedMulProgram 225 (by decide)
    squareMulYY 415 ⟨pc.val-225,by omega⟩
  else if h : pc.val < 520 then squareNumeratorBlock binarySignedArithmeticProgram 414 (by decide)
    squareSubPorts 520 ⟨pc.val-414,by omega⟩
  else if h : pc.val < 529 then squareNumeratorBlock binaryCopyProgram 520 (by decide)
    squareCopyXL 529 ⟨pc.val-520,by omega⟩
  else if h : pc.val < 538 then squareNumeratorBlock binaryCopyProgram 529 (by decide)
    squareCopyYR 538 ⟨pc.val-529,by omega⟩
  else if h : pc.val < 727 then squareNumeratorBlock binarySignedMulProgram 538 (by decide)
    squareMulXY 727 ⟨pc.val-538,by omega⟩
  else if h : pc.val < 736 then squareNumeratorBlock binaryCopyProgram 727 (by decide)
    squareCopyProduct 736 ⟨pc.val-727,by omega⟩
  else if h : pc.val < 842 then squareNumeratorBlock binarySignedArithmeticProgram 736 (by decide)
    squareAddPorts 842 ⟨pc.val-736,by omega⟩
  else .halt

def binarySquareNumeratorInput (nx ny : Bool) (xs ys : List Bool) : BitStackConfig 843 16 :=
  ⟨0, ![nx::xs,ny::ys,[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩

def binarySquareNumeratorOutput (nx ny : Bool) (xs ys : List Bool) (a b : ℤ) :
    BitStackConfig 843 16 :=
  ⟨842, ![nx::xs,ny::ys,decide (a<0)::a.natAbs.bits,decide (b<0)::b.natAbs.bits,
    [],[],[],[],[],[],[],[],[],[],[],[]]⟩

/-- Quadratic primitive cost includes all copies and all twelve outer exits. -/
def binarySquareNumeratorBudget (xs ys : List Bool) : ℕ :=
  1024*(xs.length+ys.length+1)^2

def BinarySquareNumeratorContract : Prop :=
  ∀ (nx ny : Bool) (xs ys : List Bool),
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    let a := x*x-y*y
    let b := x*y+x*y
    let fuel := binarySquareNumeratorBudget xs ys
    let input := binarySquareNumeratorInput nx ny xs ys
    let run := bitStackRun binarySquareNumeratorProgram fuel input
    run = binarySquareNumeratorOutput nx ny xs ys a b ∧
    run.tapes 0 = nx::xs ∧ run.tapes 1 = ny::ys ∧
    (binarySignedTapeValue (run.tapes 2),binarySignedTapeValue (run.tapes 3)) = (a,b) ∧
    (run.tapes 2).length = 1+a.natAbs.size ∧
    (run.tapes 3).length = 1+b.natAbs.size ∧
    (∀ i : Fin 16, 4 ≤ i.val → run.tapes i = []) ∧
    binarySquareNumeratorProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binarySquareNumeratorProgram (fuel+extra) input =
      binarySquareNumeratorOutput nx ny xs ys a b) ∧
    (∀ k : ℕ, (bitStackRun binarySquareNumeratorProgram k input).tapes 15 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binarySquareNumeratorProgram k input) ≤
        xs.length+ys.length+2+fuel)

def BinarySquareNumeratorAllIntConsumer : Prop :=
  ∀ x y : ℤ,
    let xs := x.natAbs.bits
    let ys := y.natAbs.bits
    let nx := decide (x<0)
    let ny := decide (y<0)
    let run := bitStackRun binarySquareNumeratorProgram
      (binarySquareNumeratorBudget xs ys) (binarySquareNumeratorInput nx ny xs ys)
    run = binarySquareNumeratorOutput nx ny xs ys (x*x-y*y) (x*y+x*y) ∧
    (binarySignedTapeValue (run.tapes 2),binarySignedTapeValue (run.tapes 3)) =
      (x*x-y*y,x*y+x*y)

def BinarySquareNumeratorPackage : Prop :=
  BinarySquareNumeratorContract ∧ BinarySquareNumeratorAllIntConsumer
end QuantumAlgorithmResearch.LCHSCommutatorScaling
