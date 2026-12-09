import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSquareWritebackModel
import QuantumAlgorithmResearch.DenseHistory.IntegerRoundedPhase
set_option backward.isDefEq.respectTransparency false
/-! One finite program generates its loop clock from a supplied binary count
and repeatedly executes the same in-place square. Iteration and cost recursion
below are mathematical specifications, never whole-list runtime instructions.
The initial binary precision/count are supplied; their parameter production
and the initial Horner division remain separate. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open QuantumAlgorithmResearch.DenseHistory

def squareLoopPC {s : ℕ} (offset : ℕ) (h : offset+s ≤ 990) : Fin s ↪ Fin 990 :=
  ⟨fun i => ⟨offset+i.val,by omega⟩,by
    intro i j h
    apply Fin.ext
    have hv := congrArg (fun a : Fin 990 => a.val) h
    change offset+i.val = offset+j.val at hv
    omega⟩

def squareLoopCopyPorts : Fin 3 ↪ Fin 25 := ⟨![3,5,6],by decide⟩
def squareLoopClockPorts : Fin 3 ↪ Fin 25 := ⟨![5,4,6],by decide⟩
def squareLoopBodyPorts : Fin 22 ↪ Fin 25 :=
  ⟨![0,1,2,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24],by decide⟩

def squareLoopBlock {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 990) (ports : Fin k ↪ Fin 25)
    (next : Fin 990) (i : Fin s) : BitStackInstruction 990 26 :=
  match P i with
  | .halt => paidJump next
  | instr => mapInstruction (squareLoopPC offset h) (reservedPorts ports) instr

def binarySquareLoopProgram : Fin 990 → BitStackInstruction 990 26 := fun pc =>
  if h : pc.val < 9 then
    squareLoopBlock binaryCopyProgram 0 (by decide) squareLoopCopyPorts 9 ⟨pc.val,h⟩
  else if h : pc.val < 17 then
    squareLoopBlock binaryClockProgram 9 (by decide) squareLoopClockPorts 17 ⟨pc.val-9,by omega⟩
  else if pc.val = 17 then .pop 4 989 18 18
  else if h : pc.val < 989 then
    squareLoopBlock binarySquareWritebackProgram 18 (by decide) squareLoopBodyPorts 17
      ⟨pc.val-18,by omega⟩
  else .halt

/-- Canonical signed tapes are a specification of physical outputs. -/
def squareLoopEncode (z : ℤ × ℤ) : List Bool × List Bool :=
  (decide (z.1<0)::z.1.natAbs.bits,decide (z.2<0)::z.2.natAbs.bits)

def squareLoopNext (ps : List Bool) (t : List Bool × List Bool) : List Bool × List Bool :=
  squareLoopEncode (integerDyadicSquare (2^(binaryLSBValue ps))
    (binarySignedTapeValue t.1,binarySignedTapeValue t.2))

/-- This finite iterate specifies final tapes; it is not a machine operation. -/
def squareLoopTapes (ps : List Bool) (t : List Bool × List Bool) (n : ℕ) :
    List Bool × List Bool := (squareLoopNext ps)^[n] t

/-- Counts each test pop and paid return, using the actual intermediate values.
Zero rounds still execute the final empty-clock test. -/
def squareLoopWork (ps : List Bool) (t : List Bool × List Bool) : ℕ → ℕ
  | 0 => 1
  | n+1 => binarySquareWritebackBudget t.1.tail t.2.tail ps + 2 +
      squareLoopWork ps (squareLoopNext ps t) n

def binarySquareLoopBudget (nx ny : Bool) (xs ys ps ks : List Bool) : ℕ :=
  5*ks.length + binaryClockBudget ks + 4 +
    squareLoopWork ps (nx::xs,ny::ys) (binaryLSBValue ks)

def binarySquareLoopInput (nx ny : Bool) (xs ys ps ks : List Bool) :
    BitStackConfig 990 26 :=
  ⟨0, ![nx::xs,ny::ys,ps,ks,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩

def binarySquareLoopOutput (ps ks : List Bool) (t : List Bool × List Bool) :
    BitStackConfig 990 26 :=
  ⟨989, ![t.1,t.2,ps,ks,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩

def BinarySquareLoopContract : Prop :=
  ∀ (nx ny : Bool) (xs ys ps ks : List Bool),
    let n := binaryLSBValue ks
    let p := binaryLSBValue ps
    let t := squareLoopTapes ps (nx::xs,ny::ys) n
    let z := integerDyadicSquares (2^p) (binarySignedValue nx xs,binarySignedValue ny ys) n
    let fuel := binarySquareLoopBudget nx ny xs ys ps ks
    let input := binarySquareLoopInput nx ny xs ys ps ks
    let run := bitStackRun binarySquareLoopProgram fuel input
    run = binarySquareLoopOutput ps ks t ∧
    (binarySignedTapeValue (run.tapes 0),binarySignedTapeValue (run.tapes 1)) = z ∧
    run.tapes 2 = ps ∧ run.tapes 3 = ks ∧
    (n = 0 → run.tapes 0 = nx::xs ∧ run.tapes 1 = ny::ys) ∧
    (0 < n → (run.tapes 0,run.tapes 1) = squareLoopEncode z) ∧
    (∀ i : Fin 26, 4 ≤ i.val → run.tapes i = []) ∧
    binarySquareLoopProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binarySquareLoopProgram (fuel+extra) input =
      binarySquareLoopOutput ps ks t) ∧
    (∀ k : ℕ, (bitStackRun binarySquareLoopProgram k input).tapes 25 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binarySquareLoopProgram k input) ≤
        xs.length+ys.length+ps.length+ks.length+2+fuel)

def BinarySquareLoopAllIntConsumer : Prop :=
  ∀ (x y : ℤ) (p n : ℕ),
    let nx := decide (x<0)
    let ny := decide (y<0)
    let xs := x.natAbs.bits
    let ys := y.natAbs.bits
    let z := integerDyadicSquares (2^p) (x,y) n
    let run := bitStackRun binarySquareLoopProgram
      (binarySquareLoopBudget nx ny xs ys p.bits n.bits)
      (binarySquareLoopInput nx ny xs ys p.bits n.bits)
    run = binarySquareLoopOutput p.bits n.bits (squareLoopEncode z) ∧
    (binarySignedTapeValue (run.tapes 0),binarySignedTapeValue (run.tapes 1)) = z

def BinarySquareLoopPackage : Prop := BinarySquareLoopContract ∧ BinarySquareLoopAllIntConsumer
end QuantumAlgorithmResearch.LCHSCommutatorScaling
