import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRoundedSquareModel
set_option backward.isDefEq.respectTransparency false
/-! A reusable in-place rounded-square step. G70 computes on the original
sources. Physical drains remove the old sources and generated clock, and
four reversal loops move both signed results back without reversing bit order.
Only binary precision survives unchanged; all temporary tapes end empty. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly

def squareWritebackPC : Fin 955 ↪ Fin 971 :=
  ⟨fun i => ⟨i.val, by omega⟩, by
    intro i j h
    apply Fin.ext
    have hv := congrArg (fun a : Fin 971 => a.val) h
    exact hv⟩

def squareWritebackPorts : Fin 21 ↪ Fin 21 := Function.Embedding.refl _

def squareWritebackController : Fin 16 → BitStackInstruction 971 22 :=
  ![.pop 0 956 955 955,
    .pop 1 957 956 956,
    .pop 5 958 957 957,
    .pop 3 961 959 960,
    .push 6 false 958,
    .push 6 true 958,
    .pop 6 964 962 963,
    .push 0 false 961,
    .push 0 true 961,
    .pop 4 967 965 966,
    .push 6 false 964,
    .push 6 true 964,
    .pop 6 970 968 969,
    .push 1 false 967,
    .push 1 true 967,
    .halt]

def binarySquareWritebackProgram : Fin 971 → BitStackInstruction 971 22 := fun pc =>
  if h : pc.val < 955 then
    match binaryRoundedSquareProgram ⟨pc.val,h⟩ with
    | .halt => paidJump 955
    | instr => mapInstruction squareWritebackPC (reservedPorts squareWritebackPorts) instr
  else squareWritebackController ⟨pc.val-955,by omega⟩

def binarySquareWritebackInput (nx ny : Bool) (xs ys ps : List Bool) :
    BitStackConfig 971 22 :=
  ⟨0, Fin.snoc (binaryRoundedSquareInput nx ny xs ys ps).tapes []⟩

def binarySquareWritebackOutput (ps : List Bool) (a b : ℤ) :
    BitStackConfig 971 22 :=
  ⟨970, ![decide (a<0)::a.natAbs.bits,decide (b<0)::b.natAbs.bits,ps,
    [],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩

/-- Includes the extra G70 exit, deletion of both old sources and the clock,
and four actual reversal loops; no free state reset or whole-list movement. -/
def binarySquareWritebackBudget (xs ys ps : List Bool) : ℕ :=
  binaryRoundedSquareBudget xs ys ps + 20*(xs.length+ys.length) +
    binaryLSBValue ps + 32

def BinarySquareWritebackContract : Prop :=
  ∀ (nx ny : Bool) (xs ys ps : List Bool),
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    let p := binaryLSBValue ps
    let a := (x*x-y*y)/(2 : ℤ)^p
    let b := (x*y+x*y)/(2 : ℤ)^p
    let fuel := binarySquareWritebackBudget xs ys ps
    let input := binarySquareWritebackInput nx ny xs ys ps
    let run := bitStackRun binarySquareWritebackProgram fuel input
    run = binarySquareWritebackOutput ps a b ∧
    (binarySignedTapeValue (run.tapes 0),binarySignedTapeValue (run.tapes 1)) = (a,b) ∧
    run.tapes 2 = ps ∧
    (run.tapes 0).length = 1+a.natAbs.size ∧
    (run.tapes 1).length = 1+b.natAbs.size ∧
    (∀ i : Fin 22, 3 ≤ i.val → run.tapes i = []) ∧
    binarySquareWritebackProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binarySquareWritebackProgram (fuel+extra) input =
      binarySquareWritebackOutput ps a b) ∧
    (∀ k : ℕ, (bitStackRun binarySquareWritebackProgram k input).tapes 21 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binarySquareWritebackProgram k input) ≤
        xs.length+ys.length+ps.length+2+fuel)

def BinarySquareWritebackAllIntConsumer : Prop :=
  ∀ (x y : ℤ) (ps : List Bool),
    let run := bitStackRun binarySquareWritebackProgram
      (binarySquareWritebackBudget x.natAbs.bits y.natAbs.bits ps)
      (binarySquareWritebackInput (decide (x<0)) (decide (y<0))
        x.natAbs.bits y.natAbs.bits ps)
    run = binarySquareWritebackOutput ps
      ((x*x-y*y)/(2 : ℤ)^(binaryLSBValue ps))
      ((x*y+x*y)/(2 : ℤ)^(binaryLSBValue ps)) ∧
    (binarySignedTapeValue (run.tapes 0),binarySignedTapeValue (run.tapes 1)) =
      ((x*x-y*y)/(2 : ℤ)^(binaryLSBValue ps),(x*y+x*y)/(2 : ℤ)^(binaryLSBValue ps))

def BinarySquareWritebackPackage : Prop :=
  BinarySquareWritebackContract ∧ BinarySquareWritebackAllIntConsumer
end QuantumAlgorithmResearch.LCHSCommutatorScaling
