import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackMulModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSignedModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssemblyModel
set_option backward.isDefEq.respectTransparency false
/-! Signed multiplication: two finite copies of the actual unsigned core
store the sign in control, then physically drain the restored operand and
emit a canonical sign. All continuation and zero-normalization steps are paid. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly

/-- This is static control addressing, with no runtime data operation. -/
def signedMulPC (offset : ℕ) (h : offset + 89 ≤ 189) : Fin 89 ↪ Fin 189 :=
  ⟨fun i => ⟨offset + i.val, by omega⟩,
    by
      intro i j hij
      apply Fin.ext
      have hv := congrArg Fin.val hij
      change offset + i.val = offset + j.val at hv
      omega⟩

/-- Identity on the eight original ports; the wrapper reserves new port 8. -/
def signedMulPorts : Fin 8 ↪ Fin 8 := Function.Embedding.refl _

/-- Lower a static copy of the core, replacing its halt with one paid pop. -/
def signedMulBlock (offset : ℕ) (h : offset + 89 ≤ 189)
    (next : Fin 189) (i : Fin 89) : BitStackInstruction 189 9 :=
  match binaryStackMulProgram i with
  | .halt => .pop 8 next next next
  | instr => mapInstruction (signedMulPC offset h) (reservedPorts signedMulPorts) instr

def signedMulController : Fin 11 → BitStackInstruction 189 9 :=
  ![.pop 0 1 1 2,
    .pop 1 11 11 100,
    .pop 1 100 100 11,
    .pop 1 5 3 3,
    .pop 1 6 4 4,
    .push 3 false 10,
    .pop 3 5 7 8,
    .push 3 false 9,
    .push 3 true 9,
    .push 3 true 10,
    .halt]

def binarySignedMulProgram : Fin 189 → BitStackInstruction 189 9 := fun pc =>
  if h0 : pc.val < 11 then signedMulController ⟨pc.val, h0⟩
  else if h1 : pc.val < 100 then
    signedMulBlock 11 (by decide) 3 ⟨pc.val - 11, by omega⟩
  else
    signedMulBlock 100 (by decide) 4 ⟨pc.val - 100, by omega⟩

def binarySignedMulInput (nx ny : Bool) (xs ys : List Bool) : BitStackConfig 189 9 :=
  ⟨0, ![nx::xs, ny::ys, [], [], [], [], [], [], []]⟩

/-- Specification only: the program creates this representation physically. -/
def binarySignedMulOutput (z : ℤ) : BitStackConfig 189 9 :=
  ⟨10, ![[], [], [], decide (z < 0)::z.natAbs.bits, [], [], [], [], []]⟩

def binarySignedMulBudget (xs ys : List Bool) : ℕ :=
  80 * (xs.length + ys.length + 1)^2

/-- Complete execution contract. All physical input sign choices
and all padded magnitude lists are quantified. Both signed operands may be
negative, and the raw multiplication consumer has no sign/order restriction.
The +2 in the space bound charges the two physical input signs. -/
def BinarySignedMultiplicationContract : Prop :=
  ∀ (nx ny : Bool) (xs ys : List Bool),
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    let z := x*y
    let fuel := binarySignedMulBudget xs ys
    let input := binarySignedMulInput nx ny xs ys
    let run := bitStackRun binarySignedMulProgram fuel input
    run = binarySignedMulOutput z ∧
    binarySignedTapeValue (run.tapes 3) = z ∧
    (run.tapes 3).length = 1 + z.natAbs.size ∧
    (run.tapes 3).headD false = decide (z < 0) ∧
    (∀ i : Fin 9, i ≠ 3 → run.tapes i = []) ∧
    binarySignedTapeValue (run.tapes 3) =
      (rawScheduleCall .mul x y).value ∧
    binarySignedMulProgram run.pc = .halt ∧
    (∀ extra : ℕ,
      bitStackRun binarySignedMulProgram (fuel + extra) input =
        binarySignedMulOutput z) ∧
    (∀ k : ℕ,
      (bitStackRun binarySignedMulProgram k input).tapes 8 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binarySignedMulProgram k input) ≤
        xs.length + ys.length + 2 + fuel)

/-- Explicit all-Int consumer, to avoid relying on an informal
surjectivity claim about sign-and-magnitude input encodings. Input formation
here is specification, not a free instruction included in the machine. -/
def BinarySignedMultiplicationAllIntConsumer : Prop :=
  ∀ x y : ℤ,
    let xs := x.natAbs.bits
    let ys := y.natAbs.bits
    let fuel := binarySignedMulBudget xs ys
    let input := binarySignedMulInput (decide (x < 0)) (decide (y < 0)) xs ys
    let run := bitStackRun binarySignedMulProgram fuel input
    run = binarySignedMulOutput (rawScheduleCall .mul x y).value ∧
    binarySignedTapeValue (run.tapes 3) = (rawScheduleCall .mul x y).value

/-- Signed multiplication execution and its all-integer consumer. -/
def BinarySignedMultiplicationPackage : Prop :=
  BinarySignedMultiplicationContract ∧ BinarySignedMultiplicationAllIntConsumer


end QuantumAlgorithmResearch.LCHSCommutatorScaling
