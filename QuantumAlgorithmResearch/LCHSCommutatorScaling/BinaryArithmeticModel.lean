import Mathlib.Data.Num.ZNum
/-! Actual binary recursive data operations with a ghost visit counter.
The returned data use only PosNum constructors and recursive calls. Copying a
multi-bit operand is explicit. The counter records visited binary clauses, not
a claimed Turing-machine or whole-parameter bit-time bound; that model bridge
and the remaining arithmetic operations must still be supplied. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

structure BinaryReceipt (α : Type) where
  value : α
  visits : ℕ
  deriving Repr

/-- Fresh structural copy: every input bit is traversed. -/
def countedBinaryCopy : PosNum → BinaryReceipt PosNum
  | .one => ⟨.one, 1⟩
  | .bit0 a => let z := countedBinaryCopy a; ⟨.bit0 z.value, z.visits + 1⟩
  | .bit1 a => let z := countedBinaryCopy a; ⟨.bit1 z.value, z.visits + 1⟩

/-- Actual carry propagation, including copying the unchanged suffix. -/
def countedBinarySucc : PosNum → BinaryReceipt PosNum
  | .one => ⟨.bit0 .one, 1⟩
  | .bit0 a => let z := countedBinaryCopy a; ⟨.bit1 z.value, z.visits + 1⟩
  | .bit1 a => let z := countedBinarySucc a; ⟨.bit0 z.value, z.visits + 1⟩

/-- The actual six-branch binary adder; the carry call is charged. -/
def countedBinaryAdd : PosNum → PosNum → BinaryReceipt PosNum
  | .one, b => let z := countedBinarySucc b; ⟨z.value, z.visits + 1⟩
  | a, .one => let z := countedBinarySucc a; ⟨z.value, z.visits + 1⟩
  | .bit0 a, .bit0 b =>
      let z := countedBinaryAdd a b; ⟨.bit0 z.value, z.visits + 1⟩
  | .bit0 a, .bit1 b =>
      let z := countedBinaryAdd a b; ⟨.bit1 z.value, z.visits + 1⟩
  | .bit1 a, .bit0 b =>
      let z := countedBinaryAdd a b; ⟨.bit1 z.value, z.visits + 1⟩
  | .bit1 a, .bit1 b =>
      let z := countedBinaryAdd a b
      let carry := countedBinarySucc z.value
      ⟨.bit0 carry.value, z.visits + carry.visits + 1⟩

/-- Schoolbook multiplication; every actual addition and suffix copy is paid. -/
def countedBinaryMul (a : PosNum) : PosNum → BinaryReceipt PosNum
  | .one => let z := countedBinaryCopy a; ⟨z.value, z.visits + 1⟩
  | .bit0 b => let z := countedBinaryMul a b; ⟨.bit0 z.value, z.visits + 1⟩
  | .bit1 b =>
      let z := countedBinaryMul a b
      let add := countedBinaryAdd (.bit0 z.value) a
      ⟨add.value, z.visits + add.visits + 1⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling
