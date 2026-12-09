import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
open Qatlib.Concepts.MatrixAccess.RitzPipeline

/-!
# Shared Boolean-DAG splicing and modular ripple-adder composition data

Splicing a gadget `g : BooleanDAG m n` onto an existing `base : BooleanDAG M K`
along an input wire map `inp : Fin m → Fin (M + K)` appends the `n` internal
nodes of `g` without duplicating any shared nodes of `base`. Specializing to
`booleanWordAdderDAG w` splices a `w`-bit unsigned ripple adder onto any two
`w`-bit wire tuples in `base`.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
set_option autoImplicit false

/-- Map a wire of `g` at depth `k` to its wire index in the spliced DAG of depth `K + k`. -/
def booleanDAGSpliceWire (M K m k : ℕ) (inp : Fin m → Fin (M + K))
    (w : Fin (m + k)) : Fin (M + (K + k)) :=
  if hw : w.val < m then
    ⟨(inp ⟨w.val, hw⟩).val, by have := (inp ⟨w.val, hw⟩).isLt; omega⟩
  else
    ⟨M + K + (w.val - m), by have := w.isLt; omega⟩

/-- Relabel all source wires of a `BooleanNode (m + k)` into `BooleanNode (M + (K + k))`. -/
def booleanNodeSplice (M K m k : ℕ) (inp : Fin m → Fin (M + K)) :
    BooleanNode (m + k) → BooleanNode (M + (K + k))
  | .constant b => .constant b
  | .neg a => .neg (booleanDAGSpliceWire M K m k inp a)
  | .xor a b =>
    .xor (booleanDAGSpliceWire M K m k inp a) (booleanDAGSpliceWire M K m k inp b)
  | .conj a b =>
    .conj (booleanDAGSpliceWire M K m k inp a) (booleanDAGSpliceWire M K m k inp b)

/-- Append all `n` nodes of `g : BooleanDAG m n` onto `base : BooleanDAG M K` along `inp`. -/
def booleanDAGSplice {M K m : ℕ} (base : BooleanDAG M K) (inp : Fin m → Fin (M + K)) :
    {n : ℕ} → BooleanDAG m n → BooleanDAG M (K + n)
  | 0, .nil => base
  | n + 1, .snoc g node =>
    (booleanDAGSplice base inp g).snoc (booleanNodeSplice M K m n inp node)

/-- Lift an output selector `sel : Fin o → Fin (m + n)` of `g` to the spliced DAG. -/
def booleanDAGSpliceSelect (M K m n o : ℕ) (inp : Fin m → Fin (M + K))
    (sel : Fin o → Fin (m + n)) : Fin o → Fin (M + (K + n)) :=
  fun j => booleanDAGSpliceWire M K m n inp (sel j)

/-- Pair two `w`-bit wire tuples in `base` into a `2w`-wire input map for `booleanWordAdderDAG w`. -/
def booleanDAGAdderWireMap {M K : ℕ} (w : ℕ) (aWires bWires : Fin w → Fin (M + K)) :
    Fin (2 * w) → Fin (M + K) := fun i =>
  if h : i.val < w then aWires ⟨i.val, h⟩ else bWires ⟨i.val - w, by omega⟩

/-- Splice a `w`-bit unsigned ripple adder onto `base : BooleanDAG M K` along `aWires` and `bWires`. -/
def booleanDAGSpliceAdder {M K : ℕ} (base : BooleanDAG M K) (w : ℕ)
    (aWires bWires : Fin w → Fin (M + K)) : BooleanDAG M (K + (5 * w + 1)) :=
  booleanDAGSplice base (booleanDAGAdderWireMap w aWires bWires) (booleanWordAdderDAG w)

/-- Selected `w + 1` sum-and-carry wires of a spliced `w`-bit ripple adder in `base`. -/
def booleanDAGSpliceAdderSelect (M K w : ℕ)
    (aWires bWires : Fin w → Fin (M + K)) : Fin (w + 1) → Fin (M + (K + (5 * w + 1))) :=
  booleanDAGSpliceSelect M K (2 * w) (5 * w + 1) (w + 1)
    (booleanDAGAdderWireMap w aWires bWires) (booleanWordAdderSelect w)

end QuantumAlgorithmResearch.RitzQuantumAccess
