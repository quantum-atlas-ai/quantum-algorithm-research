import QuantumAlgorithmResearch.RitzQuantumAccess.Q1BooleanDAGSpliceData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComparisonSignedBridgeData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath

/-!
# Fixed-width constant-word Boolean DAGs and two's-complement threshold shift data

Appending `w` constant nodes `.constant (c i)` and splicing `booleanWordAdderDAG w`
via `booleanDAGSpliceAdder` produces `booleanDAGConstAdder`, adding any `w`-bit
wire tuple in `base` to a constant `w`-bit word `c : Reg w`. Specializing to
width `b + 6` and the midpoint constant `2^(b + 5)` yields the reversible
two's-complement-to-unsigned threshold-shift DAG `q1ThresholdShiftDAG b`, whose
MSB-reversed low `b + 6` sum bits produce `q1SignedThresholdReg x b`.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
set_option autoImplicit false

/-- Encode a natural number `n` into its `w`-bit LSB-first register modulo `2^w`. -/
noncomputable def booleanWordLSBFromNat (w : ℕ) (n : ℕ) : Reg w :=
  fun j =>
    (bitVecEquiv w).symm ⟨n % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩ (Fin.rev j)

/-- Prefix of `i` constant nodes emitting the first `i` bits of `c : Reg w`. -/
def booleanWordConstPrefix (w : ℕ) (c : Reg w) : (i : ℕ) → (i ≤ w) → BooleanDAG 0 i
  | 0, _ => .nil
  | i + 1, _ =>
    (booleanWordConstPrefix w c i (by omega)).snoc (.constant (c ⟨i, by omega⟩))

/-- `w`-node constant Boolean DAG with `0` inputs emitting `c : Reg w`. -/
def booleanWordConstDAG (w : ℕ) (c : Reg w) : BooleanDAG 0 w :=
  booleanWordConstPrefix w c w (Nat.le_refl w)

/-- Prior `w`-bit wire tuple in `base` lifted across `w` newly spliced constant nodes. -/
def booleanDAGPriorWires {M K : ℕ} (w : ℕ) (aWires : Fin w → Fin (M + K)) :
    Fin w → Fin (M + (K + w)) :=
  fun i => ⟨(aWires i).val, by have := (aWires i).isLt; omega⟩

/-- Spliced wire indices of the `w` constant nodes appended onto `base : BooleanDAG M K`. -/
def booleanDAGConstWires (M K w : ℕ) : Fin w → Fin (M + (K + w)) :=
  fun i => booleanDAGSpliceWire M K 0 w Fin.elim0 ⟨i.val, by omega⟩

/-- Splice `w` constant nodes for `c : Reg w` and a `w`-bit ripple adder onto `base`. -/
def booleanDAGConstAdder {M K : ℕ} (base : BooleanDAG M K) (w : ℕ)
    (aWires : Fin w → Fin (M + K)) (c : Reg w) :
    BooleanDAG M ((K + w) + (5 * w + 1)) :=
  let baseC := booleanDAGSplice base Fin.elim0 (booleanWordConstDAG w c)
  booleanDAGSpliceAdder baseC w (booleanDAGPriorWires w aWires) (booleanDAGConstWires M K w)

/-- Selected `w + 1` sum-and-carry wires of `booleanDAGConstAdder`. -/
def booleanDAGConstAdderSelect (M K w : ℕ) (aWires : Fin w → Fin (M + K)) :
    Fin (w + 1) → Fin (M + ((K + w) + (5 * w + 1))) :=
  booleanDAGSpliceAdderSelect M (K + w) w
    (booleanDAGPriorWires w aWires) (booleanDAGConstWires M K w)

/-- `(b + 6)`-bit LSB-first two's-complement register for a signed integer `x`. -/
noncomputable def q1TwoComplementReg (x : ℤ) (b : ℕ) : Reg (b + 6) :=
  booleanWordLSBFromNat (b + 6) (x + (2 : ℤ) ^ (b + 6)).toNat

/-- Computable `(b + 6)`-bit LSB-first register for the midpoint offset `2^(b + 5)`. -/
def q1ThresholdOffsetReg (b : ℕ) : Reg (b + 6) :=
  fun i => decide (i.val = b + 5)

/-- Shared Boolean DAG adding `2^(b + 5)` to a `(b + 6)`-bit input register in `6(b + 6) + 1` nodes. -/
def q1ThresholdShiftDAG (b : ℕ) :
    BooleanDAG (b + 6) ((0 + (b + 6)) + (5 * (b + 6) + 1)) :=
  booleanDAGConstAdder (.nil : BooleanDAG (b + 6) 0) (b + 6)
    (fun i => ⟨i.val, by omega⟩) (q1ThresholdOffsetReg b)

/-- MSB-first output selector picking the low `b + 6` sum bits of `q1ThresholdShiftDAG b` in `Fin.rev` order. -/
def q1ThresholdShiftMSBSelect (b : ℕ) :
    Fin (b + 6) → Fin ((b + 6) + ((0 + (b + 6)) + (5 * (b + 6) + 1))) :=
  fun j =>
    booleanDAGConstAdderSelect (b + 6) 0 (b + 6)
      (fun i => ⟨i.val, by omega⟩) (Fin.rev j).castSucc

end QuantumAlgorithmResearch.RitzQuantumAccess
