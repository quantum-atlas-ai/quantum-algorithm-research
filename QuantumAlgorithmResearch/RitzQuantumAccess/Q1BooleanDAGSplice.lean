import QuantumAlgorithmResearch.RitzQuantumAccess.Q1BooleanDAGSpliceData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdder
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

/-!
# Shared Boolean-DAG splicing and modular ripple-adder composition proofs

Splicing `g : BooleanDAG m n` onto `base : BooleanDAG M K` along `inp : Fin m → Fin (M + K)`
preserves all `M + K` prior wires of `base` and evaluates every wire of `g` to
`booleanDAGValue g (fun r => booleanDAGValue base x (inp r))`. Compiling the
spliced DAG via `booleanDAGSteps` executes the combined shared circuit in
`≤ 30 * (K + n) + o` local gates with `0` queries.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
open scoped Classical BigOperators
set_option autoImplicit false

private theorem dag_snoc_value {m n : ℕ} (g : BooleanDAG m n)
    (node : BooleanNode (m + n)) (x : Reg m) (j : Fin (m + (n + 1))) :
    booleanDAGValue (g.snoc node) x j =
      if hj : j.val < m + n then booleanDAGValue g x ⟨j.val, hj⟩
      else booleanNodeValue node (booleanDAGValue g x) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [booleanDAGValue]
  · simp [booleanDAGValue]

/-- Relabeling a node's source wires commutes with `booleanNodeValue`. -/
theorem boolean_node_splice_value (M K m k : ℕ) (inp : Fin m → Fin (M + K))
    (node : BooleanNode (m + k)) (E : Reg (M + (K + k))) :
    booleanNodeValue (booleanNodeSplice M K m k inp node) E =
      booleanNodeValue node (fun w => E (booleanDAGSpliceWire M K m k inp w)) := by
  cases node <;> rfl

/-- Splicing `g` onto `base` preserves the value of every wire in `base`. -/
theorem boolean_dag_splice_old {M K m n : ℕ} (base : BooleanDAG M K)
    (inp : Fin m → Fin (M + K)) (g : BooleanDAG m n) (x : Reg M) (i : Fin (M + K)) :
    booleanDAGValue (booleanDAGSplice base inp g) x
      ⟨i.val, by have := i.isLt; omega⟩ =
      booleanDAGValue base x i := by
  induction g with
  | nil => rfl
  | @snoc k g₀ node ih =>
    have hi : i.val < M + (K + k) := by have := i.isLt; omega
    rw [booleanDAGSplice, dag_snoc_value, dif_pos hi]
    exact ih

private theorem splice_wire_val_lt (M K m k : ℕ) (inp : Fin m → Fin (M + K))
    (w : Fin (m + (k + 1))) (hw : w.val < m + k) :
    (booleanDAGSpliceWire M K m (k + 1) inp w).val =
      (booleanDAGSpliceWire M K m k inp ⟨w.val, hw⟩).val := by
  by_cases hwm : w.val < m
  · simp [booleanDAGSpliceWire, hwm]
  · simp [booleanDAGSpliceWire, hwm]

private theorem splice_wire_val_last (M K m k : ℕ) (inp : Fin m → Fin (M + K))
    (w : Fin (m + (k + 1))) (hw : ¬ w.val < m + k) :
    (booleanDAGSpliceWire M K m (k + 1) inp w).val = M + (K + k) := by
  have hval : w.val = m + k := by have := w.isLt; omega
  simp [booleanDAGSpliceWire, hval]
  omega

/-- Every wire and lifted output selector of `g` evaluates in `booleanDAGSplice base inp g`
to `booleanDAGValue g (fun r => booleanDAGValue base x (inp r))`. -/
theorem boolean_dag_splice_value {M K m n : ℕ} (base : BooleanDAG M K)
    (inp : Fin m → Fin (M + K)) (g : BooleanDAG m n) (x : Reg M) :
    (∀ w : Fin (m + n),
      booleanDAGValue (booleanDAGSplice base inp g) x
        (booleanDAGSpliceWire M K m n inp w) =
        booleanDAGValue g (fun r => booleanDAGValue base x (inp r)) w) ∧
    (∀ (o : ℕ) (sel : Fin o → Fin (m + n)) (j : Fin o),
      booleanDAGValue (booleanDAGSplice base inp g) x
        (booleanDAGSpliceSelect M K m n o inp sel j) =
        booleanDAGValue g (fun r => booleanDAGValue base x (inp r)) (sel j)) := by
  have hmain : ∀ {n : ℕ} (g : BooleanDAG m n) (w : Fin (m + n)),
      booleanDAGValue (booleanDAGSplice base inp g) x
        (booleanDAGSpliceWire M K m n inp w) =
        booleanDAGValue g (fun r => booleanDAGValue base x (inp r)) w := by
    intro n₀ g₀
    induction g₀ with
    | nil =>
      intro w
      have hw : w.val < m := w.isLt
      simp only [booleanDAGSpliceWire, dif_pos hw, booleanDAGValue]
      exact boolean_dag_splice_old base inp .nil x (inp ⟨w.val, hw⟩)
    | @snoc k g₁ node ih =>
      intro w
      by_cases hw : w.val < m + k
      · have hval := splice_wire_val_lt M K m k inp w hw
        have hlt : (booleanDAGSpliceWire M K m (k + 1) inp w).val < M + (K + k) := by
          rw [hval]
          exact (booleanDAGSpliceWire M K m k inp ⟨w.val, hw⟩).isLt
        rw [booleanDAGSplice, dag_snoc_value, dif_pos hlt, dag_snoc_value, dif_pos hw]
        have heq : (⟨(booleanDAGSpliceWire M K m (k + 1) inp w).val, hlt⟩ :
            Fin (M + (K + k))) =
            booleanDAGSpliceWire M K m k inp ⟨w.val, hw⟩ := Fin.ext hval
        rw [heq]
        exact ih ⟨w.val, hw⟩
      · have hval := splice_wire_val_last M K m k inp w hw
        have hnlt : ¬ (booleanDAGSpliceWire M K m (k + 1) inp w).val < M + (K + k) := by
          rw [hval]; omega
        rw [booleanDAGSplice, dag_snoc_value, dif_neg hnlt, dag_snoc_value, dif_neg hw,
          boolean_node_splice_value]
        congr 1
        funext u
        exact ih u
  exact ⟨hmain g, fun o sel j => hmain g (sel j)⟩

/-- Complete compute-copy-uncompute execution and local gate resources of a spliced DAG. -/
theorem boolean_dag_splice_execution {M K m n o : ℕ} (base : BooleanDAG M K)
    (inp : Fin m → Fin (M + K)) (g : BooleanDAG m n) (sel : Fin o → Fin (m + n))
    (x : Reg M) (y : Reg o) :
    let G := booleanDAGSplice base inp g
    let S := booleanDAGSpliceSelect M K m n o inp sel
    let x_sub : Reg m := fun r => booleanDAGValue base x (inp r)
    booleanDAGOutput G S x y = booleanDAGOutput g sel x_sub y ∧
      Run (1 : Matrix (Reg (M + (K + n) + o)) (Reg (M + (K + n) + o)) ℂ)
        (reflectionCompile (booleanDAGSteps G S))
        (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M (K + n) o x y)) =
        Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M (K + n) o x (booleanDAGOutput g sel x_sub y)) ∧
      reflectionLegal (booleanDAGSteps G S) ∧
      (booleanDAGSteps G S).length ≤ 30 * (K + n) + o ∧
      QueryCount (reflectionCompile (booleanDAGSteps G S)) = 0 ∧
      GateCount (reflectionCompile (booleanDAGSteps G S)) = (booleanDAGSteps G S).length := by
  dsimp only
  have hout : booleanDAGOutput (booleanDAGSplice base inp g)
      (booleanDAGSpliceSelect M K m n o inp sel) x y =
      booleanDAGOutput g sel (fun r => booleanDAGValue base x (inp r)) y := by
    funext j
    simp only [booleanDAGOutput, (boolean_dag_splice_value base inp g x).2]
  have hres := boolean_dag_resources (booleanDAGSplice base inp g)
    (booleanDAGSpliceSelect M K m n o inp sel)
  refine ⟨hout, ?_, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2⟩
  rw [← hout]
  exact boolean_dag_basis (booleanDAGSplice base inp g)
    (booleanDAGSpliceSelect M K m n o inp sel) x y

/-- Splicing `booleanWordAdderDAG w` onto any `base : BooleanDAG M K` computes the exact
unsigned LSB sum of the two `w`-bit wire tuples in `≤ 30 * K + 151 * w + 31` local gates. -/
theorem boolean_dag_splice_adder {M K : ℕ} (base : BooleanDAG M K) (w : ℕ)
    (aWires bWires : Fin w → Fin (M + K)) (x : Reg M) (y : Reg (w + 1)) :
    let G := booleanDAGSpliceAdder base w aWires bWires
    let S := booleanDAGSpliceAdderSelect M K w aWires bWires
    let aVal : Reg w := fun i => booleanDAGValue base x (aWires i)
    let bVal : Reg w := fun i => booleanDAGValue base x (bWires i)
    (∀ j : Fin (w + 1), booleanDAGValue G x (S j) = booleanWordAdderResult w aVal bVal j) ∧
      booleanWordLSBValue (w + 1) (fun j => booleanDAGValue G x (S j)) =
        booleanWordLSBValue w aVal + booleanWordLSBValue w bVal ∧
      Run (1 : Matrix (Reg (M + (K + (5 * w + 1)) + (w + 1)))
          (Reg (M + (K + (5 * w + 1)) + (w + 1))) ℂ)
        (reflectionCompile (booleanDAGSteps G S))
        (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M (K + (5 * w + 1)) (w + 1) x y)) =
        Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M (K + (5 * w + 1)) (w + 1) x
          (fun j => y j ^^ booleanWordAdderResult w aVal bVal j)) ∧
      reflectionLegal (booleanDAGSteps G S) ∧
      (booleanDAGSteps G S).length ≤ 30 * K + 151 * w + 31 ∧
      QueryCount (reflectionCompile (booleanDAGSteps G S)) = 0 ∧
      GateCount (reflectionCompile (booleanDAGSteps G S)) = (booleanDAGSteps G S).length := by
  dsimp only
  let aVal : Reg w := fun i => booleanDAGValue base x (aWires i)
  let bVal : Reg w := fun i => booleanDAGValue base x (bWires i)
  have hinp : (fun r : Fin (2 * w) => booleanDAGValue base x
      (booleanDAGAdderWireMap w aWires bWires r)) =
      booleanWordAdderInput w aVal bVal := by
    funext r
    by_cases hr : r.val < w
    · simp [booleanDAGAdderWireMap, booleanWordAdderInput, hr, aVal]
    · simp [booleanDAGAdderWireMap, booleanWordAdderInput, hr, bVal]
  have hbit : ∀ j : Fin (w + 1),
      booleanDAGValue (booleanDAGSpliceAdder base w aWires bWires) x
        (booleanDAGSpliceAdderSelect M K w aWires bWires j) =
        booleanWordAdderResult w aVal bVal j := by
    intro j
    rw [booleanDAGSpliceAdder, booleanDAGSpliceAdderSelect,
      (boolean_dag_splice_value base (booleanDAGAdderWireMap w aWires bWires)
        (booleanWordAdderDAG w) x).2, hinp]
    rfl
  have hexec := boolean_dag_splice_execution base
    (booleanDAGAdderWireMap w aWires bWires)
    (booleanWordAdderDAG w) (booleanWordAdderSelect w) x y
  have hout : booleanDAGOutput (booleanWordAdderDAG w) (booleanWordAdderSelect w)
      (fun r => booleanDAGValue base x (booleanDAGAdderWireMap w aWires bWires r)) y =
      fun j => y j ^^ booleanWordAdderResult w aVal bVal j := by
    funext j
    simp only [booleanDAGOutput, hinp, booleanWordAdderResult]
  refine ⟨hbit, ?_, ?_, hexec.2.2.1, ?_, hexec.2.2.2.2.1, hexec.2.2.2.2.2⟩
  · simp_rw [hbit]
    exact boolean_word_adder_value w aVal bVal
  · simpa only [booleanDAGSpliceAdder, booleanDAGSpliceAdderSelect, hout] using hexec.2.1
  · have hlen := hexec.2.2.2.1
    change (booleanDAGSteps (booleanDAGSpliceAdder base w aWires bWires)
      (booleanDAGSpliceAdderSelect M K w aWires bWires)).length ≤ _ at hlen ⊢
    omega

end QuantumAlgorithmResearch.RitzQuantumAccess
