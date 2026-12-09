import QuantumAlgorithmResearch.DenseHistory.TaylorFiniteInstructions
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-!
Computable finite tags for the existing shared Boolean-DAG program.

The constructors below retain the complete Frozen gate-list order, including
both CNOTs of a repeated-source XOR, the repeated-control AND branch, every
literal fifteen-tag Toffoli, and the reversed adjoint of one cached compute
word. No matrix interpretation is called by these constructors.

Correctness consumes the existing Boolean-DAG semantics through a complete
list equality. Only the node workspace is initially clean: output bits can
be arbitrary, receive XOR, and all node work is restored. This module does
not build a comparison/selection DAG, synthesize rational rotations, or claim
a graph-generation or binary machine-time budget.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorBooleanInstructions

open Matrix Qatlib TaylorFiniteInstructions

/-- Preserve the exact Frozen node word, without Boolean simplification. -/
def nodeInstructions {n L : ℕ} (node : BooleanNode n) (h : n < L) :
    List (Instruction L) :=
  let src : Fin n → Fin L := Fin.castLE h.le
  let t : Fin L := ⟨n, h⟩
  match node with
  | .constant false => []
  | .constant true => [.x t]
  | .neg a => [.cnot (src a) t, .x t]
  | .xor a b => [.cnot (src a) t, .cnot (src b) t]
  | .conj a b =>
    if a = b then [.cnot (src a) t] else toffoliInstructions (src a) (src b) t

/-- Append each node once in the same fixed ambient register. -/
def computeInto {m L : ℕ} :
    {n : ℕ} → BooleanDAG m n → (m + n ≤ L) → List (Instruction L)
  | _, .nil, _ => []
  | _, .snoc g node, h =>
    computeInto g (by omega) ++ nodeInstructions node (by omega)

def compute {m n : ℕ} (g : BooleanDAG m n) (o : ℕ) :
    List (Instruction (m + n + o)) :=
  computeInto g (by omega)

/-- Selected source values are copied into the distinct output-wire suffix. -/
def copy (m n o : ℕ) (out : Fin o → Fin (m + n)) :
    List (Instruction (m + n + o)) :=
  (List.finRange o).map fun j => .cnot
    (Fin.castLE (by omega) (out j)) ⟨m + n + j.val, by omega⟩

/-- Actual finite compute/copy/uncompute; the forward word is evaluated once. -/
def produce {m n o : ℕ} (g : BooleanDAG m n) (out : Fin o → Fin (m + n)) :
    List (Instruction (m + n + o)) :=
  let forward := compute g o
  forward ++ copy m n o out ++ wordAdjoint forward

open scoped Classical BigOperators

/-- Even aliased sources retain exactly the original local list. -/
theorem interpret_nodeInstructions {n L : ℕ} (node : BooleanNode n) (h : n < L) :
    (nodeInstructions node h).map interpret = booleanNodeSteps node h := by
  cases node with
  | constant b => cases b <;> rfl
  | neg a => rfl
  | xor a b => rfl
  | conj a b =>
    by_cases hab : a = b <;>
      simp [nodeInstructions, booleanNodeSteps, hab, interpret_toffoliInstructions, interpret]

theorem interpret_computeInto {m n L : ℕ} (g : BooleanDAG m n) (h : m + n ≤ L) :
    (computeInto g h).map interpret = booleanDAGComputeInto g h := by
  induction g generalizing L with
  | nil => rfl
  | @snoc n g node ih =>
    simp only [computeInto, booleanDAGComputeInto, List.map_append,
      interpret_nodeInstructions, ih]

theorem interpret_compute {m n : ℕ} (g : BooleanDAG m n) (o : ℕ) :
    (compute g o).map interpret = booleanDAGCompute g o := by
  exact interpret_computeInto g (by omega)

theorem interpret_copy (m n o : ℕ) (out : Fin o → Fin (m + n)) :
    (copy m n o out).map interpret = booleanDAGCopy m n o out := by
  simp only [copy, booleanDAGCopy, List.map_map, Function.comp_def, interpret]

/-- Full list equality, with no extra graph/output validity premises. -/
theorem interpret_produce {m n o : ℕ} (g : BooleanDAG m n)
    (out : Fin o → Fin (m + n)) :
    (produce g out).map interpret = booleanDAGSteps g out := by
  simp only [produce, List.map_append, interpret_compute, interpret_copy,
    interpret_wordAdjoint, booleanDAGSteps]

theorem produce_length_eq {m n o : ℕ} (g : BooleanDAG m n)
    (out : Fin o → Fin (m + n)) :
    (produce g out).length = (booleanDAGSteps g out).length := by
  simpa only [List.length_map] using congrArg List.length (interpret_produce g out)

/-- Both compute directions and every elementary Toffoli tag are charged. -/
theorem resources {m n o : ℕ} (g : BooleanDAG m n)
    (out : Fin o → Fin (m + n)) :
    reflectionLegal ((produce g out).map interpret) ∧
      (produce g out).length ≤ 30 * n + o ∧
      QueryCount (reflectionCompile ((produce g out).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((produce g out).map interpret)) = (produce g out).length := by
  simpa only [← interpret_produce g out, List.length_map] using boolean_dag_resources g out

theorem unitary {m n o : ℕ} (g : BooleanDAG m n) (out : Fin o → Fin (m + n)) :
    reflectionProgramMatrix ((produce g out).map interpret) ∈
      Matrix.unitaryGroup (Reg (m + n + o)) ℂ :=
  reflectionProgramMatrix_unitary _ (resources g out).1

/-- Arbitrary initial output y receives XOR; the complete node work is clean again. -/
theorem basis {m n o : ℕ} (g : BooleanDAG m n) (out : Fin o → Fin (m + n))
    (x : Reg m) (y : Reg o) :
    Run (1 : Matrix (Reg (m + n + o)) (Reg (m + n + o)) ℂ)
      (reflectionCompile ((produce g out).map interpret)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput m n o x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput m n o x (booleanDAGOutput g out x y)) := by
  rw [interpret_produce]
  exact boolean_dag_basis g out x y

/-- Coherent x/y input uses the same actual finite elementary word. -/
theorem coherent {m n o : ℕ} (g : BooleanDAG m n) (out : Fin o → Fin (m + n))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg m × Reg o)) :
    Run (1 : Matrix (Reg (m + n + o)) (Reg (m + n + o)) ℂ)
      (reflectionCompile ((produce g out).map interpret)) (booleanDAGEmbed m n o ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput m n o xy.1 (booleanDAGOutput g out xy.1 xy.2)) := by
  rw [interpret_produce]
  exact boolean_dag_coherent g out ψ

end QuantumAlgorithmResearch.DenseHistory.TaylorBooleanInstructions
