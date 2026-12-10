import QuantumAlgorithmResearch.DenseHistory.TaylorLengthFlags
import Qatlib.Concepts.BlockEncoding.LCU
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Semantic computed-control consumer of the actual finite length comparator.
The comparator matrix below is the interpretation of fixedActiveInstructions,
not a caller-supplied predicate oracle. Its proved forward action and unitarity
give the true inverse after an arbitrary prefix-preserving target operation.

The central SELECT matrix specifies the operation still to be bound to the
root's actual finite route/query/phase word and explicit paid CUH source.
Defining that matrix does not license a free oracle, fixed gate, or compiled
stage. This module makes no such implementation or resource claim.

Unused prefix capacity is arbitrary. Only the actual comparator node work
and its output flag begin clean. The target state is arbitrary, so a bank
may be dirty and internally entangled; no normalization is needed. The scalar
zeta and target matrix are arbitrary for this linear semantic identity.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorComputedControl

open Matrix Qatlib TaylorFiniteInstructions TaylorConstantCompare
open TaylorLengthFlags TaylorInstructionEmbedding
open scoped Classical

def prefixWidth (q : ℕ) : ℕ := q+(20*q+10)+1

def finalFlag (q : ℕ) : Fin (prefixWidth q) := Fin.last (q+(20*q+10))

def activeValue (q K j : ℕ) (x : Reg q) : Bool :=
  decide (j ≤ booleanWordLSBValue q x ∧ booleanWordLSBValue q x ≤ K)

noncomputable def inputPrefix (q K j : ℕ) (s : Reg (prefixWidth q))
    (x : Reg q) : Reg (prefixWidth q) :=
  wireContextExtend (activeEmbedding q K j) s
    (booleanDAGInput q (activeProgram q K j).nodes 1 x (fun _ => false))

noncomputable def filledPrefix (q K j : ℕ) (s : Reg (prefixWidth q))
    (x : Reg q) : Reg (prefixWidth q) :=
  wireContextExtend (activeEmbedding q K j) s
    (booleanDAGInput q (activeProgram q K j).nodes 1 x
      (fun _ => activeValue q K j x))

noncomputable def comparator (q K j : ℕ) :
    Matrix (Reg (prefixWidth q)) (Reg (prefixWidth q)) ℂ :=
  reflectionProgramMatrix ((fixedActiveInstructions q K j).map interpret)

/-- The actual emitted finite word supplies the complete predicate law. -/
theorem comparator_forward (q K j : ℕ) (s : Reg (prefixWidth q)) (x : Reg q) :
    ApplyGate (comparator q K j) (Qatlib.Foundations.PureStateMath.Ket (inputPrefix q K j s x)) =
      Qatlib.Foundations.PureStateMath.Ket (filledPrefix q K j s x) := by
  have h := fixed_active_basis q K j s x (fun _ => false)
  rw [run_reflectionCompile] at h
  simpa only [comparator, inputPrefix, filledPrefix, activeValue, Bool.false_xor] using h

theorem comparator_unitary (q K j : ℕ) :
    comparator q K j ∈ Matrix.unitaryGroup (Reg (prefixWidth q)) ℂ :=
  reflectionProgramMatrix_unitary _ (fixed_active_resources q K j).1

/-- Inverse correctness is derived, rather than supplied as an input field. -/
theorem comparator_inverse (q K j : ℕ) (s : Reg (prefixWidth q)) (x : Reg q) :
    ApplyGate (comparator q K j)ᴴ (Qatlib.Foundations.PureStateMath.Ket (filledPrefix q K j s x)) =
      Qatlib.Foundations.PureStateMath.Ket (inputPrefix q K j s x) := by
  rw [← comparator_forward q K j s x, ← applyGate_mul]
  have hu := Matrix.mem_unitaryGroup_iff'.mp (comparator_unitary q K j)
  simp only [Matrix.star_eq_conjTranspose] at hu
  rw [hu, applyGate_one]

/-- The physical final flag is the same selected output after fixed-capacity
wire injection; arbitrary unused capacity cannot change its value. -/
theorem filledPrefix_flag (q K j : ℕ) (s : Reg (prefixWidth q)) (x : Reg q) :
    filledPrefix q K j s x (finalFlag q) = activeValue q K j x := by
  let n := (activeProgram q K j).nodes
  let t : Fin (q+n+1) := Fin.last (q+n)
  let v := booleanDAGInput q n 1 x (fun _ => activeValue q K j x)
  have he : activeEmbedding q K j t = finalFlag q :=
    flagEmbedding_flag q n (20*q+10) (activeProgram_nodes_le q K j)
  have hat := (wire_context_extend (q+n+1) (prefixWidth q)
    (activeEmbedding q K j) s).1 v t
  change wireContextExtend (activeEmbedding q K j) s v (finalFlag q) = _
  rw [← he]
  exact hat.trans (by
    simp only [v, t, booleanDAGInput, Fin.val_last,
      dif_neg (show ¬q+n < q by omega), dif_neg (Nat.lt_irrefl (q+n))])

/-- A prefix-preserving SELECT applies its selected target matrix to an
arbitrary target state, keeping the entire prefix basis label unchanged. -/
theorem select_ket_left {P Y : Type*} [Fintype P] [DecidableEq P]
    [Fintype Y] [DecidableEq Y] (V : P → Matrix Y Y ℂ)
    (p : P) (ψ : Qatlib.Foundations.PureStateMath.QState Y) :
    ApplyGate (select V) (TensorState (Qatlib.Foundations.PureStateMath.Ket p) ψ) =
      TensorState (Qatlib.Foundations.PureStateMath.Ket p) (ApplyGate (V p) ψ) := by
  funext z
  rcases z with ⟨r, y⟩
  by_cases hr : r = p
  · subst r
    simp [ApplyGate, select, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      TensorState, Qatlib.Foundations.PureStateMath.Ket, ite_mul, mul_ite]
  · simp [ApplyGate, select, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      TensorState, Qatlib.Foundations.PureStateMath.Ket, ite_mul, mul_ite, hr]

/-- Matrix specification of compute, prefix-controlled operation, inverse.
The separate finite routed-query stage must be proved to realize this matrix. -/
noncomputable def computedControl {Y : Type*} [Fintype Y] [DecidableEq Y]
    (q K j : ℕ) (zeta : ℂ) (V : Matrix Y Y ℂ) :
    Matrix (Reg (prefixWidth q) × Y) (Reg (prefixWidth q) × Y) ℂ :=
  TensorGate (comparator q K j)ᴴ (1 : Matrix Y Y ℂ) *
    select (fun p : Reg (prefixWidth q) => if p (finalFlag q) then zeta • V else 1) *
    TensorGate (comparator q K j) (1 : Matrix Y Y ℂ)

/-- Actual comparison semantics and unchanged query prefix justify exact
uncomputation for every target state, including arbitrary dirty bank states. -/
theorem computedControl_state {Y : Type*} [Fintype Y] [DecidableEq Y]
    (q K j : ℕ) (zeta : ℂ) (V : Matrix Y Y ℂ)
    (s : Reg (prefixWidth q)) (x : Reg q) (ψ : Qatlib.Foundations.PureStateMath.QState Y) :
    ApplyGate (computedControl q K j zeta V)
      (TensorState (Qatlib.Foundations.PureStateMath.Ket (inputPrefix q K j s x)) ψ) =
      TensorState (Qatlib.Foundations.PureStateMath.Ket (inputPrefix q K j s x))
        (ApplyGate (if activeValue q K j x then zeta • V else 1) ψ) := by
  rw [computedControl, applyGate_mul, applyGate_mul, applyGate_tensorGate,
    comparator_forward, applyGate_one, select_ket_left, filledPrefix_flag,
    applyGate_tensorGate, comparator_inverse, applyGate_one]

end QuantumAlgorithmResearch.DenseHistory.TaylorComputedControl
