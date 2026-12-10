import QuantumAlgorithmResearch.DenseHistory.TaylorInstructionEmbedding
import QuantumAlgorithmResearch.DenseHistory.ClockWeightPhysical
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Whole-space prefix placement for the actual finite Taylor instruction syntax.
The matrix bridge consumes the existing q1_prefix_local_program_matrix theorem,
whose proof uses Frozen wire_context_program with arbitrary spectator contents.
There is no spectator-zero, product-state, or supplied matrix-equality premise.

The source instruction list is renamed gate by gate and retains its length.
The register equivalence describes that same physical list; it is not an extra
routing operation or a matrix macro charged as one elementary gate.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorPrefixLift

open Matrix TaylorFiniteInstructions TaylorInstructionEmbedding

/-- Computable placement on the first m wires. -/
def prefixEmbedding (m n : ℕ) : Fin m ↪ Fin (m+n) :=
  ⟨Fin.castAdd n, Fin.castAdd_injective m n⟩

theorem prefixEmbedding_eq_known (m n : ℕ) :
    prefixEmbedding m n = knownPrefixWires m n := rfl

def prefixWord {m : ℕ} (n : ℕ) (word : List (Instruction m)) :
    List (Instruction (m+n)) := renameWord (prefixEmbedding m n) word

/-- Entire interpreted list equality, not just a semantic replacement. -/
theorem interpret_prefixWord {m : ℕ} (n : ℕ) (word : List (Instruction m)) :
    (prefixWord n word).map interpret =
      (word.map interpret).map (knownWireGateMap (prefixEmbedding m n)) :=
  interpret_renameWord (prefixEmbedding m n) word

theorem prefixWord_length {m : ℕ} (n : ℕ) (word : List (Instruction m)) :
    (prefixWord n word).length = word.length :=
  renameWord_length (prefixEmbedding m n) word

theorem prefixWord_adjoint {m : ℕ} (n : ℕ) (word : List (Instruction m)) :
    prefixWord n (wordAdjoint word) = wordAdjoint (prefixWord n word) :=
  renameWord_wordAdjoint (prefixEmbedding m n) word

theorem prefixWord_resources {m : ℕ} (n : ℕ) (word : List (Instruction m))
    (hword : reflectionLegal (word.map interpret)) :
    reflectionLegal ((prefixWord n word).map interpret) ∧
      (prefixWord n word).length = word.length ∧
      QueryCount (reflectionCompile ((prefixWord n word).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((prefixWord n word).map interpret)) = word.length := by
  obtain ⟨hl,hq,hg⟩ := renameWord_resources (prefixEmbedding m n) word hword
  exact ⟨hl, prefixWord_length n word, hq, hg⟩

/-- Full matrix of the actual renamed word. The reused source theorem is
generic in both widths and the complete legal local gate list. -/
theorem prefixWord_matrix {m : ℕ} (n : ℕ) (word : List (Instruction m))
    (hword : reflectionLegal (word.map interpret)) :
    reflectionProgramMatrix ((prefixWord n word).map interpret) =
      relabelGate (regAppendEquiv m n).symm
        (TensorGate (reflectionProgramMatrix (word.map interpret))
          (1 : Matrix (Reg n) (Reg n) ℂ)) := by
  rw [interpret_prefixWord, prefixEmbedding_eq_known]
  have h := QuantumAlgorithmResearch.RitzQuantumAccess.q1_prefix_local_program_matrix
    m n (word.map interpret) hword
  have h' := congrArg (fun M => relabelGate (regAppendEquiv m n).symm M) h
  simpa only [relabelGate_relabelGate] using h'

/-- An arbitrary joint state in prefix/spectator coordinates, including
entangled states, receives exactly the tensor-product operator. -/
theorem prefixWord_run_joint {m : ℕ} (n : ℕ) (word : List (Instruction m))
    (hword : reflectionLegal (word.map interpret)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg m × Reg n)) :
    Run 1 (reflectionCompile ((prefixWord n word).map interpret))
      (relabelState (regAppendEquiv m n).symm ψ) =
      relabelState (regAppendEquiv m n).symm
        (ApplyGate (TensorGate (reflectionProgramMatrix (word.map interpret))
          (1 : Matrix (Reg n) (Reg n) ℂ)) ψ) := by
  rw [run_reflectionCompile, prefixWord_matrix n word hword, applyGate_relabelGate]

/-- The same result on any physical register state; no decomposition into a
product of local and spectator states is required. -/
theorem prefixWord_run_physical {m : ℕ} (n : ℕ) (word : List (Instruction m))
    (hword : reflectionLegal (word.map interpret)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (m+n))) :
    Run 1 (reflectionCompile ((prefixWord n word).map interpret)) ψ =
      relabelState (regAppendEquiv m n).symm
        (ApplyGate (TensorGate (reflectionProgramMatrix (word.map interpret))
          (1 : Matrix (Reg n) (Reg n) ℂ)) (relabelState (regAppendEquiv m n) ψ)) := by
  have h := prefixWord_run_joint n word hword (relabelState (regAppendEquiv m n) ψ)
  simpa only [relabelState_relabelState] using h

/-- Convenient factorized input consumer with an arbitrary spectator state.
Both states may be unnormalized; the local output is the same actual word. -/
theorem prefixWord_run_tensor {m : ℕ} (n : ℕ) (word : List (Instruction m))
    (hword : reflectionLegal (word.map interpret))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg m)) (χ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    Run 1 (reflectionCompile ((prefixWord n word).map interpret))
      (relabelState (regAppendEquiv m n).symm (TensorState ψ χ)) =
      relabelState (regAppendEquiv m n).symm
        (TensorState (Run 1 (reflectionCompile (word.map interpret)) ψ) χ) := by
  simpa only [run_reflectionCompile, applyGate_tensorGate, applyGate_one] using
    prefixWord_run_joint n word hword (TensorState ψ χ)

end QuantumAlgorithmResearch.DenseHistory.TaylorPrefixLift
