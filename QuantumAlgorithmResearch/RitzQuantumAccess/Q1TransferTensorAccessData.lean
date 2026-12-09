import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TransferAccessData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReducedTransferData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth

/-!
# Two actual periodic Q1 transfer words on one physical register

These are the execution objects for G101. Each axis keeps its own complete
averaging/parity/borrow register. The list executes the first mapped one-axis
word followed by the second, rather than adding a tensor matrix as a gate.

The split equivalence only reads the designated physical wires. The output
frame retains both original fine-node parities; its intended corner is the
original assembled reduced transfer, not a target defined from this corner.
Correctness, resource counts and tensor semantics are separate obligations.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false

def q1TransferTensorWidth (n : ℕ) : ℕ :=
  q1TransferShiftWidth n + q1TransferShiftWidth n

def q1TransferTensorSplit (n : ℕ) :
    Reg (q1TransferTensorWidth n) ≃
      Reg (q1TransferShiftWidth n) × Reg (q1TransferShiftWidth n) :=
  regAppendEquiv (q1TransferShiftWidth n) (q1TransferShiftWidth n)

noncomputable def q1TransferTensorFirstWires (n : ℕ) :
    Fin (q1TransferShiftWidth n) ↪ Fin (q1TransferTensorWidth n) :=
  knownPrefixWires (q1TransferShiftWidth n) (q1TransferShiftWidth n)

def q1TransferTensorSecondWires (n : ℕ) :
    Fin (q1TransferShiftWidth n) ↪ Fin (q1TransferTensorWidth n) :=
  ⟨Fin.natAdd (q1TransferShiftWidth n), by
    intro i j h
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val h)⟩

/-- Chronological execution: original first-axis word, then original second-axis word. -/
noncomputable def q1TransferTensorSteps (n : ℕ) :
    List (ReflectionGate (q1TransferTensorWidth n)) :=
  (q1TransferAccessSteps n).map (knownWireGateMap (q1TransferTensorFirstWires n)) ++
    (q1TransferAccessSteps n).map (knownWireGateMap (q1TransferTensorSecondWires n))

/-- A private application-level index offset is enough; no new compiler API. -/
def q1TransferTensorOffsetCode (offset : ℕ) : FiniteGateCode → FiniteGateCode
  | .h w => .h (offset+w)
  | .x w => .x (offset+w)
  | .t w => .t (offset+w)
  | .tdg w => .tdg (offset+w)
  | .cx c t => .cx (offset+c) (offset+t)

/-- Pure finite-tag generation from `n`, preserving the actual 1D tag order. -/
def q1TransferTensorCodes (n : ℕ) : List FiniteGateCode :=
  q1TransferAccessCodes n ++
    (q1TransferAccessCodes n).map (q1TransferTensorOffsetCode (q1TransferShiftWidth n))

/-- The executed matrix is defined from the actual lifted local list. -/
noncomputable def q1TransferTensorMatrix (n : ℕ) :
    Matrix (Reg (q1TransferTensorWidth n)) (Reg (q1TransferTensorWidth n)) ℂ :=
  reflectionProgramMatrix (q1TransferTensorSteps n)

/-- Output ports use the existing fine-node order independently in both axes. -/
noncomputable def q1TransferTensorLeftFrame (n : ℕ) :
    Matrix (Reg (q1TransferTensorWidth n))
      (Fin (2*q1TransferAccessNodes n) × Fin (2*q1TransferAccessNodes n)) ℂ :=
  (q1TransferAccessLeftFrame n ⊗ₖ q1TransferAccessLeftFrame n).submatrix
    (q1TransferTensorSplit n) id

/-- Input ports initialize both actual 1D right frames, including both borrows. -/
noncomputable def q1TransferTensorRightFrame (n : ℕ) :
    Matrix (Reg (q1TransferTensorWidth n))
      (Fin (q1TransferAccessNodes n) × Fin (q1TransferAccessNodes n)) ℂ :=
  (q1TransferAccessRightFrame n ⊗ₖ q1TransferAccessRightFrame n).submatrix
    (q1TransferTensorSplit n) id

end QuantumAlgorithmResearch.RitzQuantumAccess
