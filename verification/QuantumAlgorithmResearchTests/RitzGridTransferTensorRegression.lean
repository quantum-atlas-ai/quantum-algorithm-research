import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TransferTensorAccess
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReducedTransfer
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding

namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false

local instance (n : ℕ) : NeZero (q1TransferAccessNodes n) :=
  ⟨(Nat.two_pow_pos n).ne'⟩

private theorem check_q1_transfer_tensor_resources :
  ∀ n : ℕ,
    q1TransferTensorWidth n = 4+4*n ∧
    reflectionLegal (q1TransferTensorSteps n) ∧
    (q1TransferTensorSteps n).length = (if n = 0 then 6 else 66*n+2) ∧
    QueryCount (reflectionCompile (q1TransferTensorSteps n)) = 0 ∧
    GateCount (reflectionCompile (q1TransferTensorSteps n)) =
      (q1TransferTensorSteps n).length ∧
    q1TransferTensorMatrix n ∈ Matrix.unitaryGroup (Reg (q1TransferTensorWidth n)) ℂ :=
  q1_transfer_tensor_resources

private theorem check_q1_transfer_tensor_codes :
  ∀ n : ℕ,
    finiteWordLegal (q1TransferTensorWidth n) (q1TransferTensorCodes n) = true ∧
    finiteCodeCircuit (q1TransferTensorWidth n) (q1TransferTensorCodes n) =
      reflectionCompile (q1TransferTensorSteps n) ∧
    (q1TransferTensorCodes n).length = (if n = 0 then 6 else 66*n+2) ∧
    QueryCount (finiteCodeCircuit (q1TransferTensorWidth n) (q1TransferTensorCodes n)) = 0 ∧
    GateCount (finiteCodeCircuit (q1TransferTensorWidth n) (q1TransferTensorCodes n)) =
      (q1TransferTensorCodes n).length ∧
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1TransferTensorWidth n)),
      finiteWordRun (q1TransferTensorWidth n) (q1TransferTensorCodes n) ψ =
        some (Run (1 : Matrix (Reg (q1TransferTensorWidth n))
          (Reg (q1TransferTensorWidth n)) ℂ)
          (reflectionCompile (q1TransferTensorSteps n)) ψ)) :=
  q1_transfer_tensor_codes

private theorem check_q1_transfer_tensor_operator :
  ∀ n : ℕ,
    q1TransferTensorMatrix n =
      (reflectionProgramMatrix (q1TransferAccessSteps n) ⊗ₖ
        reflectionProgramMatrix (q1TransferAccessSteps n)).submatrix
          (q1TransferTensorSplit n) (q1TransferTensorSplit n) :=
  q1_transfer_tensor_operator

private theorem check_q1_transfer_tensor_frames :
  ∀ n : ℕ,
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1TransferTensorLeftFrame n) ∧
      Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1TransferTensorRightFrame n) :=
  q1_transfer_tensor_frames

private theorem check_q1_transfer_tensor_corner :
  ∀ n : ℕ,
    (q1TransferTensorLeftFrame n)ᴴ * q1TransferTensorMatrix n *
      q1TransferTensorRightFrame n =
        q1PeriodicReducedTransfer2D (q1TransferAccessNodes n) :=
  q1_transfer_tensor_corner

private theorem check_q1_transfer_tensor_block_encoding :
  ∀ n : ℕ,
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedTransfer2D (q1TransferAccessNodes n))
      (q1TransferTensorMatrix n) (q1TransferTensorLeftFrame n)
      (q1TransferTensorRightFrame n) 1 0 :=
  q1_transfer_tensor_block_encoding

-- The second word offsets every physical address; no tensor macro is emitted.
example : q1TransferTensorWidth 0 = 4 := rfl
example : q1TransferTensorWidth 1 = 8 := rfl
example : q1TransferTensorWidth 2 = 12 := rfl
example : q1TransferTensorCodes 0 = [.h 1, .h 0, .h 0, .h 3, .h 2, .h 2] := rfl
example : (q1TransferTensorCodes 1).length = 68 := by decide
example : (q1TransferTensorCodes 2).length = 134 := by
  simp only [q1TransferTensorCodes, List.length_append, List.length_map]
  have h : (q1TransferAccessCodes 2).length = 67 := by decide
  omega
example : finiteWordLegal (q1TransferTensorWidth 0) (q1TransferTensorCodes 0) = true := by
  decide
example : finiteWordLegal (q1TransferTensorWidth 1) (q1TransferTensorCodes 1) = true := by
  decide
example : finiteWordLegal (q1TransferTensorWidth 2) (q1TransferTensorCodes 2) = true := by
  decide

-- N=1 keeps all four physical fine nodes, including collided odd neighbours.
example (i j : Fin 2) :
    ((q1TransferTensorLeftFrame 0)ᴴ * q1TransferTensorMatrix 0 *
      q1TransferTensorRightFrame 0) (i,j) (0,0) = (1/2 : ℂ) := by
  rw [q1_transfer_tensor_corner]
  fin_cases i <;> fin_cases j <;>
    norm_num [q1TransferAccessNodes, q1PeriodicReducedTransfer2D,
      q1PeriodicInterpolation2D, q1GridInterpolation, Matrix.kronecker_apply]

-- Original N=2 physical even/even copy and wrapped odd/odd averaging rows.
example : ((q1TransferTensorLeftFrame 1)ᴴ * q1TransferTensorMatrix 1 *
    q1TransferTensorRightFrame 1) (2,0) (1,0) = (1/2 : ℂ) := by
  rw [q1_transfer_tensor_corner]
  norm_num [q1TransferAccessNodes, q1PeriodicReducedTransfer2D,
    q1PeriodicInterpolation2D, q1GridInterpolation, Matrix.kronecker_apply]

example : ((q1TransferTensorLeftFrame 1)ᴴ * q1TransferTensorMatrix 1 *
    q1TransferTensorRightFrame 1) (3,3) (0,0) = (1/8 : ℂ) := by
  rw [q1_transfer_tensor_corner]
  norm_num [q1TransferAccessNodes, q1PeriodicReducedTransfer2D,
    q1PeriodicInterpolation2D, q1GridInterpolation, Matrix.kronecker_apply]

-- N=4 distinguishes a non-neighbour from the periodic adjacent columns.
example : ((q1TransferTensorLeftFrame 2)ᴴ * q1TransferTensorMatrix 2 *
    q1TransferTensorRightFrame 2) (1,3) (3,3) = 0 := by
  rw [q1_transfer_tensor_corner]
  norm_num [q1TransferAccessNodes, q1PeriodicReducedTransfer2D,
    q1PeriodicInterpolation2D, q1GridInterpolation, Matrix.kronecker_apply]

-- A joint two-axis vector with relative phase i is not a product-state premise.
private noncomputable def jointCoarseWave : Fin 2 × Fin 2 → ℂ :=
  fun j => if j = (0,1) then 1 else if j = (1,0) then Complex.I else 0

example : (((q1TransferTensorLeftFrame 1)ᴴ * q1TransferTensorMatrix 1 *
    q1TransferTensorRightFrame 1).mulVec jointCoarseWave) =
    (q1PeriodicReducedTransfer2D 2).mulVec jointCoarseWave := by
  simpa only [q1TransferAccessNodes,Nat.reducePow] using
    congrArg (fun A => A.mulVec jointCoarseWave) (q1_transfer_tensor_corner 1)

-- The actual corner consumes G96's original zero-mode theorem in both directions.
example (n : ℕ) :
    ((q1TransferTensorLeftFrame n)ᴴ * q1TransferTensorMatrix n *
      q1TransferTensorRightFrame n).mulVec
        (q1PeriodicReducedConstant2D (q1TransferAccessNodes n)) =
          q1PeriodicReducedConstant2D (2*q1TransferAccessNodes n) ∧
    ((q1TransferTensorLeftFrame n)ᴴ * q1TransferTensorMatrix n *
      q1TransferTensorRightFrame n)ᴴ.mulVec
        (q1PeriodicReducedConstant2D (2*q1TransferAccessNodes n)) =
          q1PeriodicReducedConstant2D (q1TransferAccessNodes n) := by
  simpa only [q1_transfer_tensor_corner] using
    q1_periodic_reduced_transfer_2d_constant (q1TransferAccessNodes n)

#print axioms q1_transfer_tensor_resources
#print axioms q1_transfer_tensor_codes
#print axioms q1_transfer_tensor_operator
#print axioms q1_transfer_tensor_frames
#print axioms q1_transfer_tensor_corner
#print axioms q1_transfer_tensor_block_encoding

end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
