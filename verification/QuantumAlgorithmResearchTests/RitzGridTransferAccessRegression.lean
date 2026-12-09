import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TransferAccess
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
open scoped BigOperators
set_option autoImplicit false

local instance (n : ℕ) : NeZero (q1TransferAccessNodes n) :=
  ⟨(Nat.two_pow_pos n).ne'⟩

private theorem check_q1_transfer_access_frames :
  ∀ n : ℕ,
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1TransferAccessLeftFrame n) ∧
      Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1TransferAccessRightFrame n) :=
  q1_transfer_access_frames

private theorem check_q1_transfer_access_basis :
  ∀ (n : ℕ) (j : Fin (q1TransferAccessNodes n)),
    Run (1 : Matrix (Reg (q1TransferShiftWidth n))
      (Reg (q1TransferShiftWidth n)) ℂ)
      (reflectionCompile (q1TransferAccessSteps n))
      (Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n false false j)) =
    (1 / (Real.sqrt 2 : ℂ)) • Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n false false j) +
      (1 / (2 * (Real.sqrt 2 : ℂ))) •
        (Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n false true j) +
          Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n false true (q1TransferAccessPred n j)) +
          Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n true true j) -
          Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n true true (q1TransferAccessPred n j))) :=
  q1_transfer_access_basis

private theorem check_q1_transfer_access_corner :
  ∀ n : ℕ,
    (q1TransferAccessLeftFrame n)ᴴ * reflectionProgramMatrix (q1TransferAccessSteps n) *
      q1TransferAccessRightFrame n =
    (1 / (Real.sqrt 2 : ℂ)) • q1GridInterpolation (q1TransferAccessNodes n) :=
  q1_transfer_access_corner

private theorem check_q1_transfer_access_block_encoding :
  ∀ n : ℕ,
    Qatlib.Concepts.BlockEncoding.BlockEncoding
      ((1 / (Real.sqrt 2 : ℂ)) • q1GridInterpolation (q1TransferAccessNodes n))
      (reflectionProgramMatrix (q1TransferAccessSteps n))
      (q1TransferAccessLeftFrame n) (q1TransferAccessRightFrame n) 1 0 :=
  q1_transfer_access_block_encoding

private theorem check_q1_transfer_access_resources :
  ∀ n : ℕ,
    reflectionLegal (q1TransferAccessSteps n) ∧
    (q1TransferAccessSteps n).length = (if n = 0 then 3 else 33*n+1) ∧
    QueryCount (reflectionCompile (q1TransferAccessSteps n)) = 0 ∧
    GateCount (reflectionCompile (q1TransferAccessSteps n)) =
      (q1TransferAccessSteps n).length ∧
    reflectionProgramMatrix (q1TransferAccessSteps n) ∈
      Matrix.unitaryGroup (Reg (q1TransferShiftWidth n)) ℂ :=
  q1_transfer_access_resources

private theorem check_q1_transfer_access_codes :
  ∀ n : ℕ,
    finiteWordLegal (q1TransferShiftWidth n) (q1TransferAccessCodes n) = true ∧
    finiteCodeCircuit (q1TransferShiftWidth n) (q1TransferAccessCodes n) =
      reflectionCompile (q1TransferAccessSteps n) ∧
    (q1TransferAccessCodes n).length = (if n = 0 then 3 else 33*n+1) ∧
    QueryCount (finiteCodeCircuit (q1TransferShiftWidth n) (q1TransferAccessCodes n)) = 0 ∧
    GateCount (finiteCodeCircuit (q1TransferShiftWidth n) (q1TransferAccessCodes n)) =
      (q1TransferAccessCodes n).length ∧
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1TransferShiftWidth n)),
      finiteWordRun (q1TransferShiftWidth n) (q1TransferAccessCodes n) ψ =
        some (Run (1 : Matrix (Reg (q1TransferShiftWidth n))
          (Reg (q1TransferShiftWidth n)) ℂ)
          (reflectionCompile (q1TransferAccessSteps n)) ψ)) :=
  q1_transfer_access_codes

-- The degenerate grid executes three finite Hadamard tags, with no hidden
-- disappearance of the two cancelled control Hadamards from its gate budget.
example : q1TransferAccessCodes 0 = [.h 1, .h 0, .h 0] := rfl
example : (q1TransferAccessCodes 1).length = 34 := by decide
example : (q1TransferAccessCodes 2).length = 67 := by decide
example : finiteWordLegal (q1TransferShiftWidth 0) (q1TransferAccessCodes 0) = true := by
  decide
example : finiteWordLegal (q1TransferShiftWidth 1) (q1TransferAccessCodes 1) = true := by
  decide
example : finiteWordLegal (q1TransferShiftWidth 2) (q1TransferAccessCodes 2) = true := by
  decide

-- N=1 has two identical odd neighbours. Their amplitudes add, while the
-- complete failure component cancels. This consumes the actual finite interpreter.
example : finiteWordRun (q1TransferShiftWidth 0) (q1TransferAccessCodes 0)
    (Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode 0 false false 0)) =
    some ((1 / (Real.sqrt 2 : ℂ)) • Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode 0 false false 0) +
      (1 / (Real.sqrt 2 : ℂ)) • Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode 0 false true 0)) := by
  rw [(q1_transfer_access_codes 0).2.2.2.2.2,
    q1_transfer_access_basis]
  have hp : q1TransferAccessPred 0 (0 : Fin (q1TransferAccessNodes 0)) = 0 := by
    decide
  rw [hp]
  congr 1
  funext y
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

-- These entries use the original physical fine index 2*j+p. N=2 has
-- distinct odd neighbours; N=4 distinguishes wrap, direction, and zero entries.
example : ((q1TransferAccessLeftFrame 0)ᴴ *
    reflectionProgramMatrix (q1TransferAccessSteps 0) * q1TransferAccessRightFrame 0)
    1 0 = 1 / (Real.sqrt 2 : ℂ) := by
  rw [q1_transfer_access_corner]
  norm_num [q1TransferAccessNodes, q1GridInterpolation]

example : ((q1TransferAccessLeftFrame 1)ᴴ *
    reflectionProgramMatrix (q1TransferAccessSteps 1) * q1TransferAccessRightFrame 1)
    1 1 = 1 / (2 * (Real.sqrt 2 : ℂ)) := by
  rw [q1_transfer_access_corner]
  norm_num [q1TransferAccessNodes, q1GridInterpolation]

example : ((q1TransferAccessLeftFrame 2)ᴴ *
    reflectionProgramMatrix (q1TransferAccessSteps 2) * q1TransferAccessRightFrame 2)
    7 0 = 1 / (2 * (Real.sqrt 2 : ℂ)) := by
  rw [q1_transfer_access_corner]
  norm_num [q1TransferAccessNodes, q1GridInterpolation]

example : ((q1TransferAccessLeftFrame 2)ᴴ *
    reflectionProgramMatrix (q1TransferAccessSteps 2) * q1TransferAccessRightFrame 2)
    1 3 = 0 := by
  rw [q1_transfer_access_corner]
  norm_num [q1TransferAccessNodes, q1GridInterpolation]

example : ((q1TransferAccessLeftFrame 2)ᴴ *
    reflectionProgramMatrix (q1TransferAccessSteps 2) * q1TransferAccessRightFrame 2)
    2 1 = 1 / (Real.sqrt 2 : ℂ) := by
  rw [q1_transfer_access_corner]
  norm_num [q1TransferAccessNodes, q1GridInterpolation]

-- These two complete outputs distinguish wrap from non-wrap and retain the
-- negative failure amplitude rather than checking only a successful corner.
example : Run (1 : Matrix (Reg (q1TransferShiftWidth 2))
    (Reg (q1TransferShiftWidth 2)) ℂ)
    (reflectionCompile (q1TransferAccessSteps 2))
    (Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode 2 false false 0)) =
    (1 / (Real.sqrt 2 : ℂ)) • Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode 2 false false 0) +
      (1 / (2 * (Real.sqrt 2 : ℂ))) •
        (Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode 2 false true 0) +
          Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode 2 false true 3) +
          Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode 2 true true 0) -
          Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode 2 true true 3)) := by
  have hp : q1TransferAccessPred 2 (0 : Fin (q1TransferAccessNodes 2)) = 3 := by
    decide
  simpa only [hp] using q1_transfer_access_basis 2 0

example : Run (1 : Matrix (Reg (q1TransferShiftWidth 2))
    (Reg (q1TransferShiftWidth 2)) ℂ)
    (reflectionCompile (q1TransferAccessSteps 2))
    (Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode 2 false false 1)) =
    (1 / (Real.sqrt 2 : ℂ)) • Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode 2 false false 1) +
      (1 / (2 * (Real.sqrt 2 : ℂ))) •
        (Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode 2 false true 1) +
          Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode 2 false true 0) +
          Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode 2 true true 1) -
          Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode 2 true true 0)) := by
  have hp : q1TransferAccessPred 2 (1 : Fin (q1TransferAccessNodes 2)) = 0 := by
    decide
  simpa only [hp] using q1_transfer_access_basis 2 1

-- This complex wave contains the relative phases 1,i,-1,-i. The actual
-- workspace program's compressed action must preserve the assembled stencil.
example : (((q1TransferAccessLeftFrame 2)ᴴ *
    reflectionProgramMatrix (q1TransferAccessSteps 2) * q1TransferAccessRightFrame 2).mulVec
    q1Wave4) = (1 / (Real.sqrt 2 : ℂ)) • ((q1GridInterpolation 4).mulVec q1Wave4) := by
  rw [q1_transfer_access_corner]
  simpa only [q1TransferAccessNodes,Nat.reducePow] using
    Matrix.smul_mulVec (1 / (Real.sqrt 2 : ℂ)) (q1GridInterpolation 4) q1Wave4

private theorem transfer_run_sub (n : ℕ)
    (ψ φ : Qatlib.Foundations.PureStateMath.QState (Reg (q1TransferShiftWidth n))) :
    Run (1 : Matrix (Reg (q1TransferShiftWidth n)) (Reg (q1TransferShiftWidth n)) ℂ)
      (reflectionCompile (q1TransferAccessSteps n)) (ψ - φ) =
      Run 1 (reflectionCompile (q1TransferAccessSteps n)) ψ -
        Run 1 (reflectionCompile (q1TransferAccessSteps n)) φ := by
  simp only [run_reflectionCompile, ApplyGate, Matrix.mulVec_sub]

/-- A normalized alternating coarse state has zero odd success amplitude,
while the opposite-sign odd failure amplitudes remain in the actual output. -/
example :
    Run (1 : Matrix (Reg (q1TransferShiftWidth 1)) (Reg (q1TransferShiftWidth 1)) ℂ)
      (reflectionCompile (q1TransferAccessSteps 1))
      ((1 / (Real.sqrt 2 : ℂ)) •
        (Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode 1 false false 0) -
          Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode 1 false false 1))) =
    (1 / 2 : ℂ) •
      (Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode 1 false false 0) -
        Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode 1 false false 1) +
        Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode 1 true true 0) -
        Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode 1 true true 1)) := by
  have hp0 : q1TransferAccessPred 1 0 = 1 := by rfl
  have hp1 : q1TransferAccessPred 1 1 = 0 := by rfl
  have hr : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = (1/2 : ℂ) := by
    simp only [one_div]
    rw [← mul_inv, ← pow_two, sqrt2_sq]
  have hrt : (1 / (Real.sqrt 2 : ℂ)) *
      (1 / (2 * (Real.sqrt 2 : ℂ))) = (1/4 : ℂ) := by
    calc
      _ = (1/2 : ℂ) * ((1 / (Real.sqrt 2 : ℂ)) *
          (1 / (Real.sqrt 2 : ℂ))) := by
        simp only [one_div, mul_inv]
        ring
      _ = _ := by rw [hr]; norm_num
  rw [run_reflectionCompile_smul, transfer_run_sub,
    q1_transfer_access_basis 1 0, q1_transfer_access_basis 1 1, hp0, hp1]
  simp only [smul_sub, smul_add, smul_smul, hr, hrt]
  funext y
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring


#print axioms q1_transfer_access_frames
#print axioms q1_transfer_access_basis
#print axioms q1_transfer_access_corner
#print axioms q1_transfer_access_block_encoding
#print axioms q1_transfer_access_resources
#print axioms q1_transfer_access_codes

end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
