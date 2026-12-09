import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalQFT
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.Execution.WorkspaceCP

namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false

private theorem check_q1_nodal_qft_resources :
  ∀ n : ℕ,
    reflectionLegal (q1NodalQFTSteps n) ∧
    reflectionLegal (q1NodalQFTAdjointSteps n) ∧
    reflectionProgramMatrix (q1NodalQFTSteps n) ∈
      Matrix.unitaryGroup (Reg (q1NodalQFTWidth n)) ℂ ∧
    (q1NodalQFTSteps n).length = 2*q1LSBQFTGateBudget (n+1) ∧
    (q1NodalQFTAdjointSteps n).length = 2*q1LSBQFTGateBudget (n+1) ∧
    GateCount (reflectionCompile (q1NodalQFTSteps n)) = 2*q1LSBQFTGateBudget (n+1) ∧
    GateCount (reflectionCompile (q1NodalQFTAdjointSteps n)) = 2*q1LSBQFTGateBudget (n+1) ∧
    QueryCount (reflectionCompile (q1NodalQFTSteps n)) = 0 ∧
    QueryCount (reflectionCompile (q1NodalQFTAdjointSteps n)) = 0 ∧
    2*q1LSBQFTGateBudget (n+1) ≤ 5*(n+1)^2 :=
  q1_nodal_qft_resources

private theorem check_q1_nodal_qft_full_operator :
  ∀ n : ℕ,
    reflectionProgramMatrix (q1NodalQFTSteps n) =
      (q1LSBQFTTarget (n+1) ⊗ₖ q1LSBQFTTarget (n+1)).submatrix
        (q1NodalQFTSplit n) (q1NodalQFTSplit n) ∧
    reflectionProgramMatrix (q1NodalQFTAdjointSteps n) =
      (reflectionProgramMatrix (q1NodalQFTSteps n))ᴴ :=
  q1_nodal_qft_full_operator

private theorem check_q1_nodal_qft_original_W :
  ∀ n : ℕ,
    (∀ a : Q1AliasCoords (2^n),
      q1NodalQFTAliasWord n a =
        q1NodalQFTNodeWord n (q1NodalAliasIndex2D (2^n) a)) ∧
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalQFTNodeFrame n) ∧
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalQFTAliasFrame n) ∧
    reflectionProgramMatrix (q1NodalQFTSteps n) * q1NodalQFTAliasFrame n =
      q1NodalQFTNodeFrame n * q1NodalAliasFourier2D (2^n) ∧
    reflectionProgramMatrix (q1NodalQFTAdjointSteps n) * q1NodalQFTNodeFrame n =
      q1NodalQFTAliasFrame n * (q1NodalAliasFourier2D (2^n))ᴴ ∧
    (q1NodalQFTNodeFrame n)ᴴ * reflectionProgramMatrix (q1NodalQFTSteps n) *
      q1NodalQFTAliasFrame n = q1NodalAliasFourier2D (2^n) :=
  q1_nodal_qft_original_W

private theorem check_q1_nodal_qft_lift :
  ∀ (n L : ℕ) (e : Fin (q1NodalQFTWidth n) ↪ Fin L) (s : Reg L),
    reflectionLegal (q1NodalQFTLiftSteps n e) ∧
    reflectionLegal (q1NodalQFTLiftAdjointSteps n e) ∧
    q1NodalQFTLiftAdjointSteps n e =
      (q1NodalQFTAdjointSteps n).map (knownWireGateMap e) ∧
    GateCount (reflectionCompile (q1NodalQFTLiftSteps n e)) =
      2*q1LSBQFTGateBudget (n+1) ∧
    GateCount (reflectionCompile (q1NodalQFTLiftAdjointSteps n e)) =
      2*q1LSBQFTGateBudget (n+1) ∧
    QueryCount (reflectionCompile (q1NodalQFTLiftSteps n e)) = 0 ∧
    QueryCount (reflectionCompile (q1NodalQFTLiftAdjointSteps n e)) = 0 ∧
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalQFTLiftNodeFrame n e s) ∧
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalQFTLiftAliasFrame n e s) ∧
    reflectionProgramMatrix (q1NodalQFTLiftSteps n e) * q1NodalQFTLiftAliasFrame n e s =
      q1NodalQFTLiftNodeFrame n e s * q1NodalAliasFourier2D (2^n) ∧
    reflectionProgramMatrix (q1NodalQFTLiftAdjointSteps n e) *
        q1NodalQFTLiftNodeFrame n e s =
      q1NodalQFTLiftAliasFrame n e s * (q1NodalAliasFourier2D (2^n))ᴴ :=
  q1_nodal_qft_lift

example : q1NodalQFTWidth 0=2 := rfl
example : q1NodalQFTWidth 2=6 := rfl
example : q1NodalQFTSteps 0 = [.inl (⟨0,by decide⟩,Hadamard),
    .inl (⟨1,by decide⟩,Hadamard)] := rfl
example : (q1NodalQFTSteps 1).length=20 := rfl
-- Alias bit is the highest wire, independently of the nodal parity bit.
example : q1NodalQFTAliasWord 1 ((1,0),(0,0)) ⟨0,by decide⟩=false := by decide
example : q1NodalQFTAliasWord 1 ((1,0),(0,0)) ⟨1,by decide⟩=true := by decide
example : q1NodalQFTAliasWord 2 ((1,0),(0,0)) ⟨0,by decide⟩=false := by decide
example : q1NodalQFTAliasWord 2 ((1,0),(0,0)) ⟨2,by decide⟩=true := by decide
example : q1NodalQFTNodeWord 2 ((4:Fin 8),0) ⟨0,by decide⟩=false := by decide
example : q1NodalQFTNodeWord 2 ((4:Fin 8),0) ⟨2,by decide⟩=true := by decide

private theorem qft_four_root : primRoot 4 = Complex.I := by
  calc
    primRoot 4 = Complex.exp ((Real.pi : ℂ)/2*Complex.I) := by
      unfold primRoot
      apply congrArg Complex.exp
      push_cast
      ring
    _ = Complex.I := Complex.exp_pi_div_two_mul_I


private theorem nodal_W_phase : q1NodalAliasFourier2D 2 (1,0) ((1,0),(1,0)) =
    -Complex.I/4 := by
  change QFTMatrix 4 1 3 * QFTMatrix 4 0 0 = _
  norm_num [QFTMatrix,qft_four_root]
  ring

-- Actual paid two-axis word, linked to the pre-existing W at a nonreal alias.
example : ((q1NodalQFTNodeFrame 1)ᴴ * reflectionProgramMatrix (q1NodalQFTSteps 1) *
    q1NodalQFTAliasFrame 1) (1,0) ((1,0),(1,0)) = -Complex.I/4 := by
  rw [(q1_nodal_qft_original_W 1).2.2.2.2.2]
  exact nodal_W_phase

example (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1NodalQFTWidth 1))) :
    Run (1 : Matrix (Reg (q1NodalQFTWidth 1)) (Reg (q1NodalQFTWidth 1)) ℂ)
      (reflectionCompile (q1NodalQFTSteps 1 ++ q1NodalQFTAdjointSteps 1)) ψ = ψ := by
  have hu := (q1_nodal_qft_resources 1).2.2.1
  have hi : (reflectionProgramMatrix (q1NodalQFTSteps 1))ᴴ *
      reflectionProgramMatrix (q1NodalQFTSteps 1) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hu
  rw [run_reflectionCompile, reflectionProgramMatrix_append,
    (q1_nodal_qft_full_operator 1).2, hi]
  simp [ApplyGate]

example : GateCount (reflectionCompile
    (q1NodalQFTSteps 0 ++ q1NodalQFTAdjointSteps 0)) = 4 := by
  rw [gateCount_reflectionCompile,List.length_append,
    show (q1NodalQFTAdjointSteps 0).length=(q1NodalQFTSteps 0).length from
      reflectionAdjoint_length _]
  rfl

#print axioms q1_nodal_qft_resources
#print axioms q1_nodal_qft_full_operator
#print axioms q1_nodal_qft_original_W
#print axioms q1_nodal_qft_lift

end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
