import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseReadout
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Known-basis compilation back to the original ordinary oracle

A conjugated oracle is not an additional access primitive. Each such query is
expanded into known B, one ordinary U, and known B-adjoint. This compiler is
applied to the actual five-phase program, preserving every random-record cost.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def fiveBasisCompile (B : Matrix I I ℂ) : Circuit I → Circuit I
  | [] => []
  | .gate G :: c => .gate G :: fiveBasisCompile B c
  | .query :: c => [.gate B, .query, .gate B.conjTranspose] ++ fiveBasisCompile B c

/-- Every conjugated query is implemented by exactly one original ordinary query. -/
theorem five_basis_compile_queries (B : Matrix I I ℂ) (c : Circuit I) :
    QueryCount (fiveBasisCompile B c) = QueryCount c := by
  induction c with
  | nil => rfl
  | cons s c ih => cases s <;> simp [fiveBasisCompile, ih]

/-- This is an execution equality, not a free-oracle substitution assumption. -/
theorem five_basis_compile_run (B U : Matrix I I ℂ) (c : Circuit I) (psi : Qatlib.Foundations.PureStateMath.QState I) :
    Run U (fiveBasisCompile B c) psi = Run (B.conjTranspose * U * B) c psi := by
  induction c generalizing psi with
  | nil => rfl
  | cons s c ih =>
    cases s <;> simp only [fiveBasisCompile, Run, List.cons_append, List.nil_append, ih]
    simp only [ApplyGate, Matrix.mulVec_mulVec, Matrix.mul_assoc]

theorem five_basis_compile_unitary (B : Matrix I I ℂ)
    (hB : B ∈ Matrix.unitaryGroup I ℂ) (c : Circuit I) (hc : IsUnitaryCircuit c) :
    IsUnitaryCircuit (fiveBasisCompile B c) := by
  induction c with
  | nil => exact isUnitaryCircuit_nil
  | cons s c ih =>
    cases s with
    | gate G =>
      exact (isUnitaryCircuit_gate _ _).mpr
        ⟨(isUnitaryCircuit_gate _ _).mp hc |>.1, ih ((isUnitaryCircuit_gate _ _).mp hc).2⟩
    | query =>
      simp only [fiveBasisCompile, List.cons_append, List.nil_append,
        isUnitaryCircuit_gate, isUnitaryCircuit_query]
      exact ⟨hB, Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hB, ih ((isUnitaryCircuit_query _).mp hc)⟩

private theorem five_basis_conjugate_unitary (B U : Matrix I I ℂ)
    (hB : B ∈ Matrix.unitaryGroup I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    B.conjTranspose * U * B ∈ Matrix.unitaryGroup I ℂ :=
  (Matrix.unitaryGroup I ℂ).mul_mem
    ((Matrix.unitaryGroup I ℂ).mul_mem (Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hB) hU) hB

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped BigOperators
variable {d : ℕ}

/-- Joint mass uses the expanded program against original U, never a free conjugated oracle. -/
noncomputable def fiveBasisJointMass (B U U0 : Matrix (Fin d) (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (q : ℕ) (axis : Bool) (r : FivePhaseRecord q) (b : Bool) : ℝ :=
  ((5 : ℝ)⁻¹)^q * instrumentProb
    (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM (Qatlib.Foundations.PureStateMath.Ket p) (Qatlib.Foundations.PureStateMath.Ket m) (normalized_ket p) (normalized_ket m)
      (by simp [inner_ket_ket, hpm]) axis))
    (outerProduct (Run U (fiveBasisCompile B
      (fivePhasePreparedCircuit (B.conjTranspose * U0 * B) p m zero psi q r)) (Qatlib.Foundations.PureStateMath.Ket zero))) b

/-- Readout transport is proved after expanding every original-oracle call. -/
theorem five_basis_joint_transport (B U U0 : Matrix (Fin d) (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (q : ℕ) (axis b : Bool) (r : FivePhaseRecord q) :
    fiveBasisJointMass B U U0 p m zero hpm psi q axis r b =
      fivePhaseJointMass (B.conjTranspose * U * B) (B.conjTranspose * U0 * B)
        p m zero hpm psi q axis r b := by
  simp only [fiveBasisJointMass, fivePhaseJointMass, five_basis_compile_run]

/-- No query overhead is hidden in the change of known basis. -/
theorem five_basis_prepared_queries (B U0 : Matrix (Fin d) (Fin d) ℂ)
    (p m zero : Fin d) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (q : ℕ) (r : FivePhaseRecord q) :
    QueryCount (fiveBasisCompile B
      (fivePhasePreparedCircuit (B.conjTranspose * U0 * B) p m zero psi q r)) = q := by
  rw [five_basis_compile_queries, five_phase_prepared_queries]

/-- Exact known-basis relative phase from actual ordinary-U Born records. -/
theorem five_basis_ramsey_mean (B U U0 : Matrix (Fin d) (Fin d) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (q : ℕ) (axis : Bool) :
    2 * (∑ r, fiveBasisJointMass B U U0 p m zero hpm (fivePhaseInput p m) q axis r true) - 1 =
      fivePhaseQuadrature axis
        (((B.conjTranspose * (U0.conjTranspose * U) * B) p p *
          star ((B.conjTranspose * (U0.conjTranspose * U) * B) m m))^q) := by
  simp_rw [five_basis_joint_transport]
  change 2 * fivePhaseOutcomeMass _ _ p m zero hpm (fivePhaseInput p m) q axis true - 1 = _
  rw [five_phase_ramsey_mean _ _ (five_basis_conjugate_unitary B U hB hU)
    (five_basis_conjugate_unitary B U0 hB hU0)]
  have hBB : B * B.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp hB
  have hr : (B.conjTranspose * U0 * B).conjTranspose * (B.conjTranspose * U * B) =
      B.conjTranspose * (U0.conjTranspose * U) * B := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = B.conjTranspose * U0.conjTranspose * (B * B.conjTranspose) * U * B := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hBB]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hr]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped BigOperators
variable {d : ℕ}

/-- The known-basis physical law retains every random record and both outcomes. -/
theorem five_basis_joint_sum (B U U0 : Matrix (Fin d) (Fin d) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (q : ℕ) (axis : Bool) :
    (∑ r, ∑ b, fiveBasisJointMass B U U0 p m zero hpm psi q axis r b) = 1 := by
  simp_rw [five_basis_joint_transport]
  exact five_phase_joint_sum _ _ (five_basis_conjugate_unitary B U hB hU)
    (five_basis_conjugate_unitary B U0 hB hU0) p m zero hpm psi hpsi q axis

/-- All inserted gates are known unitary matrices, not access to another unknown oracle. -/
theorem five_basis_prepared_unitary (B U0 : Matrix (Fin d) (Fin d) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (q : ℕ) (r : FivePhaseRecord q) :
    IsUnitaryCircuit (fiveBasisCompile B
      (fivePhasePreparedCircuit (B.conjTranspose * U0 * B) p m zero psi q r)) :=
  five_basis_compile_unitary B hB _ (five_phase_prepared_unitary _
    (five_basis_conjugate_unitary B U0 hB hU0) p m zero psi hpsi q r)

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
