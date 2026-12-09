import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassOriginalPorts
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassFreshDAccess
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassFreshJAccess
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassCoordinateAlias
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.BlockEncoding

namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker
set_option autoImplicit false
attribute [local irreducible] q1MassAmplitudeProgram q1NodalDirectEntryProgram
  q1NodalNewNodeEntryProgram q1NodalGreenEntryPrefix q1CosWordProgram

private theorem mo_compress_left {H O I A : Type*} [Fintype H] [Fintype O]
    [Fintype I] [Fintype A] (L : Matrix H O ℂ) (U : Matrix H H ℂ)
    (R : Matrix H I ℂ) (W : Matrix A O ℂ) :
    Qatlib.Concepts.Execution.WorkspaceCP.compress (L*Wᴴ) U R=W*Qatlib.Concepts.Execution.WorkspaceCP.compress L U R := by
  simp only [Qatlib.Concepts.Execution.WorkspaceCP.compress,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

private theorem mo_compress_both {H O A : Type*} [Fintype H] [Fintype O]
    [Fintype A] (L : Matrix H O ℂ) (U : Matrix H H ℂ) (W : Matrix A O ℂ) :
    Qatlib.Concepts.Execution.WorkspaceCP.compress (L*Wᴴ) U (L*Wᴴ)=W*Qatlib.Concepts.Execution.WorkspaceCP.compress L U L*Wᴴ := by
  simp only [Qatlib.Concepts.Execution.WorkspaceCP.compress,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

private theorem mo_norm_left {A O I : Type*} [Fintype A] [Fintype O]
    [Fintype I] [DecidableEq A] [DecidableEq O] [DecidableEq I]
    (W : Matrix A O ℂ) (B : Matrix O I ℂ) (hW : ‖W‖≤1) :
    ‖W*B‖≤‖B‖ := by
  calc
    _ ≤ ‖W‖*‖B‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1*‖B‖ := mul_le_mul_of_nonneg_right hW (norm_nonneg _)
    _ = _ := one_mul _

private theorem mo_norm_conjugate {G A : Type*} [Fintype G] [DecidableEq G]
    [Fintype A] [DecidableEq A] (W : Matrix G A ℂ) (B : Matrix A A ℂ)
    (hW : ‖W‖≤1) (hWH : ‖Wᴴ‖≤1) : ‖W*B*Wᴴ‖≤‖B‖ := by
  calc
    _ ≤ ‖W*B‖*‖Wᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖W‖*‖B‖)*‖Wᴴ‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1*‖B‖)*1 := mul_le_mul
      (mul_le_mul_of_nonneg_right hW (norm_nonneg _)) hWH (norm_nonneg _) (by simpa only [one_mul] using norm_nonneg B)
    _ = _ := by ring

private theorem mo_error_both {G A : Type*} [Fintype G] [DecidableEq G]
    [Fintype A] [DecidableEq A] (W : Matrix G A ℂ) (F C : Matrix A A ℂ)
    (D C' : Matrix G G ℂ) (κ ε : ℝ)
    (hκ : 0≤κ) (hW : ‖W‖≤1) (hWH : ‖Wᴴ‖≤1)
    (hD : D=κ • (W*F*Wᴴ)) (hC : C'=W*C*Wᴴ)
    (he : ‖F-(128:ℝ) • C‖≤ε) :
    ‖D-(128*κ) • C'‖≤κ*ε := by
  have hid : D-(128*κ) • C'=κ • (W*(F-(128:ℝ) • C)*Wᴴ) := by
    rw [hD,hC]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,smul_sub,
      smul_smul,mul_comm (128:ℝ) κ]
  rw [hid,norm_smul,Real.norm_of_nonneg hκ]
  exact mul_le_mul_of_nonneg_left ((mo_norm_conjugate W _ hW hWH).trans he) hκ

private theorem mo_coarse_unitary (N : ℕ) [NeZero N] :
    (q1NodalNewNodeCoarseFourier N)ᴴ*q1NodalNewNodeCoarseFourier N=1 ∧
      q1NodalNewNodeCoarseFourier N*(q1NodalNewNodeCoarseFourier N)ᴴ=1 := by
  have he : q1NodalNewNodeCoarseFourier N=
      (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (QFTMatrix N ⊗ₖ QFTMatrix N) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    simp only [q1NodalNewNodeCoarseFourier,Matrix.kronecker_apply,Matrix.one_apply]
    split_ifs <;> simp
  have hq := q1_grid_fourier_unitary N
  constructor <;> simp only [he,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ←Matrix.mul_kronecker_mul,hq.1,hq.2,Matrix.one_mul,Matrix.one_kronecker_one]

private theorem mo_original_D (n : ℕ) :
    q1PeriodicRitz2D (2^n)=q1RitzMeshScale (2^n) •
      (q1MassCoordinateAliasToFine (2^n)*q1MassFreshDTarget n*
        (q1MassCoordinateAliasToFine (2^n))ᴴ) := by
  have h := (q1_mass_coordinate_alias_transport (2^n)).2.2.2.2
  unfold q1MassCoordinateAliasDiagonal at h
  unfold q1MassFreshDTarget q1MassAmplitudeFamily
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  simp only [Matrix.mul_assoc] at h ⊢
  exact h

private theorem mo_original_J (n : ℕ) :
    q1MassNewNodeRitzLift (2^n)=q1NodalNewNodeMesh (2^n) •
      (q1MassCoordinateAliasToFine (2^n)*q1MassFreshJTarget n) := by
  have h := congrArg (fun X : Matrix (Fin (2*2^n) × Fin (2*2^n))
    (Q1NodalNewNodeCoords (2^n)) ℂ => X*(q1NodalNewNodeCoarseFourier (2^n))ᴴ)
    (q1_mass_coordinate_alias_transport (2^n)).2.2.2.1
  unfold q1MassCoordinateAliasDiagonal at h
  unfold q1MassFreshJTarget q1MassAmplitudeFamily
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  simp only [Matrix.mul_assoc,(mo_coarse_unitary (2^n)).2,
    Matrix.mul_one,Matrix.smul_mul] at h ⊢
  exact h

private theorem mo_error_left {G A I : Type*} [Fintype G] [DecidableEq G]
    [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    (W : Matrix G A ℂ) (F C : Matrix A I ℂ) (D C' : Matrix G I ℂ)
    (h ε : ℝ) (hh : 0≤h) (hW : ‖W‖≤1)
    (hD : D=h • (W*F)) (hC : C'=W*C)
    (he : ‖F-(128:ℝ) • C‖≤ε) :
    ‖D-(128*h) • C'‖≤h*ε := by
  have hid : D-(128*h) • C'=h • (W*(F-(128:ℝ) • C)) := by
    rw [hD,hC]
    simp only [Matrix.mul_sub,Matrix.mul_smul,smul_sub,smul_smul,mul_comm (128:ℝ) h]
  rw [hid,norm_smul,Real.norm_of_nonneg hh]
  exact mul_le_mul_of_nonneg_left ((mo_norm_left W _ hW).trans he) hh


/-- The unchanged paid words access the original mass Ritz D and its independently
assembled rectangular lift, between literal ports, with each mesh factor once. -/
theorem q1_mass_original_access_block_encodings :
∀ n p : ℕ,
  Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicRitz2D (2^n))
    (reflectionProgramMatrix (q1MassFreshDSteps n p))
    (q1MassOriginalDFrame n p) (q1MassOriginalDFrame n p)
    (128*q1RitzMeshScale (2^n)) (q1RitzMeshScale (2^n)/(2:ℝ)^p) ∧
  Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassNewNodeRitzLift (2^n))
    (reflectionProgramMatrix (q1MassFreshJSteps n p))
    (q1MassOriginalJLeftFrame n p) (q1MassFreshJRightFrame n p)
    (128*q1NodalNewNodeMesh (2^n)) (q1NodalNewNodeMesh (2^n)/(2:ℝ)^p) := by
  intro n p
  let A := q1MassCoordinateAliasToFine (2^n)
  have ha := q1_mass_coordinate_alias_transport (2^n)
  have hA : ‖A‖≤1 := isometry_norm_le ha.1
  have hAH : ‖Aᴴ‖≤1 := isometry_norm_le (by
    change (Aᴴ)ᴴ*Aᴴ=1
    simpa only [Matrix.conjTranspose_conjTranspose] using ha.2.1)
  have hp := q1_mass_original_access_ports n p
  have hd := (q1_mass_fresh_D_access n p).1
  have hj := (q1_mass_fresh_J_access n p).1
  have hk : 0<q1RitzMeshScale (2^n) := by unfold q1RitzMeshScale; positivity
  have hh : 0<q1NodalNewNodeMesh (2^n) := by unfold q1NodalNewNodeMesh; positivity
  constructor
  · refine ⟨hd.unitary,hp.2.2.1,hp.2.2.1,mul_pos (by norm_num) hk,by positivity,?_⟩
    have hc : Qatlib.Concepts.Execution.WorkspaceCP.compress (q1MassOriginalDFrame n p)
        (reflectionProgramMatrix (q1MassFreshDSteps n p)) (q1MassOriginalDFrame n p)=
        A*Qatlib.Concepts.Execution.WorkspaceCP.compress (q1MassFreshDFrame n p)
          (reflectionProgramMatrix (q1MassFreshDSteps n p)) (q1MassFreshDFrame n p)*Aᴴ := by
      rw [hp.1]
      exact mo_compress_both _ _ A
    have he := mo_error_both A (q1MassFreshDTarget n)
      (Qatlib.Concepts.Execution.WorkspaceCP.compress (q1MassFreshDFrame n p)
        (reflectionProgramMatrix (q1MassFreshDSteps n p)) (q1MassFreshDFrame n p))
      (q1PeriodicRitz2D (2^n))
      (Qatlib.Concepts.Execution.WorkspaceCP.compress (q1MassOriginalDFrame n p)
        (reflectionProgramMatrix (q1MassFreshDSteps n p)) (q1MassOriginalDFrame n p))
      (q1RitzMeshScale (2^n)) (1/(2:ℝ)^p) hk.le hA hAH
      (mo_original_D n) hc hd.error_le
    simpa only [mul_one_div] using he
  · refine ⟨hj.unitary,hp.2.2.2.1,hp.2.2.2.2.1,
      mul_pos (by norm_num) hh,by positivity,?_⟩
    have hc : Qatlib.Concepts.Execution.WorkspaceCP.compress (q1MassOriginalJLeftFrame n p)
        (reflectionProgramMatrix (q1MassFreshJSteps n p)) (q1MassFreshJRightFrame n p)=
        A*Qatlib.Concepts.Execution.WorkspaceCP.compress (q1MassFreshJFamilyFrame n p)
          (reflectionProgramMatrix (q1MassFreshJSteps n p)) (q1MassFreshJRightFrame n p) := by
      rw [hp.2.1]
      exact mo_compress_left _ _ _ A
    have he := mo_error_left A (q1MassFreshJTarget n)
      (Qatlib.Concepts.Execution.WorkspaceCP.compress (q1MassFreshJFamilyFrame n p)
        (reflectionProgramMatrix (q1MassFreshJSteps n p)) (q1MassFreshJRightFrame n p))
      (q1MassNewNodeRitzLift (2^n))
      (Qatlib.Concepts.Execution.WorkspaceCP.compress (q1MassOriginalJLeftFrame n p)
        (reflectionProgramMatrix (q1MassFreshJSteps n p)) (q1MassFreshJRightFrame n p))
      (q1NodalNewNodeMesh (2^n)) (1/(2:ℝ)^p) hh.le hA
      (mo_original_J n) hc hj.error_le
    simpa only [mul_one_div] using he

end QuantumAlgorithmResearch.RitzQuantumAccess
