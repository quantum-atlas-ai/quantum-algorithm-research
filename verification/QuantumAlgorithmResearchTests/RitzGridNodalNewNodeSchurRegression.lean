import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeSchurStability
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.SpectralFilter.PhaseReadout
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
private theorem check_q1_nodal_new_node_schur_fourier :
∀ (N : ℕ) [NeZero N],
    (q1NodalNewNodeCoarseFourier N)ᴴ * q1NodalNewNodeSchur N *
      q1NodalNewNodeCoarseFourier N = q1NodalNewNodeSchurFourierFamily N ∧
    q1NodalNewNodeSchur N =
      (q1NodalNewNodeRitzLift N)ᴴ * q1NodalNewNodeFineStiffness N *
        q1NodalNewNodeRitzLift N :=
  q1_nodal_new_node_schur_fourier

private theorem check_q1_nodal_new_node_schur_block_inverse :
∀ (N : ℕ) [NeZero N],
    ‖q1NodalNewNodeLeftInverseFamily N‖ ≤ (3 : ℝ) ∧
    ∀ k : Fin N × Fin N,
      q1NodalNewNodeLeftInverseBlock N k * q1NodalNewNodeLiftFourierBlock N k = 1 ∧
      q1NodalRationalRitzBlock N k * q1NodalNewNodeFineSymbolBlock N k *
        q1NodalNewNodeLiftFourierBlock N k = q1NodalNewNodeLiftFourierBlock N k ∧
      q1NodalNewNodeLiftFourierBlock N k * q1NodalNewNodeLeftInverseBlock N k *
        q1NodalRationalRitzBlock N k = q1NodalRationalRitzBlock N k ∧
      q1NodalNewNodeSchurFourierBlock N k * q1NodalNewNodeSchurInverseBlock N k = 1 ∧
      q1NodalNewNodeSchurInverseBlock N k * q1NodalNewNodeSchurFourierBlock N k = 1 ∧
      q1NodalRationalRitzBlock N k =
        q1NodalNewNodeLiftFourierBlock N k * q1NodalNewNodeSchurInverseBlock N k *
          (q1NodalNewNodeLiftFourierBlock N k)ᴴ :=
  q1_nodal_new_node_schur_block_inverse

private theorem check_q1_nodal_new_node_schur_stability :
∀ (N : ℕ) [NeZero N],
    (q1NodalNewNodeSchur N).PosDef ∧
    IsUnit (q1NodalNewNodeSchur N) ∧
    q1NodalNewNodeSchur N * (q1NodalNewNodeSchur N)⁻¹ = 1 ∧
    (q1NodalNewNodeSchur N)⁻¹ * q1NodalNewNodeSchur N = 1 ∧
    (q1NodalNewNodeSchur N)⁻¹ = q1NodalNewNodeSchurInverseCandidate N ∧
    ‖q1NodalNewNodeSchur N‖ ≤ (4 : ℝ) ∧
    ‖(q1NodalNewNodeSchur N)⁻¹‖ ≤ (108 : ℝ) :=
  q1_nodal_new_node_schur_stability

private theorem check_q1_periodic_reduced_ritz_new_node_schur :
∀ (N : ℕ) [NeZero N],
    q1PeriodicReducedRitz2D N =
      q1NodalNewNodeRitzLift N * (q1NodalNewNodeSchur N)⁻¹ *
        (q1NodalNewNodeRitzLift N)ᴴ :=
  q1_periodic_reduced_ritz_new_node_schur

private theorem schur_block_one (i j : Fin 3) :
    q1NodalNewNodeSchurFourierBlock 1 (0,0) i j =
      (!![(8/3:ℂ),-4/3,-2/3; -4/3,8/3,-2/3; -2/3,-2/3,8/3]) i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [q1NodalNewNodeSchurFourierBlock,q1NodalNewNodeLiftFourierBlock,
      q1NodalNewNodeRationalLiftBlock,q1NodalNewNodeFineSymbolBlock,
      q1NodalNewNodeParitySign,q1DetailIndex,q1NodalNewNodeColumnPhase,
      q1NodalNewNodeColumnAngle,q1AliasCos,q1NodalAliasMu,q1NodalSignedCos,
      Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
private theorem schur_coarse_one : q1NodalNewNodeCoarseFourier 1=1 := by
  ext ⟨d,⟨j,l⟩⟩ ⟨e,⟨k,r⟩⟩
  fin_cases j; fin_cases l; fin_cases k; fin_cases r
  simp [q1NodalNewNodeCoarseFourier,qftMatrix_apply,
    Matrix.one_apply]

private theorem schur_original_one (a b : Q1NodalNewNodeCoords 1) :
    q1NodalNewNodeSchur 1 a b =
      (!![(8/3:ℂ),-4/3,-2/3; -4/3,8/3,-2/3; -2/3,-2/3,8/3]) a.1 b.1 := by
  have hs := (q1_nodal_new_node_schur_fourier 1).1
  rw [schur_coarse_one,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one] at hs
  rw [hs]
  have ha : a.2=(0,0) := Subsingleton.elim _ _
  have hb : b.2=(0,0) := Subsingleton.elim _ _
  simp only [q1NodalNewNodeSchurFourierFamily,ha,hb,ite_true]
  exact schur_block_one _ _

private noncomputable def schur_one_inverse :
    Matrix (Q1NodalNewNodeCoords 1) (Q1NodalNewNodeCoords 1) ℂ :=
  fun a b => (!![(5/8:ℂ),3/8,1/4; 3/8,5/8,1/4; 1/4,1/4,1/2]) a.1 b.1

private theorem schur_original_inverse_one :
    (q1NodalNewNodeSchur 1)⁻¹=schur_one_inverse := by
  apply Matrix.inv_eq_left_inv
  ext ⟨d,⟨j,l⟩⟩ ⟨e,⟨k,r⟩⟩
  fin_cases j; fin_cases l; fin_cases k; fin_cases r
  fin_cases d <;> fin_cases e <;>
    norm_num [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,
      schur_original_one,schur_one_inverse,Matrix.one_apply]

example : q1NodalNewNodeSchur 1 (0,(0,0)) (1,(0,0))=-(4/3:ℂ) := by
  have h := schur_original_one (0,(0,0)) (1,(0,0))
  norm_num at h ⊢
  exact h
example : (q1NodalNewNodeSchur 1)⁻¹ (0,(0,0)) (1,(0,0))=(3/8:ℂ) := by
  rw [schur_original_inverse_one]
  rfl


private theorem schur_cos3_neg : q1AliasCos 3 (2:Fin 3)=-(1/2:ℝ) := by
  change Real.cos (Real.pi*2/3)=-(1/2:ℝ)
  rw [show Real.pi*2/3=Real.pi-Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
private theorem schur_cos3_pos : q1AliasCos 3 (1:Fin 3)=(1/2:ℝ) := by
  norm_num [q1AliasCos,Real.cos_pi_div_three]
private theorem schur_n3_block :
    q1NodalNewNodeSchurFourierBlock 3 (2,1) 0 1 =
      (25/48:ℂ)*star (q1NodalNewNodeColumnPhase 3 (2,1) 0)*
        q1NodalNewNodeColumnPhase 3 (2,1) 1 := by
  norm_num [q1NodalNewNodeSchurFourierBlock,Matrix.mul_apply,
    Fintype.sum_prod_type,Fin.sum_univ_two,q1NodalNewNodeFineSymbolBlock,
    q1NodalNewNodeLiftFourierBlock,q1NodalNewNodeRationalLiftBlock,
    q1NodalNewNodeParitySign,q1DetailIndex,q1NodalNewNodeCouplingNumerator,
    q1NodalAliasV,q1NodalAliasG,q1NodalAliasMu,q1NodalSignedCos,
    schur_cos3_neg,schur_cos3_pos]
  ring
example : ((q1NodalNewNodeCoarseFourier 3)ᴴ*q1NodalNewNodeSchur 3*
    q1NodalNewNodeCoarseFourier 3) (0,(2,1)) (1,(2,1)) =
      (25/48:ℂ)*star (q1NodalNewNodeColumnPhase 3 (2,1) 0)*
        q1NodalNewNodeColumnPhase 3 (2,1) 1 := by
  rw [(q1_nodal_new_node_schur_fourier 3).1]
  change q1NodalNewNodeSchurFourierBlock 3 (2,1) 0 1=_
  exact schur_n3_block


example : (q1NodalNewNodeSchur 1).PosDef :=
  (q1_nodal_new_node_schur_stability 1).1
example : q1NodalNewNodeSchur 1*(q1NodalNewNodeSchur 1)⁻¹=1 ∧
    (q1NodalNewNodeSchur 1)⁻¹*q1NodalNewNodeSchur 1=1 := by
  have hs := q1_nodal_new_node_schur_stability 1
  exact ⟨hs.2.2.1,hs.2.2.2.1⟩
example : ‖q1NodalNewNodeSchur 1‖≤(4:ℝ) ∧
    ‖(q1NodalNewNodeSchur 1)⁻¹‖≤(108:ℝ) := by
  have hs := q1_nodal_new_node_schur_stability 1
  exact ⟨hs.2.2.2.2.2.1,hs.2.2.2.2.2.2⟩
example : q1PeriodicReducedRitz2D 1=
    q1NodalNewNodeRitzLift 1*(q1NodalNewNodeSchur 1)⁻¹*
      (q1NodalNewNodeRitzLift 1)ᴴ :=
  q1_periodic_reduced_ritz_new_node_schur 1
example : ‖q1NodalNewNodeLeftInverseFamily 1‖≤(3:ℝ) :=
  (q1_nodal_new_node_schur_block_inverse 1).1

example : (q1NodalNewNodeSchur 2).PosDef :=
  (q1_nodal_new_node_schur_stability 2).1
example : q1NodalNewNodeSchur 2*(q1NodalNewNodeSchur 2)⁻¹=1 ∧
    (q1NodalNewNodeSchur 2)⁻¹*q1NodalNewNodeSchur 2=1 := by
  have hs := q1_nodal_new_node_schur_stability 2
  exact ⟨hs.2.2.1,hs.2.2.2.1⟩
example : ‖q1NodalNewNodeSchur 2‖≤(4:ℝ) ∧
    ‖(q1NodalNewNodeSchur 2)⁻¹‖≤(108:ℝ) := by
  have hs := q1_nodal_new_node_schur_stability 2
  exact ⟨hs.2.2.2.2.2.1,hs.2.2.2.2.2.2⟩
example : q1PeriodicReducedRitz2D 2=
    q1NodalNewNodeRitzLift 2*(q1NodalNewNodeSchur 2)⁻¹*
      (q1NodalNewNodeRitzLift 2)ᴴ :=
  q1_periodic_reduced_ritz_new_node_schur 2
example : ‖q1NodalNewNodeLeftInverseFamily 2‖≤(3:ℝ) :=
  (q1_nodal_new_node_schur_block_inverse 2).1

example : (q1NodalNewNodeSchur 3).PosDef :=
  (q1_nodal_new_node_schur_stability 3).1
example : q1NodalNewNodeSchur 3*(q1NodalNewNodeSchur 3)⁻¹=1 ∧
    (q1NodalNewNodeSchur 3)⁻¹*q1NodalNewNodeSchur 3=1 := by
  have hs := q1_nodal_new_node_schur_stability 3
  exact ⟨hs.2.2.1,hs.2.2.2.1⟩
example : ‖q1NodalNewNodeSchur 3‖≤(4:ℝ) ∧
    ‖(q1NodalNewNodeSchur 3)⁻¹‖≤(108:ℝ) := by
  have hs := q1_nodal_new_node_schur_stability 3
  exact ⟨hs.2.2.2.2.2.1,hs.2.2.2.2.2.2⟩
example : q1PeriodicReducedRitz2D 3=
    q1NodalNewNodeRitzLift 3*(q1NodalNewNodeSchur 3)⁻¹*
      (q1NodalNewNodeRitzLift 3)ᴴ :=
  q1_periodic_reduced_ritz_new_node_schur 3
example : ‖q1NodalNewNodeLeftInverseFamily 3‖≤(3:ℝ) :=
  (q1_nodal_new_node_schur_block_inverse 3).1

-- The left inverse uses the ADJOINT of the negative input column phase.
example : q1NodalNewNodeLeftInverseBlock 2 (1,0) 1 (0,0)=Complex.I/2 := by
  norm_num [q1NodalNewNodeLeftInverseBlock,q1NodalNewNodeColumnPhaseDiagonal,
    q1NodalNewNodeParityHadamard,q1NodalNewNodeAmplitudeColumn,
    q1NodalNewNodeOldParityColumn,q1NodalNewNodeParitySign,q1DetailIndex,
    q1NodalNewNodeColumnPhase,q1NodalNewNodeColumnAngle,q1AliasCos,
    q1NodalAliasV,q1NodalSignedCos,Complex.exp_ofReal_mul_I,
    Matrix.mul_apply,Matrix.diagonal_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_succ]
  ring

#print axioms q1_nodal_new_node_schur_fourier
#print axioms q1_nodal_new_node_schur_block_inverse
#print axioms q1_nodal_new_node_schur_stability
#print axioms q1_periodic_reduced_ritz_new_node_schur
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
