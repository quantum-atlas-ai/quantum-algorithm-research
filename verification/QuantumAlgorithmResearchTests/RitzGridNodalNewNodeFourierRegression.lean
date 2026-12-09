import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeFourier
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
set_option backward.isDefEq.respectTransparency false
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false
private theorem check_q1_nodal_new_node_frame_fourier :
  ∀ (N : ℕ) [NeZero N],
    (q1NodalAliasFourier2D N)ᴴ * q1NodalNewNodeFrame N *
      q1NodalNewNodeCoarseFourier N =
      (q1NodalNewNodeMesh N : ℂ) • q1NodalNewNodeFrameFourierFamily N :=
  q1_nodal_new_node_frame_fourier

private theorem check_q1_nodal_new_node_lift_fourier :
  ∀ (N : ℕ) [NeZero N],
    (q1NodalAliasFourier2D N)ᴴ * q1NodalNewNodeRitzLift N *
      q1NodalNewNodeCoarseFourier N =
      (q1NodalNewNodeMesh N : ℂ) • q1NodalNewNodeLiftFourierFamily N :=
  q1_nodal_new_node_lift_fourier

private theorem check_q1_nodal_new_node_lift_norm :
  ∀ (N : ℕ) [NeZero N],
    ‖q1NodalNewNodeRitzLift N‖ ≤ 7*q1NodalNewNodeMesh N :=
  q1_nodal_new_node_lift_norm


example : q1NodalNewNodeIndex 1 (0,(0,0))=(0,1) := rfl
example : q1NodalNewNodeIndex 1 (1,(0,0))=(1,0) := rfl
example : q1NodalNewNodeIndex 1 (2,(0,0))=(1,1) := rfl
example : q1NodalNewNodeFrame 1 (0,0) (0,(0,0))=-(1/8:ℂ) := by
  norm_num [q1NodalNewNodeFrame,q1NodalNewNodeMesh,q1NodalMeanFreeProjector2D,
    q1PeriodicReducedConstant2D,q1NodalNewNodeInclusion,q1NodalNewNodeIndex,
    q1DetailIndex,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
example : q1NodalNewNodeFrame 1 (0,1) (0,(0,0))=(3/8:ℂ) := by
  norm_num [q1NodalNewNodeFrame,q1NodalNewNodeMesh,q1NodalMeanFreeProjector2D,
    q1PeriodicReducedConstant2D,q1NodalNewNodeInclusion,q1NodalNewNodeIndex,
    q1DetailIndex,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
private theorem newnode_green_one : q1PeriodicReducedGreen2D 1=0 := by
  have he : q1PeriodicEnergyGreen2D 1=0 := by
    ext i j
    have hi : i=(0,0) := Subsingleton.elim _ _
    have hj : j=(0,0) := Subsingleton.elim _ _
    simp [q1PeriodicEnergyGreen2D,hi,hj,Matrix.diagonal]
  simp [q1PeriodicReducedGreen2D,q1PeriodicGreen2D,he]
private theorem newnode_j_one : q1NodalNewNodeRitzLift 1=q1NodalNewNodeFrame 1 := by
  simp [q1NodalNewNodeRitzLift,newnode_green_one]
-- The original assembled J has a nonzero old-node component in mean-zero gauge.
example : q1NodalNewNodeRitzLift 1 (0,0) (0,(0,0))=-(1/8:ℂ) := by
  rw [newnode_j_one]
  norm_num [q1NodalNewNodeFrame,q1NodalNewNodeMesh,q1NodalMeanFreeProjector2D,
    q1PeriodicReducedConstant2D,q1NodalNewNodeInclusion,q1NodalNewNodeIndex,
    q1DetailIndex,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
example : q1NodalNewNodeRitzLift 1 (0,1) (0,(0,0))=(3/8:ℂ) := by
  rw [newnode_j_one]
  norm_num [q1NodalNewNodeFrame,q1NodalNewNodeMesh,q1NodalMeanFreeProjector2D,
    q1PeriodicReducedConstant2D,q1NodalNewNodeInclusion,q1NodalNewNodeIndex,
    q1DetailIndex,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]


private theorem newnode_cos3_neg : q1AliasCos 3 (2:Fin 3)=-(1/2:ℝ) := by
  change Real.cos (Real.pi*2/3)=-(1/2:ℝ)
  rw [show Real.pi*2/3=Real.pi-Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
private theorem newnode_cos3_pos : q1AliasCos 3 (1:Fin 3)=(1/2:ℝ) := by
  norm_num [q1AliasCos,Real.cos_pi_div_three]
private theorem newnode_family_two :
    (((q1NodalNewNodeMesh 2:ℂ) • q1NodalNewNodeLiftFourierFamily 2)
      ((0,0),(1,0)) (1,(1,0)))=-(Complex.I/8) := by
  norm_num [q1NodalNewNodeMesh,q1NodalNewNodeLiftFourierFamily,
    q1NodalNewNodeLiftFourierBlock,q1NodalNewNodeRationalLiftBlock,
    q1NodalNewNodeParitySign,q1NodalNewNodeCouplingNumerator,
    q1NodalNewNodeColumnPhase,q1NodalNewNodeColumnAngle,q1DetailIndex,
    q1AliasCos,q1NodalAliasV,q1NodalSignedCos,q1NodalAliasG,
    Complex.exp_ofReal_mul_I]
  ring
private theorem newnode_exp_neg_pi :
    Complex.exp (-( (Real.pi:ℂ)*3)/3*Complex.I)= -1 := by
  rw [show -( (Real.pi:ℂ)*3)/3*Complex.I=(((-Real.pi:ℝ):ℂ)*Complex.I) by
    push_cast; ring,Complex.exp_ofReal_mul_I]
  norm_num
private theorem newnode_family_three_last :
    (((q1NodalNewNodeMesh 3:ℂ) • q1NodalNewNodeLiftFourierFamily 3)
      ((0,0),(2,1)) (2,(2,1)))=-(1/12:ℂ) := by
  norm_num [q1NodalNewNodeMesh,q1NodalNewNodeLiftFourierFamily,
    q1NodalNewNodeLiftFourierBlock,q1NodalNewNodeRationalLiftBlock,
    q1NodalNewNodeParitySign,q1NodalNewNodeCouplingNumerator,
    q1NodalNewNodeColumnPhase,q1NodalNewNodeColumnAngle,q1DetailIndex,
    q1NodalAliasV,q1NodalSignedCos,q1NodalAliasG,
    newnode_cos3_neg,newnode_cos3_pos,Complex.exp_ofReal_mul_I,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  rw [newnode_exp_neg_pi]
  norm_num
private theorem newnode_rational_three_0 :
    q1NodalNewNodeRationalLiftBlock 3 (2,1) (0,0) 0=(13/32:ℝ) := by
  norm_num [q1NodalNewNodeRationalLiftBlock,q1NodalNewNodeParitySign,
    q1NodalNewNodeCouplingNumerator,q1DetailIndex,q1NodalAliasV,
    q1NodalSignedCos,q1NodalAliasG,newnode_cos3_neg,newnode_cos3_pos]
private theorem newnode_rational_three_1 :
    q1NodalNewNodeRationalLiftBlock 3 (2,1) (0,0) 1=(19/32:ℝ) := by
  norm_num [q1NodalNewNodeRationalLiftBlock,q1NodalNewNodeParitySign,
    q1NodalNewNodeCouplingNumerator,q1DetailIndex,q1NodalAliasV,
    q1NodalSignedCos,q1NodalAliasG,newnode_cos3_neg,newnode_cos3_pos]
private theorem newnode_family_three_0 :
    (((q1NodalNewNodeMesh 3:ℂ) • q1NodalNewNodeLiftFourierFamily 3)
      ((0,0),(2,1)) (0,(2,1)))=
      (13/192:ℂ)*q1NodalNewNodeColumnPhase 3 (2,1) 0 := by
  simp only [Matrix.smul_apply,q1NodalNewNodeLiftFourierFamily,ite_true,
    q1NodalNewNodeLiftFourierBlock,newnode_rational_three_0]
  norm_num [q1NodalNewNodeMesh]
  ring
private theorem newnode_family_three_1 :
    (((q1NodalNewNodeMesh 3:ℂ) • q1NodalNewNodeLiftFourierFamily 3)
      ((0,0),(2,1)) (1,(2,1)))=
      (19/192:ℂ)*q1NodalNewNodeColumnPhase 3 (2,1) 1 := by
  simp only [Matrix.smul_apply,q1NodalNewNodeLiftFourierFamily,ite_true,
    q1NodalNewNodeLiftFourierBlock,newnode_rational_three_1]
  norm_num [q1NodalNewNodeMesh]
  ring

-- The original frame, rather than a diagonal mask defined as its target.
example : ((q1NodalAliasFourier2D 1)ᴴ*q1NodalNewNodeFrame 1*
    q1NodalNewNodeCoarseFourier 1) ((0,0),(0,0)) (0,(0,0))=0 := by
  rw [q1_nodal_new_node_frame_fourier]
  norm_num [q1NodalNewNodeFrameFourierFamily,q1NodalNewNodeFrameFourierBlock]

-- The original assembled J, including the sign of its nonreal phase.
example : ((q1NodalAliasFourier2D 2)ᴴ*q1NodalNewNodeRitzLift 2*
    q1NodalNewNodeCoarseFourier 2) ((0,0),(1,0)) (1,(1,0))=-(Complex.I/8) := by
  rw [q1_nodal_new_node_lift_fourier]
  exact newnode_family_two

example : ((q1NodalAliasFourier2D 3)ᴴ*q1NodalNewNodeRitzLift 3*
    q1NodalNewNodeCoarseFourier 3) ((0,0),(2,1)) (2,(2,1))=-(1/12:ℂ) := by
  rw [q1_nodal_new_node_lift_fourier]
  exact newnode_family_three_last

-- Negative cosine and asymmetric new-parity columns of the original J.
example : ((q1NodalAliasFourier2D 3)ᴴ*q1NodalNewNodeRitzLift 3*
    q1NodalNewNodeCoarseFourier 3) ((0,0),(2,1)) (0,(2,1))=
    (13/192:ℂ)*q1NodalNewNodeColumnPhase 3 (2,1) 0 := by
  rw [q1_nodal_new_node_lift_fourier]
  exact newnode_family_three_0

-- Negative cosine and asymmetric new-parity columns of the original J.
example : ((q1NodalAliasFourier2D 3)ᴴ*q1NodalNewNodeRitzLift 3*
    q1NodalNewNodeCoarseFourier 3) ((0,0),(2,1)) (1,(2,1))=
    (19/192:ℂ)*q1NodalNewNodeColumnPhase 3 (2,1) 1 := by
  rw [q1_nodal_new_node_lift_fourier]
  exact newnode_family_three_1

example : ‖q1NodalNewNodeRitzLift 1‖≤(7/2:ℝ) := by
  convert q1_nodal_new_node_lift_norm 1 using 1
  norm_num [q1NodalNewNodeMesh]

example : ‖q1NodalNewNodeRitzLift 3‖≤(7/6:ℝ) := by
  convert q1_nodal_new_node_lift_norm 3 using 1
  norm_num [q1NodalNewNodeMesh]

example : ‖q1NodalNewNodeRitzLift 4‖≤(7/8:ℝ) := by
  convert q1_nodal_new_node_lift_norm 4 using 1
  norm_num [q1NodalNewNodeMesh]

#print axioms q1_nodal_new_node_frame_fourier
#print axioms q1_nodal_new_node_lift_fourier
#print axioms q1_nodal_new_node_lift_norm
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
