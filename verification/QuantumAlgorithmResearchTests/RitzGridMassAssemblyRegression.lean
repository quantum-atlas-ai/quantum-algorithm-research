import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassCoordinateSchur
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.SpectralFilter.PhaseReadout
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false

private theorem check_q1_mass_new_node_assembled_bridge :
∀ (N : ℕ) [NeZero N],
    q1PeriodicRitz2D N =
      q1MassCoordinateAnalysis2D (2*N)*q1PeriodicReducedRitz2D N*
        (q1MassCoordinateAnalysis2D (2*N))ᴴ ∧
    q1MassNewNodeCoupling N=q1NodalNewNodeCoupling N ∧
    q1MassNewNodeRitzLift N=
      q1MassCoordinateAnalysis2D (2*N)*q1NodalNewNodeRitzLift N ∧
    q1MassNewNodeSchur N=q1NodalNewNodeSchur N ∧
    q1MassNewNodeSchur N=
      (q1MassNewNodeRitzLift N)ᴴ*q1PeriodicEnergy2D (2*N)*q1MassNewNodeRitzLift N ∧
    ‖q1MassNewNodeRitzLift N‖≤7*q1NodalNewNodeMesh N :=
  q1_mass_new_node_assembled_bridge

private theorem check_q1_periodic_mass_ritz_new_node_schur :
∀ (N : ℕ) [NeZero N],
    q1PeriodicRitz2D N =
      q1MassNewNodeRitzLift N*(q1NodalNewNodeSchur N)⁻¹*(q1MassNewNodeRitzLift N)ᴴ ∧
    q1PeriodicRitz2D N =
      q1MassNewNodeRitzLift N*(q1MassNewNodeSchur N)⁻¹*(q1MassNewNodeRitzLift N)ᴴ ∧
    q1PeriodicMeanZero2D (2*N)*q1MassNewNodeRitzLift N=q1MassNewNodeRitzLift N :=
  q1_periodic_mass_ritz_new_node_schur

-- The independently assembled mass Schur is the original one, including N=1.
private theorem coarse_one : q1NodalNewNodeCoarseFourier 1=1 := by
  ext ⟨d,⟨j,l⟩⟩ ⟨e,⟨k,r⟩⟩
  fin_cases j; fin_cases l; fin_cases k; fin_cases r
  simp [q1NodalNewNodeCoarseFourier,qftMatrix_apply,Matrix.one_apply]
example : q1MassNewNodeSchur 1 (0,(0,0)) (1,(0,0))=-(4/3:ℂ) := by
  rw [(q1_mass_new_node_assembled_bridge 1).2.2.2.1]
  have hf := (q1_nodal_new_node_schur_fourier 1).1
  rw [coarse_one,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one] at hf
  rw [hf]
  norm_num [q1NodalNewNodeSchurFourierFamily,q1NodalNewNodeSchurFourierBlock,
    q1NodalNewNodeLiftFourierBlock,q1NodalNewNodeRationalLiftBlock,
    q1NodalNewNodeFineSymbolBlock,q1NodalNewNodeParitySign,q1DetailIndex,
    q1NodalNewNodeColumnPhase,q1NodalNewNodeColumnAngle,q1AliasCos,
    q1NodalAliasMu,q1NodalSignedCos,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

-- Literal zero-frequency output vanishes in every actual detail column.
example (N : ℕ) [NeZero N] (b : Q1NodalNewNodeCoords N) :
    q1MassNewNodeRitzLift N (0,0) b=0 := by
  have h := congrFun (congrFun (q1_periodic_mass_ritz_new_node_schur N).2.2 (0,0)) b
  simpa only [q1PeriodicMeanZero2D,Matrix.diagonal_mul,ite_true,zero_mul] using h.symm

-- Original mass target and independently assembled Schur are consumed together.
example : q1PeriodicRitz2D 3=
    q1MassNewNodeRitzLift 3*(q1MassNewNodeSchur 3)⁻¹*(q1MassNewNodeRitzLift 3)ᴴ :=
  (q1_periodic_mass_ritz_new_node_schur 3).2.1
example : ‖q1MassNewNodeRitzLift 3‖≤7*q1NodalNewNodeMesh 3 :=
  (q1_mass_new_node_assembled_bridge 3).2.2.2.2.2

#print axioms q1_mass_new_node_assembled_bridge
#print axioms q1_periodic_mass_ritz_new_node_schur
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
