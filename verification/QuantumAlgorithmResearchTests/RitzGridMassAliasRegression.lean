import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassCoordinateAlias
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option backward.isDefEq.respectTransparency false
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false

private theorem check_q1_mass_coordinate_alias_transport :
∀ (N : ℕ) [NeZero N],
    (q1MassCoordinateAliasToFine N)ᴴ*q1MassCoordinateAliasToFine N=1 ∧
    q1MassCoordinateAliasToFine N*(q1MassCoordinateAliasToFine N)ᴴ=1 ∧
    q1MassCoordinateAnalysis2D (2*N)*q1NodalAliasFourier2D N=
      q1MassCoordinateAliasToFine N*q1MassCoordinateAliasDiagonal N ∧
    q1MassNewNodeRitzLift N*q1NodalNewNodeCoarseFourier N=
      (q1NodalNewNodeMesh N : ℂ) •
        (q1MassCoordinateAliasToFine N*q1MassCoordinateAliasDiagonal N*
          q1NodalNewNodeLiftFourierFamily N) ∧
    q1PeriodicRitz2D N=
      (q1RitzMeshScale N : ℂ) •
        (q1MassCoordinateAliasToFine N*q1MassCoordinateAliasDiagonal N*
          q1NodalRationalRitzFamily N*q1MassCoordinateAliasDiagonal N*
          (q1MassCoordinateAliasToFine N)ᴴ) :=
  q1_mass_coordinate_alias_transport

-- A literal complete-frequency row extracts the actual mass-weighted original J.
private theorem mass_JF_entry (N : ℕ) [NeZero N]
    (a : Q1AliasCoords N) (b : Q1NodalNewNodeCoords N) :
    (q1MassNewNodeRitzLift N*q1NodalNewNodeCoarseFourier N)
      (q1NodalAliasIndex2D N a) b =
      (q1NodalNewNodeMesh N:ℂ)*(q1MassAmplitude N a.2 a.1:ℂ)*
        q1NodalNewNodeLiftFourierFamily N a b := by
  have he : (q1MassCoordinateAliasToFine N*q1MassCoordinateAliasDiagonal N*
      q1NodalNewNodeLiftFourierFamily N) (q1NodalAliasIndex2D N a) b=
      (q1MassAmplitude N a.2 a.1:ℂ)*q1NodalNewNodeLiftFourierFamily N a b := by
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    simp only [q1MassCoordinateAliasToFine,(q1NodalAliasIndex2D N).injective.eq_iff,
      ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [q1MassCoordinateAliasDiagonal,Matrix.diagonal_mul]
  rw [(q1_mass_coordinate_alias_transport N).2.2.2.1]
  simp only [Matrix.smul_apply,smul_eq_mul,he,mul_assoc]

-- Nonreal phase survives the original mass assembly and exactly one h factor.
example : (q1MassNewNodeRitzLift 2*q1NodalNewNodeCoarseFourier 2)
    (1,0) (1,(1,0)) = -(Complex.I*(Real.sqrt 6:ℂ)/24) := by
  have h := mass_JF_entry 2 ((0,0),(1,0)) (1,(1,0))
  have hi : q1NodalAliasIndex2D 2 ((0,0),(1,0))=(1,0) := by
    ext <;> norm_num [q1NodalAliasIndex2D,q1AliasTensorShuffle]
  rw [hi] at h
  rw [h]
  norm_num [q1NodalNewNodeMesh,q1MassAmplitude,q1NodalSignedCos,q1AliasCos,
    q1NodalNewNodeLiftFourierFamily,q1NodalNewNodeLiftFourierBlock,
    q1NodalNewNodeRationalLiftBlock,q1NodalNewNodeParitySign,q1DetailIndex,
    q1NodalAliasV,q1NodalAliasG,q1NodalNewNodeCouplingNumerator,
    q1NodalNewNodeColumnPhase,q1NodalNewNodeColumnAngle]
  ring

example : (q1MassCoordinateAliasToFine 3)ᴴ*q1MassCoordinateAliasToFine 3=1 ∧
    q1MassCoordinateAliasToFine 3*(q1MassCoordinateAliasToFine 3)ᴴ=1 := by
  have h := q1_mass_coordinate_alias_transport 3
  exact ⟨h.1,h.2.1⟩

#print axioms q1_mass_coordinate_alias_transport
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
