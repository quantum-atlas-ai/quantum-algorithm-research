import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassCoordinateAssembled
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeFourier
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectRitz
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicFourier
set_option backward.isDefEq.respectTransparency false
/-! Exact original mass-coordinate transport through the literal complete alias permutation. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false

private theorem mt_alias_unitary (N : ℕ) [NeZero N] :
    (q1MassCoordinateAliasToFine N)ᴴ*q1MassCoordinateAliasToFine N=1 ∧
    q1MassCoordinateAliasToFine N*(q1MassCoordinateAliasToFine N)ᴴ=1 := by
  constructor
  · ext a b
    rw [Matrix.mul_apply,Finset.sum_eq_single (q1NodalAliasIndex2D N a)]
    · simp [q1MassCoordinateAliasToFine,Matrix.conjTranspose_apply,Matrix.one_apply,
        (q1NodalAliasIndex2D N).injective.eq_iff]
    · intro i _ hi
      simp [q1MassCoordinateAliasToFine,Matrix.conjTranspose_apply,hi]
    · simp
  · ext i j
    rw [Matrix.mul_apply,Finset.sum_eq_single ((q1NodalAliasIndex2D N).symm i)]
    · simp [q1MassCoordinateAliasToFine,Matrix.conjTranspose_apply,Matrix.one_apply,eq_comm]
    · intro a _ ha
      have hi : i≠q1NodalAliasIndex2D N a := by
        intro hi
        apply ha
        apply (q1NodalAliasIndex2D N).injective
        simpa only [Equiv.apply_symm_apply] using hi.symm
      simp [q1MassCoordinateAliasToFine,Matrix.conjTranspose_apply,hi]
    · simp

private theorem mt_fourier_unitary (M : ℕ) [NeZero M] :
    (q1MassCoordinateFourier2D M)ᴴ*q1MassCoordinateFourier2D M=1 ∧
    q1MassCoordinateFourier2D M*(q1MassCoordinateFourier2D M)ᴴ=1 := by
  have h := q1_grid_fourier_unitary M
  constructor <;> simp only [q1MassCoordinateFourier2D,Matrix.conjTranspose_kronecker,
    ←Matrix.mul_kronecker_mul,h.1,h.2,Matrix.one_kronecker_one]

private theorem mt_fourier_alias (N : ℕ) :
    q1NodalAliasFourier2D N=
      q1MassCoordinateFourier2D (2*N)*q1MassCoordinateAliasToFine N := by
  ext i a
  change q1MassCoordinateFourier2D (2*N) i (q1NodalAliasIndex2D N a)=_
  simp only [Matrix.mul_apply,q1MassCoordinateAliasToFine,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

private theorem mt_diagonal_relabel (N : ℕ) [NeZero N] :
    Matrix.diagonal (fun i => (q1MassCoordinateWeight2D (2*N) i:ℂ))*
      q1MassCoordinateAliasToFine N =
    q1MassCoordinateAliasToFine N*q1MassCoordinateAliasDiagonal N := by
  ext i a
  unfold q1MassCoordinateAliasDiagonal
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases hi : i=q1NodalAliasIndex2D N a
  · subst i
    simp only [q1MassCoordinateAliasToFine,ite_true,mul_one,one_mul]
    rw [(q1_mass_coordinate_inverse_bridge N).2.1]
  · simp [q1MassCoordinateAliasToFine,hi]

private theorem mt_analysis_alias (N : ℕ) [NeZero N] :
    q1MassCoordinateAnalysis2D (2*N)*q1NodalAliasFourier2D N=
      q1MassCoordinateAliasToFine N*q1MassCoordinateAliasDiagonal N := by
  haveI : NeZero (2*N) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne N)⟩
  calc
    _ = Matrix.diagonal (fun i => (q1MassCoordinateWeight2D (2*N) i:ℂ))*
        ((q1MassCoordinateFourier2D (2*N))ᴴ*q1MassCoordinateFourier2D (2*N))*
          q1MassCoordinateAliasToFine N := by
      rw [mt_fourier_alias]
      simp only [q1MassCoordinateAnalysis2D,Matrix.mul_assoc]
    _ = _ := by
      rw [(mt_fourier_unitary (2*N)).1,Matrix.mul_one,mt_diagonal_relabel]

private theorem mt_alias_diagonal_hermitian (N : ℕ) :
    (q1MassCoordinateAliasDiagonal N)ᴴ=q1MassCoordinateAliasDiagonal N := by
  ext a b
  by_cases h : a=b
  · subst b
    simp [q1MassCoordinateAliasDiagonal]
  · simp [q1MassCoordinateAliasDiagonal,h,Ne.symm h]

private theorem mt_lift_reconstruct (N : ℕ) [NeZero N] :
    q1NodalNewNodeRitzLift N*q1NodalNewNodeCoarseFourier N=
      (q1NodalNewNodeMesh N:ℂ) •
        (q1NodalAliasFourier2D N*q1NodalNewNodeLiftFourierFamily N) := by
  let W := q1NodalAliasFourier2D N
  have hu : W*Wᴴ=1 := (q1_nodal_alias_fourier_2d_unitary N).2
  have h := congrArg (fun X => W*X) (q1_nodal_new_node_lift_fourier N)
  change W*(Wᴴ*q1NodalNewNodeRitzLift N*q1NodalNewNodeCoarseFourier N)=_ at h
  simp only [Matrix.mul_assoc,Matrix.mul_smul] at h
  simpa only [←Matrix.mul_assoc W Wᴴ,hu,Matrix.one_mul] using h

private theorem mt_reduced_reconstruct (N : ℕ) [NeZero N] :
    q1PeriodicReducedRitz2D N=
      (q1RitzMeshScale N:ℂ) •
        (q1NodalAliasFourier2D N*q1NodalRationalRitzFamily N*
          (q1NodalAliasFourier2D N)ᴴ) := by
  let W := q1NodalAliasFourier2D N
  have hu : W*Wᴴ=1 := (q1_nodal_alias_fourier_2d_unitary N).2
  have h := congrArg (fun X => W*X*Wᴴ) (q1_periodic_reduced_ritz_unrotated_alias N)
  change W*(Wᴴ*q1PeriodicReducedRitz2D N*W)*Wᴴ=_ at h
  simp only [Matrix.mul_assoc,Matrix.mul_smul,Matrix.smul_mul] at h
  simp only [←Matrix.mul_assoc W Wᴴ,hu,Matrix.one_mul,Matrix.mul_one] at h
  simpa only [Matrix.mul_assoc] using h

/-- The original mass D/J objects transport through the literal alias permutation,
with their original phases and exactly one mesh scale. -/
theorem q1_mass_coordinate_alias_transport :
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
          (q1MassCoordinateAliasToFine N)ᴴ) := by
  intro N _
  have ha := mt_alias_unitary N
  have ht := mt_analysis_alias N
  have hm := q1_mass_new_node_assembled_bridge N
  refine ⟨ha.1,ha.2,ht,?_,?_⟩
  · rw [hm.2.2.1,Matrix.mul_assoc,mt_lift_reconstruct,Matrix.mul_smul,
      ←Matrix.mul_assoc,ht]
  · rw [hm.1,mt_reduced_reconstruct,Matrix.mul_smul,Matrix.smul_mul]
    congr 1
    calc
      _ = (q1MassCoordinateAnalysis2D (2*N)*q1NodalAliasFourier2D N)*
          q1NodalRationalRitzFamily N*
            (q1MassCoordinateAnalysis2D (2*N)*q1NodalAliasFourier2D N)ᴴ := by
        simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by
        rw [ht,Matrix.conjTranspose_mul,mt_alias_diagonal_hermitian]
        simp only [Matrix.mul_assoc]

end QuantumAlgorithmResearch.RitzQuantumAccess
