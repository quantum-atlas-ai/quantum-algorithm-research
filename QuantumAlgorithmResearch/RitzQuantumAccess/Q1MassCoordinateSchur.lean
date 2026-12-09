import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassCoordinateAssembled
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeSchurStability
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeFourier
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-! Original mass Ritz factorization with the actual Schur inverse and the
literal complete-Fourier zero-frequency gauge. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false

private theorem ms_factor (N : ℕ) [NeZero N] :
    q1PeriodicRitz2D N=
      q1MassNewNodeRitzLift N*(q1NodalNewNodeSchur N)⁻¹*(q1MassNewNodeRitzLift N)ᴴ := by
  have h := q1_mass_new_node_assembled_bridge N
  rw [h.1,q1_periodic_reduced_ritz_new_node_schur,h.2.2.1,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem ms_coarse_unitary (N : ℕ) [NeZero N] :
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

private theorem ms_analysis_zero_row (N : ℕ) [NeZero N]
    (i : Fin (2*N) × Fin (2*N)) :
    q1MassCoordinateAnalysis2D (2*N) (0,0) i=
      (q1NodalAliasFourier2D N)ᴴ ((0,0),(0,0)) i := by
  have hq : q1MassCoordinateWeight2D (2*N) (0,0)=1 := by
    norm_num [q1MassCoordinateWeight2D,q1PeriodicCos,q1PeriodicAngle]
  rw [q1MassCoordinateAnalysis2D,Matrix.diagonal_mul]
  change (q1MassCoordinateWeight2D (2*N) (0,0) : ℂ)*
    star (QFTMatrix (2*N) i.1 0*QFTMatrix (2*N) i.2 0)=
      star (QFTMatrix (2*N) i.1 0*QFTMatrix (2*N) i.2 0)
  rw [hq,Complex.ofReal_one,one_mul]

private theorem ms_family_zero_row (N : ℕ) [NeZero N]
    (b : Q1NodalNewNodeCoords N) :
    q1NodalNewNodeLiftFourierFamily N ((0,0),(0,0)) b=0 := by
  simp [q1NodalNewNodeLiftFourierFamily,q1NodalNewNodeLiftFourierBlock,
    q1NodalNewNodeRationalLiftBlock]

private theorem ms_mass_zero_row (N : ℕ) [NeZero N]
    (b : Q1NodalNewNodeCoords N) : q1MassNewNodeRitzLift N (0,0) b=0 := by
  have hr (c : Q1NodalNewNodeCoords N) :
      (q1MassNewNodeRitzLift N*q1NodalNewNodeCoarseFourier N) (0,0) c=0 := by
    have h := congrFun (congrFun (q1_nodal_new_node_lift_fourier N) ((0,0),(0,0))) c
    have he : (q1MassNewNodeRitzLift N*q1NodalNewNodeCoarseFourier N) (0,0) c=
        ((q1NodalAliasFourier2D N)ᴴ*q1NodalNewNodeRitzLift N*
          q1NodalNewNodeCoarseFourier N) ((0,0),(0,0)) c := by
      rw [(q1_mass_new_node_assembled_bridge N).2.2.1]
      simp only [Matrix.mul_apply,ms_analysis_zero_row]
    rw [he,h]
    simp only [Matrix.smul_apply,smul_eq_mul,ms_family_zero_row,mul_zero]
  have he : q1MassNewNodeRitzLift N=
      (q1MassNewNodeRitzLift N*q1NodalNewNodeCoarseFourier N)*
        (q1NodalNewNodeCoarseFourier N)ᴴ := by
    rw [Matrix.mul_assoc,(ms_coarse_unitary N).2,Matrix.mul_one]
  rw [he,Matrix.mul_apply]
  simp only [hr,zero_mul,Finset.sum_const_zero]

private theorem ms_gauge (N : ℕ) [NeZero N] :
    q1PeriodicMeanZero2D (2*N)*q1MassNewNodeRitzLift N=q1MassNewNodeRitzLift N := by
  ext i b
  rw [q1PeriodicMeanZero2D,Matrix.diagonal_mul]
  by_cases hi : i=(0,0)
  · subst i
    simp only [ite_true,zero_mul,ms_mass_zero_row]
  · simp only [if_neg hi,one_mul]

/-- The original mass Ritz matrix has its genuine Schur factorization,
with the independently assembled mass lift in the literal mean-zero gauge. -/
theorem q1_periodic_mass_ritz_new_node_schur :
∀ (N : ℕ) [NeZero N],
    q1PeriodicRitz2D N =
      q1MassNewNodeRitzLift N*(q1NodalNewNodeSchur N)⁻¹*(q1MassNewNodeRitzLift N)ᴴ ∧
    q1PeriodicRitz2D N =
      q1MassNewNodeRitzLift N*(q1MassNewNodeSchur N)⁻¹*(q1MassNewNodeRitzLift N)ᴴ ∧
    q1PeriodicMeanZero2D (2*N)*q1MassNewNodeRitzLift N=q1MassNewNodeRitzLift N := by
  intro N _
  refine ⟨ms_factor N,?_,ms_gauge N⟩
  rw [(q1_mass_new_node_assembled_bridge N).2.2.2.1]
  exact ms_factor N

end QuantumAlgorithmResearch.RitzQuantumAccess
