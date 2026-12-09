import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassCoordinateInverse
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeFourier
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeSchurFourier
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicReducedBridge
set_option backward.isDefEq.respectTransparency false
/-! The independently assembled mixed-coordinate mass lift has the original
coupling and Schur complement, and transports the original mass Ritz target. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false

private theorem ma_metric_pullback (N : ℕ) [NeZero N] :
    (q1MassCoordinateAnalysis2D (2*N))ᴴ*q1PeriodicEnergy2D (2*N)*
      q1MassCoordinateAnalysis2D (2*N)=q1NodalNewNodeFineStiffness N := by
  have h := q1_mass_coordinate_inverse_bridge N
  have hb := h.2.2.2.2.1
  have he := h.2.2.2.2.2.2
  calc
    _ = (q1PeriodicReducedFrame2D (2*N)*q1MassCoordinateAnalysis2D (2*N))ᴴ*
        q1NodalNewNodeFineStiffness N*
        (q1PeriodicReducedFrame2D (2*N)*q1MassCoordinateAnalysis2D (2*N)) := by
      rw [he,Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = q1NodalNewNodeFineStiffness N := by rw [hb]; simp

private theorem ma_coupling (N : ℕ) [NeZero N] :
    q1MassNewNodeCoupling N=q1NodalNewNodeCoupling N := by
  have h := congrArg (fun A => (q1PeriodicReducedTransfer2D N)ᴴ*A*q1NodalNewNodeFrame N)
    (ma_metric_pullback N)
  simpa only [q1MassNewNodeCoupling,q1MassNewNodeCoarseNodalTransfer,
    q1MassNewNodeFrame,q1NodalNewNodeCoupling,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    using h

private theorem ma_lift (N : ℕ) [NeZero N] :
    q1MassNewNodeRitzLift N=
      q1MassCoordinateAnalysis2D (2*N)*q1NodalNewNodeRitzLift N := by
  simp only [q1MassNewNodeRitzLift,q1MassNewNodeFrame,q1MassNewNodeCoarseNodalTransfer,
    ma_coupling,q1NodalNewNodeRitzLift,Matrix.mul_sub,Matrix.mul_assoc]

private theorem ma_schur (N : ℕ) [NeZero N] :
    q1MassNewNodeSchur N=q1NodalNewNodeSchur N := by
  have h := congrArg (fun A => (q1NodalNewNodeFrame N)ᴴ*A*q1NodalNewNodeFrame N-
      (q1NodalNewNodeCoupling N)ᴴ*q1PeriodicReducedGreen2D N*q1NodalNewNodeCoupling N)
    (ma_metric_pullback N)
  simpa only [q1MassNewNodeSchur,ma_coupling,q1MassNewNodeFrame,q1NodalNewNodeSchur,
    Matrix.conjTranspose_mul,Matrix.mul_assoc] using h

private theorem ma_original_mass (N : ℕ) [NeZero N] :
    q1PeriodicRitz2D N=
      q1MassCoordinateAnalysis2D (2*N)*q1PeriodicReducedRitz2D N*
        (q1MassCoordinateAnalysis2D (2*N))ᴴ := by
  have h := q1_mass_coordinate_inverse_bridge N
  have ht := h.2.2.2.1
  have hd := (q1_periodic_nodal_and_reduced_ritz_identity N).2
  symm
  calc
    _ = (q1MassCoordinateAnalysis2D (2*N)*q1PeriodicReducedFrame2D (2*N))*
        q1PeriodicRitz2D N*
        (q1MassCoordinateAnalysis2D (2*N)*q1PeriodicReducedFrame2D (2*N))ᴴ := by
      rw [hd,Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = q1PeriodicRitz2D N := by rw [ht]; simp

private theorem ma_gram (N : ℕ) [NeZero N] :
    q1MassNewNodeSchur N=
      (q1MassNewNodeRitzLift N)ᴴ*q1PeriodicEnergy2D (2*N)*q1MassNewNodeRitzLift N := by
  have h := congrArg (fun A => (q1NodalNewNodeRitzLift N)ᴴ*A*q1NodalNewNodeRitzLift N)
    (ma_metric_pullback N)
  rw [ma_schur,ma_lift,Matrix.conjTranspose_mul]
  simpa only [Matrix.mul_assoc,(q1_nodal_new_node_schur_fourier N).2] using h.symm

private theorem ma_lift_norm (N : ℕ) [NeZero N] :
    ‖q1MassNewNodeRitzLift N‖≤7*q1NodalNewNodeMesh N := by
  have ht := (q1_mass_coordinate_inverse_bridge N).2.2.2.2.2.1
  rw [ma_lift]
  calc
    _ ≤ ‖q1MassCoordinateAnalysis2D (2*N)‖*‖q1NodalNewNodeRitzLift N‖ :=
      Matrix.l2_opNorm_mul _ _
    _ ≤ 1*‖q1NodalNewNodeRitzLift N‖ :=
      mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    _ ≤ 7*q1NodalNewNodeMesh N := by
      simpa only [one_mul] using q1_nodal_new_node_lift_norm N

/-- Complete transport of the independently assembled mixed-coordinate objects
and original mass Ritz matrix, with the same original Schur complement. -/
theorem q1_mass_new_node_assembled_bridge :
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
    ‖q1MassNewNodeRitzLift N‖≤7*q1NodalNewNodeMesh N := by
  intro N _
  exact ⟨ma_original_mass N,ma_coupling N,ma_lift N,ma_schur N,ma_gram N,ma_lift_norm N⟩

end QuantumAlgorithmResearch.RitzQuantumAccess
