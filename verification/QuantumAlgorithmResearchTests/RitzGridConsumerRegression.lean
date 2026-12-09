import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GridRitz
open Matrix
open scoped Kronecker
open QuantumAlgorithmResearch.RitzQuantumAccess

-- G9: the same assembled grid, physical mass coordinates, and actual coarse interpolation.
example : q1Grid8Frameᴴ * q1GridMass 8 * q1Grid8Frame = 1 := q1_grid8_mass
example : q1Grid8Frameᴴ * q1GridStiffness 8 * q1Grid8Frame =
    (64 : ℂ) • Matrix.diagonal
      ![(q1Lambda q1GridGamma : ℂ), (q1Lambda (-q1GridGamma) : ℂ)] := q1_grid8_stiffness
example : q1GridInterpolation 4 *ᵥ q1Grid4CoarseWave =
    fun i => q1Grid8CoarseDetail i 0 := q1_grid8_interpolation_coarse
example : q1Grid8CoarseDetailᴴ * q1GridMass 8 * q1Grid8CoarseDetail = 1 :=
  q1_grid8_coarse_detail_mass
example : q1Grid8CoarseDetailᴴ * q1GridStiffness 8 * q1Grid8CoarseDetail =
    (64 : ℂ) • (q1RotatedSymbol q1GridGamma).map Complex.ofReal :=
  q1_grid8_coarse_detail_stiffness
example : q1GridStiffness 8 * q1Grid8Frame = q1GridMass 8 * q1Grid8Frame *
    ((64 : ℂ) • Matrix.diagonal
      ![(q1Lambda q1GridGamma : ℂ), (q1Lambda (-q1GridGamma) : ℂ)]) :=
  q1_grid8_frame_invariant
example : q1GridStiffness 8 * q1Grid8CoarseDetail = q1GridMass 8 * q1Grid8CoarseDetail *
    ((64 : ℂ) • (q1RotatedSymbol q1GridGamma).map Complex.ofReal) :=
  q1_grid8_coarse_detail_invariant

-- Two-dimensional certificates are formed from the actual tensor nodal matrices.
example : q1Grid8TensorFrameᴴ * q1Grid8Mass2D * q1Grid8TensorFrame = 1 := q1_grid8_tensor_mass
example : q1Grid8Stiffness2D * q1Grid8TensorFrame =
    q1Grid8Mass2D * q1Grid8TensorFrame * q1Grid8Operator := q1_grid8_tensor_invariant
example : (q1GridInterpolation 4 ⊗ₖ q1GridInterpolation 4) *ᵥ
      (fun j : Fin 4 × Fin 4 => q1Grid4CoarseWave j.1 * q1Grid4CoarseWave j.2) =
    fun i => q1Grid8TensorFrame i (0,0) := q1_grid8_tensor_interpolation
example : q1Grid8Operator (0,0) (0,0) = 96 := q1_grid8_coarse_entry
example : 0 < (q1Grid8Operator (0,0) (0,1)).re := q1_grid8_coupling_pos
example : q1Grid8Schur = (64 : ℂ) • q1SymbolSchur q1GridGamma q1GridGamma := q1_grid8_schur
example : q1Grid8Schur * q1Grid8Schur⁻¹ = 1 ∧
    q1Grid8Schur⁻¹ * q1Grid8Schur = 1 := q1_grid8_schur_inverse

-- G10: selected real nested spaces, with neither the inverse nor the Ritz identity assumed.
example : q1Grid8Operatorᴴ = q1Grid8Operator := q1_grid8_operator_adjoint
example : q1Grid8Operator * q1Grid8RitzLift =
    q1Grid8DetailInclusion * q1Grid8Schur := q1_grid8_ritz_lift_equation
example : q1Grid8Operator * q1Grid8CoarseInverse +
    q1Grid8DetailInclusion * q1Grid8RitzLiftᴴ = 1 := q1_grid8_ritz_partition
example : q1Grid8Operator⁻¹ - q1Grid8CoarseInverse =
    q1Grid8RitzLift * q1Grid8Schur⁻¹ * q1Grid8RitzLiftᴴ := q1_grid8_ritz_inverse_difference

-- The ordinary inverse on this nonzero four-dimensional alias is genuine;
-- no singular-matrix totalized inverse can satisfy this consumer.
example : q1Grid8Operator * q1Grid8Operator⁻¹ = 1 ∧
    q1Grid8Operator⁻¹ * q1Grid8Operator = 1 := by
  have hi := sub_eq_iff_eq_add.mp q1_grid8_ritz_inverse_difference
  have hr : q1Grid8Operator * q1Grid8Operator⁻¹ = 1 := by
    rw [hi, Matrix.mul_add]
    calc
      _ = (q1Grid8Operator * q1Grid8RitzLift) * q1Grid8Schur⁻¹ * q1Grid8RitzLiftᴴ +
          q1Grid8Operator * q1Grid8CoarseInverse := by simp only [Matrix.mul_assoc]
      _ = (q1Grid8DetailInclusion * q1Grid8Schur) * q1Grid8Schur⁻¹ * q1Grid8RitzLiftᴴ +
          q1Grid8Operator * q1Grid8CoarseInverse := by rw [q1_grid8_ritz_lift_equation]
      _ = q1Grid8DetailInclusion * q1Grid8RitzLiftᴴ +
          q1Grid8Operator * q1Grid8CoarseInverse := by
        rw [Matrix.mul_assoc q1Grid8DetailInclusion q1Grid8Schur q1Grid8Schur⁻¹,
          q1_grid8_schur_inverse.1, Matrix.mul_one]
      _ = 1 := by rw [add_comm]; exact q1_grid8_ritz_partition
  exact ⟨hr, mul_eq_one_comm.mpr hr⟩

#print axioms q1_grid8_interpolation_coarse
#print axioms q1_grid8_frame_invariant
#print axioms q1_grid8_tensor_invariant
#print axioms q1_grid8_schur_inverse
#print axioms q1_grid8_ritz_inverse_difference
