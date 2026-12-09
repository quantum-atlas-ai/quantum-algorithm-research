import QuantumAlgorithmResearch.SymmetricQSPNewton.Basic

/-- A fixed-margin consumer for the endpoint-family residual theorem. -/
theorem symmetric_qsp_newton_endpoint_residual_test
    (m k : ℕ) (theta : ℝ) :
    |QuantumAlgorithmResearch.SymmetricQSPNewton.endpointResponse
        (QuantumAlgorithmResearch.SymmetricQSPNewton.leftPhase (3 / 8) (1 / 2) k)
        (QuantumAlgorithmResearch.SymmetricQSPNewton.rightPhase (3 / 8) (1 / 2) k)
        (2 * theta) (m + 1) -
      (3 / 8 + (1 / 2 : ℝ) *
        Real.cos (((m + 1 : ℕ) : ℝ) * (2 * theta)))| ≤
        (1 - QuantumAlgorithmResearch.SymmetricQSPNewton.gap (1 / 8)) ^ k *
          (Real.pi / 2) := by
  apply QuantumAlgorithmResearch.SymmetricQSPNewton.endpoint_family_uniform_residual
    m (3 / 8) (1 / 2) (1 / 8) theta (by norm_num) (by norm_num) (by norm_num) k

/-- A fixed-margin consumer for sparse Jacobian bijectivity. -/
theorem symmetric_qsp_newton_jacobian_bijective_test (m k : ℕ) :
    Function.Bijective
      (QuantumAlgorithmResearch.SymmetricQSPNewton.applyJ
        (Fin.rev : Fin (m + 2) → Fin (m + 2))
        (Real.cos
          (QuantumAlgorithmResearch.SymmetricQSPNewton.leftPhase (3 / 8) (1 / 2) k) *
        Real.cos
          (QuantumAlgorithmResearch.SymmetricQSPNewton.rightPhase (3 / 8) (1 / 2) k))
        (Real.sin
          (QuantumAlgorithmResearch.SymmetricQSPNewton.leftPhase (3 / 8) (1 / 2) k) *
        Real.sin
          (QuantumAlgorithmResearch.SymmetricQSPNewton.rightPhase (3 / 8) (1 / 2) k))) := by
  apply QuantumAlgorithmResearch.SymmetricQSPNewton.all_coordinates_invertible
    m (3 / 8) (1 / 2) (1 / 8) (by norm_num) (by norm_num) (by norm_num) k
