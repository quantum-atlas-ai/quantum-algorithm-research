import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingFrame
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! Direct dimension-linear bounds for the actual quadratic Majorana map.
There is no supplied orthogonal normal frame or spectral certificate. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- The Clifford Euler identity, with the sign fixed by the actual column action. -/
theorem rho_euler {n : ℕ} (K : SingleParticle n) (hK : IsSkew K) :
    (∑ r, majorana r * (rho K * majorana r - majorana r * rho K)) =
      (-4 : ℝ) • rho K := by
  simp_rw [rho_majorana_action K hK, Finset.mul_sum, Matrix.mul_smul]
  calc
    _ = -(∑ r, ∑ p, K r p • (majorana r * majorana p)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro p _
      rw [hK p r, neg_smul]
    _ = _ := by simp only [rho, smul_smul]; norm_num

/-- A direct zero trace, without a real-structure or normal-form premise. -/
theorem rho_trace_zero {n : ℕ} (K : SingleParticle n) (hK : IsSkew K) :
    Matrix.trace (rho K) = 0 := by
  have ht (r : MajoranaIndex n) :
      Matrix.trace (majorana r * (rho K * majorana r - majorana r * rho K)) = 0 := by
    rw [mul_sub, Matrix.trace_sub, ← mul_assoc, ← mul_assoc,
      Matrix.trace_mul_comm (majorana r * rho K) (majorana r), ← mul_assoc,
      majorana_square, one_mul, sub_self]
  have h := congrArg Matrix.trace (rho_euler K hK)
  rw [Matrix.trace_sum, Matrix.trace_smul] at h
  simp_rw [ht] at h
  simp only [Finset.sum_const_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (by norm_num)

theorem combination_square {n : ℕ} (v : MajoranaIndex n → ℝ) :
    majoranaCombination v * majoranaCombination v =
      (∑ p, v p * v p) • (1 : Register n) := by
  have h := combination_car v v
  have he : (2 : ℝ) • (majoranaCombination v * majoranaCombination v) =
      (2 : ℝ) • ((∑ p, v p * v p) • (1 : Register n)) := by
    simpa only [two_smul, smul_smul] using h
  exact (smul_right_injective (Register n) (by norm_num : (2 : ℝ) ≠ 0)) he

/-- The coefficient norm is Euclidean, not the function-space sup norm. -/
theorem combination_norm_euclidean {n : ℕ} (v : MajoranaIndex n → ℝ) :
    ‖majoranaCombination v‖ =
      ‖(EuclideanSpace.equiv (MajoranaIndex n) ℝ).symm v‖ := by
  have hp : 0 ≤ ∑ p, v p * v p := Finset.sum_nonneg (fun p _ => mul_self_nonneg _)
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (majoranaCombination v)
  rw [combination_hermitian, combination_square, norm_smul, norm_one, mul_one,
    Real.norm_eq_abs, abs_of_nonneg hp] at h
  have hv := EuclideanSpace.real_norm_sq_eq
    ((EuclideanSpace.equiv (MajoranaIndex n) ℝ).symm v)
  change ‖(EuclideanSpace.equiv (MajoranaIndex n) ℝ).symm v‖ ^ 2 =
    ∑ p, (v p)^2 at hv
  simp_rw [pow_two] at hv
  nlinarith [norm_nonneg (majoranaCombination v),
    norm_nonneg ((EuclideanSpace.equiv (MajoranaIndex n) ℝ).symm v)]

theorem majorana_norm {n : ℕ} (r : MajoranaIndex n) : ‖majorana r‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (majorana r)
  rw [majorana_hermitian, majorana_square, norm_one] at h
  nlinarith [norm_nonneg (majorana r)]

/-- The same real matrix's actual columns supply the coefficient bounds. -/
theorem combination_column_norm_le {n : ℕ} (K : SingleParticle n) (r : MajoranaIndex n) :
    ‖majoranaCombination (fun p => K p r)‖ ≤ ‖K‖ := by
  rw [combination_norm_euclidean]
  have h := Matrix.l2_opNorm_mulVec K ((EuclideanSpace.basisFun (MajoranaIndex n) ℝ) r)
  rw [OrthonormalBasis.norm_eq_one, mul_one] at h
  simpa [EuclideanSpace.basisFun_apply, Matrix.mulVec_single_one, Matrix.col, Matrix.transpose, Matrix.of] using! h

/-- The dimension-linear bound needed by the original upper-error argument. -/
theorem rho_norm_le_half_sites {n : ℕ} (K : SingleParticle n) (hK : IsSkew K) :
    ‖rho K‖ ≤ (n : ℝ)/2 * ‖K‖ := by
  have he : rho K = (-1/4 : ℝ) •
      (∑ r, majorana r * (rho K * majorana r - majorana r * rho K)) := by
    rw [rho_euler K hK, smul_smul]
    norm_num
  rw [he, norm_smul]
  norm_num only [Real.norm_eq_abs]
  calc
    _ ≤ (1/4 : ℝ) * ∑ r, ‖majorana r * (rho K * majorana r - majorana r * rho K)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _ ≤ (1/4 : ℝ) * ∑ _r : MajoranaIndex n, ‖K‖ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro r _
      calc
        _ ≤ ‖majorana r‖ * ‖rho K * majorana r - majorana r * rho K‖ := norm_mul_le _ _
        _ = ‖majoranaCombination (fun p => K p r)‖ := by
          rw [majorana_norm, one_mul, rho_majorana_action K hK]
          rfl
        _ ≤ ‖K‖ := combination_column_norm_le K r
    _ = (n : ℝ)/2 * ‖K‖ := by simp [Fintype.card_prod]; ring

#print axioms rho_euler
#print axioms rho_trace_zero
#print axioms combination_square
#print axioms combination_norm_euclidean
#print axioms majorana_norm
#print axioms combination_column_norm_le
#print axioms rho_norm_le_half_sites
end TrotterConnectedIsingResearch
