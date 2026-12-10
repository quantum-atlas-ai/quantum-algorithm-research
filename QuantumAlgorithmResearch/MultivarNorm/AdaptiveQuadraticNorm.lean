module

public import QuantumAlgorithmResearch.MultivarNorm.AdaptiveQuadraticData
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticCertificate

@[expose] public section

open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Direct operator-norm certificate without a fixed Frobenius overhead -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

/-- The two coupled coordinates are contractive, even at the singular boundary. -/
theorem adaptive_quadratic_pair_bound (t d : ℝ) (ht : 0 ≤ t)
    (hc : t^2 + |d| ≤ 1) (x z : ℂ) :
    ‖(t : ℂ)*z‖^2 + ‖(t : ℂ)*x + (d : ℂ)*z‖^2 ≤ ‖x‖^2 + ‖z‖^2 := by
  have hb := norm_add_le ((t : ℂ)*x) ((d : ℂ)*z)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht] at hb
  have hb2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hb
  have hcs : (t*‖x‖ + |d| *‖z‖)^2 ≤
      (t^2 + |d|)*(‖x‖^2 + |d| *‖z‖^2) := by
    nlinarith only [mul_nonneg (abs_nonneg d) (sq_nonneg (‖x‖ - t*‖z‖))]
  have hc2 := mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ ‖x‖^2 + |d| *‖z‖^2)
  have hcz := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖z‖)
  have hz : ‖(t : ℂ)*z‖^2 = t^2*‖z‖^2 := by
    simp [Complex.norm_real, abs_of_nonneg ht, mul_pow]
  rw [hz]
  nlinarith only [hb2, hcs, hc2, hcz]

/-- Every generated numerical transfer is bounded in the genuine L2 operator norm. -/
theorem adaptive_quadratic_transfer_bound (t d u v : ℚ)
    (hc : adaptiveQuadraticCheck t d u v = true) :
    ‖packingTransfer (adaptiveQuadraticA u v) (adaptiveQuadraticH t u v [])
      (adaptiveQuadraticC t) (d : ℂ)‖ ≤ 1 := by
  have hq : 0 ≤ t ∧ |u| ≤ 1 ∧ |v| ≤ 1 ∧ t^2 + |d| ≤ 1 := of_decide_eq_true hc
  have ht : (0 : ℝ) ≤ t := by exact_mod_cast hq.1
  have hu : |(u : ℝ)| ≤ 1 := by exact_mod_cast hq.2.1
  have hv : |(v : ℝ)| ≤ 1 := by exact_mod_cast hq.2.2.1
  have hd : (t : ℝ)^2 + |(d : ℝ)| ≤ 1 := by exact_mod_cast hq.2.2.2
  apply Qatlib.Concepts.ReferenceError.RefTraceError.l2_opNorm_le_of_mulVec_le zero_le_one
  intro w
  simp only [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hp := adaptive_quadratic_pair_bound (t : ℝ) (d : ℝ) ht hd
    (w (Sum.inl 0)) (w (Sum.inr ()))
  have hu' : ‖(u : ℂ)*w (Sum.inl 1)‖^2 ≤ ‖w (Sum.inl 1)‖^2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
    simpa [norm_mul] using mul_le_mul_of_nonneg_right hu (norm_nonneg (w (Sum.inl 1)))
  have hv' : ‖(v : ℂ)*w (Sum.inl 2)‖^2 ≤ ‖w (Sum.inl 2)‖^2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
    simpa [norm_mul] using mul_le_mul_of_nonneg_right hv (norm_nonneg (w (Sum.inl 2)))
  norm_num [Qatlib.Foundations.PureStateMath.BornBridge.norm_toEuclidean_fromVec_sq, packingTransfer, Matrix.fromBlocks,
    adaptiveQuadraticA, adaptiveQuadraticARat, adaptiveQuadraticH, adaptiveQuadraticHRat,
    adaptiveQuadraticC, adaptiveQuadraticCRat, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, Fin.sum_univ_succ, Matrix.cons_val_two]
  norm_cast at hp
  simp only [norm_mul] at hp hu' hv'
  norm_num at hp hu' hv'
  linarith only [hp, hu', hv']

end QuantumAlgorithmResearch.MultivarNorm
