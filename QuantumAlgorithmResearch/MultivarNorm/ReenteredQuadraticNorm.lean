module

public import QuantumAlgorithmResearch.MultivarNorm.ReenteredQuadraticData
public import QuantumAlgorithmResearch.MultivarNorm.AdaptiveQuadraticNorm

@[expose] public section

open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Direct operator norm for the weighted-corner reentry transfer -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

/-- The coupled source/output pair allows arbitrary complex constant coefficients. -/
theorem reentered_pair_bound (t : ℝ) (d : ℂ) (ht : 0 ≤ t)
    (hc : t^2 + ‖d‖ ≤ 1) (x z : ℂ) :
    ‖(t : ℂ)*z‖^2 + ‖(t : ℂ)*x + d*z‖^2 ≤ ‖x‖^2 + ‖z‖^2 := by
  have hb := norm_add_le ((t : ℂ)*x) (d*z)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht] at hb
  have hb2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hb
  have hcs : (t*‖x‖ + ‖d‖*‖z‖)^2 ≤
      (t^2 + ‖d‖)*(‖x‖^2 + ‖d‖*‖z‖^2) := by
    nlinarith only [mul_nonneg (norm_nonneg d) (sq_nonneg (‖x‖ - t*‖z‖))]
  have hc2 := mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ ‖x‖^2 + ‖d‖*‖z‖^2)
  have hcz := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖z‖)
  have hz : ‖(t : ℂ)*z‖^2 = t^2*‖z‖^2 := by
    simp [Complex.norm_real, abs_of_nonneg ht, mul_pow]
  rw [hz]
  nlinarith only [hb2, hcs, hc2, hcz]

/-- The full transfer is contractive; no Frobenius bound is imposed. -/
theorem reentered_transfer_bound (t : ℝ) (d u : ℂ) (ht : 0 ≤ t)
    (hu : ‖u‖ ≤ 1) (hd : t^2 + ‖d‖ ≤ 1) :
    ‖packingTransfer (reenteredQuadraticA u) (reenteredQuadraticH t u [])
      (reenteredQuadraticC t) d‖ ≤ 1 := by
  apply Qatlib.Concepts.ReferenceError.RefTraceError.l2_opNorm_le_of_mulVec_le zero_le_one
  intro w
  simp only [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  have hp := reentered_pair_bound t d ht hd (w (Sum.inl 1)) (w (Sum.inr ()))
  have hu' : ‖u*w (Sum.inl 0)‖^2 ≤ ‖w (Sum.inl 0)‖^2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
    simpa [norm_mul] using mul_le_mul_of_nonneg_right hu (norm_nonneg (w (Sum.inl 0)))
  norm_num [Qatlib.Foundations.PureStateMath.BornBridge.norm_toEuclidean_fromVec_sq, packingTransfer, Matrix.fromBlocks,
    reenteredQuadraticA, reenteredQuadraticH, reenteredQuadraticC, Matrix.mulVec,
    dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ, Matrix.cons_val_two]
  simp only [norm_mul] at hp hu'
  norm_num at hp hu'
  linarith only [hp, hu', sq_nonneg ‖w (Sum.inl 2)‖]

end QuantumAlgorithmResearch.MultivarNorm
