import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GlobalAliasData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SymbolGreen
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicFrequencies
import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ReferenceError.RefTraceError

/-!
# Complete alias-block Green identities and scale-preserving operator bounds

All actual coarse-frequency labels are retained, including the constant label.
The operator bound sums squared vector energies over the blocks, not their
operator norms, so it does not introduce a factor equal to the number of blocks.
Transport to the original full-grid Ritz difference is a separate obligation.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix
open scoped Matrix.Norms.L2Operator

private theorem q1_block_diagonal_slice {A K : Type*}
    [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]
    (B : K → Matrix A A ℂ) (v : Qatlib.Foundations.PureStateMath.QState (A × K)) (a : A) (k : K) :
    (Matrix.blockDiagonal B *ᵥ v) (a,k) =
      (B k *ᵥ (fun b => v (b,k))) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
  simp [ite_mul]

private theorem q1_block_diagonal_norm_le {A K : Type*}
    [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]
    (B : K → Matrix A A ℂ) (C : ℝ) (hC : 0 ≤ C) (hB : ∀ k, ‖B k‖ ≤ C) :
    ‖Matrix.blockDiagonal B‖ ≤ C := by
  refine l2_opNorm_le_of_mulVec_le hC (Matrix.blockDiagonal B) fun v => ?_
  have hs : (∑ r, ‖(Matrix.blockDiagonal B *ᵥ v) r‖ ^ 2) ≤
      C ^ 2 * ∑ r, ‖v r‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hb := (l2_norm_mulVec_fromVec_le (B k) (fun a => v (a,k))).trans
      (mul_le_mul_of_nonneg_right (hB k) (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [mul_pow, norm_toEuclidean_fromVec_sq, norm_toEuclidean_fromVec_sq] at hsq
    simpa only [q1_block_diagonal_slice] using hsq
  rw [← norm_toEuclidean_fromVec_sq, ← norm_toEuclidean_fromVec_sq] at hs
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  simpa only [mul_pow] using hs

/-- The complete frequency-block Green matrix satisfies its two-sided range
inverse and all Penrose identities, with the constant-mode branch retained. -/
theorem q1_alias_block_green_penrose (N : ℕ) [NeZero N] :
    q1AliasBlockOperator N * q1AliasBlockGreen N = q1AliasBlockProjection N ∧
      q1AliasBlockGreen N * q1AliasBlockOperator N = q1AliasBlockProjection N ∧
      q1AliasBlockOperator N * q1AliasBlockGreen N * q1AliasBlockOperator N =
        q1AliasBlockOperator N ∧
      q1AliasBlockGreen N * q1AliasBlockOperator N * q1AliasBlockGreen N =
        q1AliasBlockGreen N ∧
      (q1AliasBlockGreen N)ᴴ = q1AliasBlockGreen N ∧
      (q1AliasBlockProjection N)ᴴ = q1AliasBlockProjection N := by
  have hb (k : Fin N × Fin N) := q1_symbol_green_penrose
    (q1AliasCos N k.1) (q1AliasCos N k.2)
    (q1_alias_cos_bounds N k.1).1 (q1_alias_cos_bounds N k.1).2
    (q1_alias_cos_bounds N k.2).1 (q1_alias_cos_bounds N k.2).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold q1AliasBlockOperator q1AliasBlockGreen q1AliasBlockProjection
    rw [← Matrix.blockDiagonal_mul]
    congr 1
    funext k
    exact (hb k).1
  · unfold q1AliasBlockOperator q1AliasBlockGreen q1AliasBlockProjection
    rw [← Matrix.blockDiagonal_mul]
    congr 1
    funext k
    exact (hb k).2.1
  · unfold q1AliasBlockOperator q1AliasBlockGreen
    rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    congr 1
    funext k
    exact (hb k).2.2.1
  · unfold q1AliasBlockOperator q1AliasBlockGreen
    rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    congr 1
    funext k
    exact (hb k).2.2.2.1
  · unfold q1AliasBlockGreen
    rw [Matrix.blockDiagonal_conjTranspose]
    congr 1
    funext k
    exact (hb k).2.2.2.2.1
  · unfold q1AliasBlockProjection
    rw [Matrix.blockDiagonal_conjTranspose]
    congr 1
    funext k
    exact (hb k).2.2.2.2.2

/-- The full block Green-minus-coarse-inverse difference is the same collection
of explicit signed Ritz corrections, not a subtraction bound on two encodings. -/
theorem q1_alias_block_ritz_difference (N : ℕ) [NeZero N] :
    q1AliasBlockGreen N - q1AliasBlockCoarseInverse N = q1AliasBlockCorrection N := by
  unfold q1AliasBlockGreen q1AliasBlockCoarseInverse q1AliasBlockCorrection
  rw [← Matrix.blockDiagonal_sub]
  congr 1
  funext k
  exact q1_symbol_green_ritz_difference (q1AliasCos N k.1) (q1AliasCos N k.2)
    (q1_alias_cos_bounds N k.1).1 (q1_alias_cos_bounds N k.1).2
    (q1_alias_cos_bounds N k.2).1 (q1_alias_cos_bounds N k.2).2

/-- The maximum block bound controls the full operator without a factor `N²`. -/
theorem q1_alias_block_correction_norm (N : ℕ) [NeZero N] :
    ‖q1AliasBlockCorrection N‖ ≤ (4 / 3 : ℝ) := by
  unfold q1AliasBlockCorrection
  refine q1_block_diagonal_norm_le _ (4 / 3) (by norm_num) fun k => ?_
  exact q1_symbol_ritz_correction_norm_all (q1AliasCos N k.1) (q1AliasCos N k.2)
    (q1_alias_cos_bounds N k.1).1 (q1_alias_cos_bounds N k.1).2
    (q1_alias_cos_bounds N k.2).1 (q1_alias_cos_bounds N k.2).2

/-- Scaling by the inverse actual fine-grid energy scale retains the `h²`
bound with `h = 1/(2N)` in these complete physical alias coordinates. -/
theorem q1_alias_block_correction_scaled_norm (N : ℕ) [NeZero N] :
    ‖(q1FineEnergyScale N)⁻¹ • q1AliasBlockCorrection N‖ ≤
      (4 / 3 : ℝ) * (1 / ((2*N : ℕ) : ℝ)) ^ 2 := by
  have hs : 0 ≤ (q1FineEnergyScale N)⁻¹ := by
    unfold q1FineEnergyScale
    exact inv_nonneg.mpr (sq_nonneg _)
  rw [norm_smul, Real.norm_of_nonneg hs]
  calc
    _ ≤ (q1FineEnergyScale N)⁻¹ * (4 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left (q1_alias_block_correction_norm N) hs
    _ = (4 / 3 : ℝ) * (1 / ((2*N : ℕ) : ℝ)) ^ 2 := by
      simp only [q1FineEnergyScale, one_div, inv_pow]
      ring

end QuantumAlgorithmResearch.RitzQuantumAccess
