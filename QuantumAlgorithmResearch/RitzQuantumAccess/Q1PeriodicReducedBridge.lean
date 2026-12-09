
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicReducedBridgeData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComparisonSignedBridge
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GlobalAliasGreen
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.Execution.WorkspaceCP

/-!
# Physical mass, reduced nodal, and raw dual-load Ritz coordinate bridge proofs

Establishes the exact representation of the raw dual-load nodal Ritz operator
`q1PeriodicNodalRitz2D N` and the paper's reduced nodal Ritz operator
`q1PeriodicReducedRitz2D N` in terms of the physical mass-coordinate Ritz
operator `q1PeriodicRitz2D N`, bounds the `L2Operator` norms of
`q1PeriodicFrame2D N` (`≤ 3N`) and `q1PeriodicReducedFrame2D N` (`≤ 3`),
proves `‖q1PeriodicReducedRitz2D N‖ ≤ 12 * (1 / (2N))^2` and
`‖q1PeriodicNodalRitz2D N‖ ≤ 12`, and transports the G41 executed Ritz error
to both reduced and raw dual-load nodal coordinates.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false

/-- Exact transport from physical mass-coordinate `q1PeriodicRitz2D N` to raw dual-load
`q1PeriodicNodalRitz2D N` and reduced nodal `q1PeriodicReducedRitz2D N`. -/
theorem q1_periodic_nodal_and_reduced_ritz_identity (N : ℕ) [NeZero N] :
    q1PeriodicNodalRitz2D N =
      q1PeriodicFrame2D (2 * N) * q1PeriodicRitz2D N *
        (q1PeriodicFrame2D (2 * N))ᴴ ∧
    q1PeriodicReducedRitz2D N =
      q1PeriodicReducedFrame2D (2 * N) * q1PeriodicRitz2D N *
        (q1PeriodicReducedFrame2D (2 * N))ᴴ := by
  have hnodal : q1PeriodicNodalRitz2D N =
      q1PeriodicFrame2D (2 * N) * q1PeriodicRitz2D N *
        (q1PeriodicFrame2D (2 * N))ᴴ := by
    have hcoarse :
        q1PeriodicInterpolation2D N * q1PeriodicGreen2D N *
          (q1PeriodicInterpolation2D N)ᴴ =
        q1PeriodicFrame2D (2 * N) *
          (q1PeriodicMassTransfer2D N * q1PeriodicEnergyGreen2D N *
            (q1PeriodicMassTransfer2D N)ᴴ) *
          (q1PeriodicFrame2D (2 * N))ᴴ := by
      unfold q1PeriodicGreen2D
      have h1 : q1PeriodicInterpolation2D N *
          (q1PeriodicFrame2D N * q1PeriodicEnergyGreen2D N * (q1PeriodicFrame2D N)ᴴ) *
          (q1PeriodicInterpolation2D N)ᴴ =
          (q1PeriodicInterpolation2D N * q1PeriodicFrame2D N) *
            q1PeriodicEnergyGreen2D N *
            (q1PeriodicInterpolation2D N * q1PeriodicFrame2D N)ᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [h1, q1_periodic_interpolation_2d_frame N, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    unfold q1PeriodicNodalRitz2D q1PeriodicRitz2D
    rw [hcoarse]
    unfold q1PeriodicGreen2D
    rw [Matrix.mul_sub, Matrix.sub_mul]
  refine ⟨hnodal, ?_⟩
  unfold q1PeriodicReducedRitz2D q1PeriodicReducedFrame2D
  rw [hnodal, Matrix.conjTranspose_smul]
  have hstar : star ((1 / ((2 * N : ℕ) : ℝ) : ℝ) : ℂ) =
      ((1 / ((2 * N : ℕ) : ℝ) : ℝ) : ℂ) := by simp
  rw [hstar, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- Sharp two-sided bounds on the 1D periodic mass symbol and its inverse square root. -/
theorem q1_periodic_mass_symbol_bounds (N : ℕ) [NeZero N] (k : Fin N) :
    1 / (3 * (N : ℝ)) ≤ q1PeriodicMassSymbol N k ∧
      q1PeriodicMassSymbol N k ≤ 1 / (N : ℝ) ∧
      ‖((Real.sqrt (q1PeriodicMassSymbol N k) : ℂ)⁻¹)‖ ≤
        Real.sqrt 3 * Real.sqrt (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h3N_pos : (0 : ℝ) < 3 * (N : ℝ) := by linarith
  have hcos_lo : -1 ≤ q1PeriodicCos N k := Real.neg_one_le_cos (q1PeriodicAngle N k)
  have hcos_hi : q1PeriodicCos N k ≤ 1 := Real.cos_le_one (q1PeriodicAngle N k)
  have hlo : 1 / (3 * (N : ℝ)) ≤ q1PeriodicMassSymbol N k := by
    unfold q1PeriodicMassSymbol
    exact div_le_div_of_nonneg_right (by linarith) h3N_pos.le
  have hhi : q1PeriodicMassSymbol N k ≤ 1 / (N : ℝ) := by
    unfold q1PeriodicMassSymbol
    calc (2 + q1PeriodicCos N k) / (3 * (N : ℝ))
      _ ≤ 3 / (3 * (N : ℝ)) := div_le_div_of_nonneg_right (by linarith) h3N_pos.le
      _ = 1 / (N : ℝ) := by field_simp [hN_pos.ne']
  refine ⟨hlo, hhi, ?_⟩
  have hsqrt_pos : 0 < Real.sqrt (1 / (3 * (N : ℝ))) :=
    Real.sqrt_pos.mpr (div_pos zero_lt_one h3N_pos)
  have hsqrt_le : Real.sqrt (1 / (3 * (N : ℝ))) ≤ Real.sqrt (q1PeriodicMassSymbol N k) :=
    Real.sqrt_le_sqrt hlo
  have hinv_le : (Real.sqrt (q1PeriodicMassSymbol N k))⁻¹ ≤
      (Real.sqrt (1 / (3 * (N : ℝ))))⁻¹ :=
    inv_anti₀ hsqrt_pos hsqrt_le
  have hsqrt_eq : (Real.sqrt (1 / (3 * (N : ℝ))))⁻¹ =
      Real.sqrt 3 * Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, inv_inv,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← hsqrt_eq]
  exact hinv_le

private theorem diagonal_l2_norm_le {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ i, ‖d i‖ ≤ C) :
    ‖Matrix.diagonal d‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  change ‖WithLp.toLp 2 (Matrix.diagonal d *ᵥ WithLp.ofLp x)‖ ≤ C * ‖x‖
  let v : I → ℂ := WithLp.ofLp x
  have hpos : 0 ≤ C * ‖WithLp.toLp 2 v‖ := mul_nonneg hC (norm_nonneg _)
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hpos]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change ‖(Matrix.diagonal d *ᵥ v) i‖ ^ 2 ≤ C ^ 2 * ‖v i‖ ^ 2
  rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2) (sq_nonneg _)

/-- Operator norm bounds for the 2D physical mass frame `q1PeriodicFrame2D N` (`≤ 3N`)
and dimensionless reduced frame `q1PeriodicReducedFrame2D N` (`≤ 3`). -/
theorem q1_periodic_frame_2d_norm_bounds (N : ℕ) [NeZero N] :
    ‖q1PeriodicFrame2D N‖ ≤ 3 * (N : ℝ) ∧
      ‖(q1PeriodicFrame2D N)ᴴ‖ ≤ 3 * (N : ℝ) ∧
      ‖q1PeriodicReducedFrame2D N‖ ≤ 3 ∧
      ‖(q1PeriodicReducedFrame2D N)ᴴ‖ ≤ 3 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let U₂ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ := QFTMatrix N ⊗ₖ QFTMatrix N
  let d₂ : Fin N × Fin N → ℂ := fun k =>
    (Real.sqrt (q1PeriodicMassSymbol N k.1) : ℂ)⁻¹ *
      (Real.sqrt (q1PeriodicMassSymbol N k.2) : ℂ)⁻¹
  have hD₂_eq : q1PeriodicNormalizer N ⊗ₖ q1PeriodicNormalizer N = Matrix.diagonal d₂ := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    unfold q1PeriodicNormalizer d₂
    simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]
  have hFrame_eq : q1PeriodicFrame2D N = U₂ * Matrix.diagonal d₂ := by
    unfold q1PeriodicFrame2D q1PeriodicFrame U₂
    rw [← hD₂_eq, Matrix.mul_kronecker_mul]
  have hD₂_adj : (Matrix.diagonal d₂)ᴴ = Matrix.diagonal d₂ := by
    ext k l
    by_cases hkl : k = l
    · subst hkl; simp [d₂]
    · simp [hkl, Ne.symm hkl]
  have hU_iso : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry U₂ ∧ Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry U₂ᴴ := by
    have hQ := q1_grid_fourier_unitary N
    constructor
    · change U₂ᴴ * U₂ = 1
      dsimp [U₂]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        hQ.1, Matrix.one_kronecker_one]
    · change (U₂ᴴ)ᴴ * U₂ᴴ = 1
      rw [Matrix.conjTranspose_conjTranspose]
      dsimp [U₂]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        hQ.2, Matrix.one_kronecker_one]
  have hU_norm : ‖U₂‖ ≤ 1 ∧ ‖U₂ᴴ‖ ≤ 1 :=
    ⟨Qatlib.Concepts.BlockEncoding.EncodingCore.isometry_norm_le hU_iso.1, Qatlib.Concepts.BlockEncoding.EncodingCore.isometry_norm_le hU_iso.2⟩
  have hD_norm : ‖Matrix.diagonal d₂‖ ≤ 3 * (N : ℝ) := by
    refine diagonal_l2_norm_le d₂ (3 * (N : ℝ)) (by linarith) fun k => ?_
    dsimp [d₂]
    rw [norm_mul]
    have h1 := (q1_periodic_mass_symbol_bounds N k.1).2.2
    have h2 := (q1_periodic_mass_symbol_bounds N k.2).2.2
    calc ‖((Real.sqrt (q1PeriodicMassSymbol N k.1) : ℂ)⁻¹)‖ *
        ‖((Real.sqrt (q1PeriodicMassSymbol N k.2) : ℂ)⁻¹)‖
      _ ≤ (Real.sqrt 3 * Real.sqrt (N : ℝ)) * (Real.sqrt 3 * Real.sqrt (N : ℝ)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (Real.sqrt 3 ^ 2) * (Real.sqrt (N : ℝ) ^ 2) := by ring
      _ = 3 * (N : ℝ) := by
        rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hN_pos.le]
  have hF_norm : ‖q1PeriodicFrame2D N‖ ≤ 3 * (N : ℝ) := by
    rw [hFrame_eq]
    calc ‖U₂ * Matrix.diagonal d₂‖
      _ ≤ ‖U₂‖ * ‖Matrix.diagonal d₂‖ := Matrix.l2_opNorm_mul U₂ (Matrix.diagonal d₂)
      _ ≤ 1 * (3 * (N : ℝ)) := mul_le_mul hU_norm.1 hD_norm (norm_nonneg _) zero_le_one
      _ = 3 * (N : ℝ) := one_mul _
  have hF_adj_norm : ‖(q1PeriodicFrame2D N)ᴴ‖ ≤ 3 * (N : ℝ) := by
    rw [hFrame_eq, Matrix.conjTranspose_mul, hD₂_adj]
    calc ‖Matrix.diagonal d₂ * U₂ᴴ‖
      _ ≤ ‖Matrix.diagonal d₂‖ * ‖U₂ᴴ‖ := Matrix.l2_opNorm_mul (Matrix.diagonal d₂) U₂ᴴ
      _ ≤ (3 * (N : ℝ)) * 1 := mul_le_mul hD_norm hU_norm.2 (norm_nonneg _) (by linarith)
      _ = 3 * (N : ℝ) := mul_one _
  have hinv_norm : ‖((1 / (N : ℝ) : ℝ) : ℂ)‖ = 1 / (N : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hR_norm : ‖q1PeriodicReducedFrame2D N‖ ≤ 3 := by
    unfold q1PeriodicReducedFrame2D
    rw [norm_smul, hinv_norm]
    calc (1 / (N : ℝ)) * ‖q1PeriodicFrame2D N‖
      _ ≤ (1 / (N : ℝ)) * (3 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hF_norm (by positivity)
      _ = 3 := by field_simp [hN_pos.ne']
  have hR_adj_norm : ‖(q1PeriodicReducedFrame2D N)ᴴ‖ ≤ 3 := by
    unfold q1PeriodicReducedFrame2D
    rw [Matrix.conjTranspose_smul, norm_smul, norm_star, hinv_norm]
    calc (1 / (N : ℝ)) * ‖(q1PeriodicFrame2D N)ᴴ‖
      _ ≤ (1 / (N : ℝ)) * (3 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hF_adj_norm (by positivity)
      _ = 3 := by field_simp [hN_pos.ne']
  exact ⟨hF_norm, hF_adj_norm, hR_norm, hR_adj_norm⟩

section ExecutedReducedBridge
attribute [local irreducible] q1PeriodicRitz2D q1PeriodicExecutedRitz2D
  q1PeriodicFrame2D q1PeriodicNodalRitz2D

/-- `O(h^2)` operator norm bound in reduced nodal coordinates (`≤ 12 * (1 / (2N))^2`)
and `O(1)` bound in raw dual-load nodal coordinates (`≤ 12`). -/
theorem q1_periodic_reduced_and_nodal_ritz_norm_bounds (N : ℕ) [NeZero N] :
    ‖q1PeriodicReducedRitz2D N‖ ≤ 12 * (1 / ((2 * N : ℕ) : ℝ)) ^ 2 ∧
      ‖q1PeriodicNodalRitz2D N‖ ≤ 12 := by
  haveI : NeZero (2 * N) := ⟨Nat.mul_ne_zero (by omega) (NeZero.ne N)⟩
  have h2N_pos : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (2 * N))
  have hid := q1_periodic_nodal_and_reduced_ritz_identity N
  have hF := q1_periodic_frame_2d_norm_bounds (2 * N)
  have hD := q1_periodic_ritz_2d_norm N
  constructor
  · rw [hid.2]
    have h1 := Matrix.l2_opNorm_mul
      (q1PeriodicReducedFrame2D (2 * N) * q1PeriodicRitz2D N)
      (q1PeriodicReducedFrame2D (2 * N))ᴴ
    have h2 := Matrix.l2_opNorm_mul
      (q1PeriodicReducedFrame2D (2 * N)) (q1PeriodicRitz2D N)
    calc ‖q1PeriodicReducedFrame2D (2 * N) * q1PeriodicRitz2D N *
          (q1PeriodicReducedFrame2D (2 * N))ᴴ‖
      _ ≤ (‖q1PeriodicReducedFrame2D (2 * N)‖ * ‖q1PeriodicRitz2D N‖) *
            ‖(q1PeriodicReducedFrame2D (2 * N))ᴴ‖ :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      _ ≤ (3 * ((4 / 3 : ℝ) * (1 / ((2 * N : ℕ) : ℝ)) ^ 2)) * 3 := by
        refine mul_le_mul (mul_le_mul hF.2.2.1 hD (norm_nonneg _) (by norm_num))
          hF.2.2.2 (norm_nonneg _) (by positivity)
      _ = 12 * (1 / ((2 * N : ℕ) : ℝ)) ^ 2 := by ring
  · rw [hid.1]
    have h1 := Matrix.l2_opNorm_mul
      (q1PeriodicFrame2D (2 * N) * q1PeriodicRitz2D N)
      (q1PeriodicFrame2D (2 * N))ᴴ
    have h2 := Matrix.l2_opNorm_mul
      (q1PeriodicFrame2D (2 * N)) (q1PeriodicRitz2D N)
    calc ‖q1PeriodicFrame2D (2 * N) * q1PeriodicRitz2D N *
          (q1PeriodicFrame2D (2 * N))ᴴ‖
      _ ≤ (‖q1PeriodicFrame2D (2 * N)‖ * ‖q1PeriodicRitz2D N‖) *
            ‖(q1PeriodicFrame2D (2 * N))ᴴ‖ :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      _ ≤ (3 * ((2 * N : ℕ) : ℝ) * ((4 / 3 : ℝ) * (1 / ((2 * N : ℕ) : ℝ)) ^ 2)) *
            (3 * ((2 * N : ℕ) : ℝ)) := by
        refine mul_le_mul (mul_le_mul hF.1 hD (norm_nonneg _) (by positivity))
          hF.2.1 (norm_nonneg _) (by positivity)
      _ = 12 := by
        field_simp [h2N_pos.ne']
        ring

/-- End-to-end `L2Operator` error bounds for the executed Ritz operator in both reduced nodal
and raw dual-load nodal coordinates. -/
theorem q1_periodic_executed_reduced_and_nodal_ritz_error
    (N : ℕ) [NeZero N] (B d b : ℕ) :
    ‖q1PeriodicExecutedReducedRitz2D N B d b - q1PeriodicReducedRitz2D N‖ ≤
      9 * (16 / (2 : ℝ) ^ B + 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b) *
        (1 / ((2 * N : ℕ) : ℝ)) ^ 2 ∧
    ‖q1PeriodicExecutedNodalRitz2D N B d b - q1PeriodicNodalRitz2D N‖ ≤
      9 * (16 / (2 : ℝ) ^ B + 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b) := by
  haveI : NeZero (2 * N) := ⟨Nat.mul_ne_zero (by omega) (NeZero.ne N)⟩
  have h2N_pos : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (2 * N))
  have hid := q1_periodic_nodal_and_reduced_ritz_identity N
  have hF := q1_periodic_frame_2d_norm_bounds (2 * N)
  have herr := (q1_alias_block_executed_correction_error N B d b).2
  let E := 16 / (2 : ℝ) ^ B + 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b
  have hE_pos : 0 ≤ E := by dsimp [E]; positivity
  constructor
  · unfold q1PeriodicExecutedReducedRitz2D
    rw [hid.2, ← Matrix.sub_mul, ← Matrix.mul_sub]
    have h1 := Matrix.l2_opNorm_mul
      (q1PeriodicReducedFrame2D (2 * N) *
        (q1PeriodicExecutedRitz2D N B d b - q1PeriodicRitz2D N))
      (q1PeriodicReducedFrame2D (2 * N))ᴴ
    have h2 := Matrix.l2_opNorm_mul
      (q1PeriodicReducedFrame2D (2 * N))
      (q1PeriodicExecutedRitz2D N B d b - q1PeriodicRitz2D N)
    calc ‖q1PeriodicReducedFrame2D (2 * N) *
          (q1PeriodicExecutedRitz2D N B d b - q1PeriodicRitz2D N) *
          (q1PeriodicReducedFrame2D (2 * N))ᴴ‖
      _ ≤ (‖q1PeriodicReducedFrame2D (2 * N)‖ *
            ‖q1PeriodicExecutedRitz2D N B d b - q1PeriodicRitz2D N‖) *
            ‖(q1PeriodicReducedFrame2D (2 * N))ᴴ‖ :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      _ ≤ (3 * (E * (1 / ((2 * N : ℕ) : ℝ)) ^ 2)) * 3 := by
        refine mul_le_mul (mul_le_mul hF.2.2.1 herr (norm_nonneg _) (by norm_num))
          hF.2.2.2 (norm_nonneg _) (by positivity)
      _ = 9 * E * (1 / ((2 * N : ℕ) : ℝ)) ^ 2 := by ring
  · unfold q1PeriodicExecutedNodalRitz2D
    rw [hid.1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    have h1 := Matrix.l2_opNorm_mul
      (q1PeriodicFrame2D (2 * N) *
        (q1PeriodicExecutedRitz2D N B d b - q1PeriodicRitz2D N))
      (q1PeriodicFrame2D (2 * N))ᴴ
    have h2 := Matrix.l2_opNorm_mul
      (q1PeriodicFrame2D (2 * N))
      (q1PeriodicExecutedRitz2D N B d b - q1PeriodicRitz2D N)
    calc ‖q1PeriodicFrame2D (2 * N) *
          (q1PeriodicExecutedRitz2D N B d b - q1PeriodicRitz2D N) *
          (q1PeriodicFrame2D (2 * N))ᴴ‖
      _ ≤ (‖q1PeriodicFrame2D (2 * N)‖ *
            ‖q1PeriodicExecutedRitz2D N B d b - q1PeriodicRitz2D N‖) *
            ‖(q1PeriodicFrame2D (2 * N))ᴴ‖ :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      _ ≤ (3 * ((2 * N : ℕ) : ℝ) * (E * (1 / ((2 * N : ℕ) : ℝ)) ^ 2)) *
            (3 * ((2 * N : ℕ) : ℝ)) := by
        refine mul_le_mul (mul_le_mul hF.1 herr (norm_nonneg _) (by positivity))
          hF.2.1 (norm_nonneg _) (by positivity)
      _ = 9 * E := by
        field_simp [h2N_pos.ne']
        ring

end ExecutedReducedBridge

end QuantumAlgorithmResearch.RitzQuantumAccess
