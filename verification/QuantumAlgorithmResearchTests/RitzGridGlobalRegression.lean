import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicTransfer
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicTensor
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SymbolNorms
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SymbolGreen
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FrequencyGuard
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GlobalBlocks
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.SpectralFilter.PhaseReadout

open Matrix
open QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Matrix.Norms.L2Operator

-- G17: the norm is the matrix L2 operator norm, never the default Pi norm.
example (c₁ c₂ : ℝ) (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1)
    (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1) (hne : c₁^2 ≠ 1 ∨ c₂^2 ≠ 1) :
    ‖(q1SymbolSchur c₁ c₂)⁻¹‖ ≤ (1/3 : ℝ) :=
  q1_symbol_schur_inverse_norm c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hne
example (c₁ c₂ : ℝ) (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1)
    (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1) (hne : c₁^2 ≠ 1 ∨ c₂^2 ≠ 1) :
    ‖q1SymbolRitzLift c₁ c₂‖ ≤ (2 : ℝ) :=
  q1_symbol_ritz_lift_norm c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hne
example (c₁ c₂ : ℝ) (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1)
    (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1) (hne : c₁^2 ≠ 1 ∨ c₂^2 ≠ 1) :
    ‖q1SymbolRitzCorrection c₁ c₂‖ ≤ (4/3 : ℝ) :=
  q1_symbol_ritz_correction_norm c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hne

-- Instantiate with all genuine nonzero coarse labels, rather than supplying a cosine promise.
example (N : ℕ) [NeZero N] (k l : Fin N) (hkl : (k,l) ≠ (0,0)) :
    ‖q1SymbolRitzCorrection (q1AliasCos N k) (q1AliasCos N l)‖ ≤ (4/3 : ℝ) := by
  have hk := q1_alias_cos_bounds N k
  have hl := q1_alias_cos_bounds N l
  apply q1_symbol_ritz_correction_norm _ _ hk.1 hk.2 hl.1 hl.2
  by_cases h : k = 0
  · right
    intro he
    have hh := (q1_alias_cos_sq_eq_one_iff N l).mp he
    exact hkl (by simp [h, hh])
  · left
    intro he
    exact h ((q1_alias_cos_sq_eq_one_iff N k).mp he)

-- G18: every coarse column, physical isometry, energy and both raw Galerkin forms.
example (N : ℕ) [NeZero N] : q1GridInterpolation N * QFTMatrix N =
    QFTMatrix (2*N) * q1PeriodicFourierTransfer N := q1_grid_interpolation_fourier_matrix N
example (N : ℕ) [NeZero N] : (QFTMatrix (2*N))ᴴ * q1GridInterpolation N * QFTMatrix N =
    q1PeriodicFourierTransfer N := q1_grid_interpolation_fourier N
example (N : ℕ) [NeZero N] : q1GridInterpolation N * q1PeriodicFrame N =
    q1PeriodicFrame (2*N) * q1PeriodicMassTransfer N := q1_grid_interpolation_mass_matrix N
example (N : ℕ) [NeZero N] :
    (q1PeriodicMassTransfer N)ᴴ * q1PeriodicMassTransfer N = 1 := q1_periodic_mass_transfer_isometry N
example (N : ℕ) [NeZero N] :
    (q1PeriodicMassTransfer N)ᴴ * q1PeriodicEnergy (2*N) * q1PeriodicMassTransfer N =
      q1PeriodicEnergy N := q1_periodic_mass_transfer_energy N
example (N : ℕ) [NeZero N] :
    (q1GridInterpolation N)ᴴ * q1GridMass (2*N) * q1GridInterpolation N = q1GridMass N :=
  q1_periodic_mass_galerkin N
example (N : ℕ) [NeZero N] :
    (q1GridInterpolation N)ᴴ * q1GridStiffness (2*N) * q1GridInterpolation N = q1GridStiffness N :=
  q1_periodic_stiffness_galerkin N

-- G19: zero and nonzero modes now inhabit the same complete N×N grid.
example (N : ℕ) [NeZero N] :
    (q1PeriodicFrame2D N)ᴴ * q1PeriodicMass2D N * q1PeriodicFrame2D N = 1 :=
  q1_periodic_tensor_mass N
example (N : ℕ) [NeZero N] : q1PeriodicStiffness2D N * q1PeriodicFrame2D N =
    q1PeriodicMass2D N * q1PeriodicFrame2D N * q1PeriodicEnergy2D N := q1_periodic_tensor_invariant N
example (N : ℕ) [NeZero N] :
    (q1PeriodicFrame2D N)ᴴ * q1PeriodicStiffness2D N * q1PeriodicFrame2D N = q1PeriodicEnergy2D N :=
  q1_periodic_tensor_stiffness N
example (N : ℕ) [NeZero N] :
    q1PeriodicFrame2D N * (q1PeriodicFrame2D N)ᴴ * q1PeriodicMass2D N = 1 :=
  q1_periodic_tensor_complete N
example (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    q1PeriodicEnergySymbol2D N k = 0 ↔ k = (0,0) := q1_periodic_energy_2d_eq_zero_iff N k
example (N : ℕ) [NeZero N] :
    q1PeriodicEnergy2D N * q1PeriodicEnergyGreen2D N = q1PeriodicMeanZero2D N ∧
    q1PeriodicEnergyGreen2D N * q1PeriodicEnergy2D N = q1PeriodicMeanZero2D N ∧
    q1PeriodicEnergy2D N * q1PeriodicEnergyGreen2D N * q1PeriodicEnergy2D N = q1PeriodicEnergy2D N ∧
    q1PeriodicEnergyGreen2D N * q1PeriodicEnergy2D N * q1PeriodicEnergyGreen2D N =
      q1PeriodicEnergyGreen2D N ∧
    (q1PeriodicEnergyGreen2D N)ᴴ = q1PeriodicEnergyGreen2D N ∧
    (q1PeriodicMeanZero2D N)ᴴ = q1PeriodicMeanZero2D N := q1_periodic_energy_green_2d N

-- Complete-grid reciprocal equations also cover the smallest even grid and the N=1 degeneration.
example : q1PeriodicEnergy2D 2 * q1PeriodicEnergyGreen2D 2 = q1PeriodicMeanZero2D 2 :=
  (q1_periodic_energy_green_2d 2).1
example : q1PeriodicEnergy2D 1 * q1PeriodicEnergyGreen2D 1 = q1PeriodicMeanZero2D 1 :=
  (q1_periodic_energy_green_2d 1).1

-- G20: one complete signed parameter square, without excluding the constant block.
example (c₁ c₂ : ℝ) (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1)
    (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1) :
    q1SymbolOperator c₁ c₂ * q1SymbolGreen c₁ c₂ = q1SymbolRangeProjection c₁ c₂ ∧
    q1SymbolGreen c₁ c₂ * q1SymbolOperator c₁ c₂ = q1SymbolRangeProjection c₁ c₂ ∧
    q1SymbolOperator c₁ c₂ * q1SymbolGreen c₁ c₂ * q1SymbolOperator c₁ c₂ =
      q1SymbolOperator c₁ c₂ ∧
    q1SymbolGreen c₁ c₂ * q1SymbolOperator c₁ c₂ * q1SymbolGreen c₁ c₂ =
      q1SymbolGreen c₁ c₂ ∧
    (q1SymbolGreen c₁ c₂)ᴴ = q1SymbolGreen c₁ c₂ ∧
    (q1SymbolRangeProjection c₁ c₂)ᴴ = q1SymbolRangeProjection c₁ c₂ :=
  q1_symbol_green_penrose c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁
example (c₁ c₂ : ℝ) (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1)
    (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1) :
    q1SymbolGreen c₁ c₂ - q1SymbolCoarseInverse c₁ c₂ = q1SymbolRitzCorrection c₁ c₂ :=
  q1_symbol_green_ritz_difference c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁
example (c₁ c₂ : ℝ) (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1)
    (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1) :
    ‖q1SymbolRitzCorrection c₁ c₂‖ ≤ (4/3 : ℝ) :=
  q1_symbol_ritz_correction_norm_all c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁
-- A negative endpoint pair retains the same three positive details.
example : q1SymbolRitzCorrection (-1) 1 = q1SymbolZeroGreen :=
  q1_symbol_zero_correction (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [q1SymbolCoarseValue])
example : ‖q1SymbolRitzCorrection (-1) 1‖ ≤ (1/12 : ℝ) :=
  q1_symbol_zero_correction_norm (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [q1SymbolCoarseValue])
-- All actual frequency pairs now consume the norm theorem, including (0,0).
example (N : ℕ) [NeZero N] (k l : Fin N) :
    ‖q1SymbolRitzCorrection (q1AliasCos N k) (q1AliasCos N l)‖ ≤ (4/3 : ℝ) :=
  q1_symbol_ritz_correction_norm_all _ _ (q1_alias_cos_bounds N k).1
    (q1_alias_cos_bounds N k).2 (q1_alias_cos_bounds N l).1 (q1_alias_cos_bounds N l).2
example : q1SymbolGreen (q1AliasCos 4 3) (q1AliasCos 4 2) -
    q1SymbolCoarseInverse (q1AliasCos 4 3) (q1AliasCos 4 2) =
      q1SymbolRitzCorrection (q1AliasCos 4 3) (q1AliasCos 4 2) :=
  q1_symbol_green_ritz_difference _ _ (q1_alias_cos_bounds 4 3).1
    (q1_alias_cos_bounds 4 3).2 (q1_alias_cos_bounds 4 2).1 (q1_alias_cos_bounds 4 2).2

-- G21: guards follow from exact integer labels, not numerical denominator promises.
example (N : ℕ) [NeZero N] (k : Fin N) (hk : k ≠ 0) :
    2/(N:ℝ) ≤ Real.sin (Real.pi * (k.val:ℝ)/(N:ℝ)) := q1_frequency_sin_lower N k hk
example (N : ℕ) [NeZero N] (k : Fin N) (hk : k ≠ 0) :
    4/(N:ℝ)^2 ≤ 3*(1-(q1AliasCos N k)^2)/(1+2*(q1AliasCos N k)^2) :=
  q1_frequency_t_lower N k hk
example (N : ℕ) [NeZero N] (k l : Fin N) (hne : (k,l) ≠ (0,0)) :
    16 * (1 / ((2*N:ℕ):ℝ))^2 ≤ q1SymbolCoarseValue (q1AliasCos N k) (q1AliasCos N l) :=
  q1_frequency_coarse_gap N k l hne
example : 16 * (1 / ((2*4:ℕ):ℝ))^2 ≤
    q1SymbolCoarseValue (q1AliasCos 4 3) (q1AliasCos 4 2) :=
  q1_frequency_coarse_gap 4 3 2 (by decide)

-- G22: all actual labels, with a block maximum bound rather than a sum of norms.
example (N : ℕ) [NeZero N] :
    q1AliasBlockOperator N * q1AliasBlockGreen N = q1AliasBlockProjection N ∧
    q1AliasBlockGreen N * q1AliasBlockOperator N = q1AliasBlockProjection N ∧
    q1AliasBlockOperator N * q1AliasBlockGreen N * q1AliasBlockOperator N = q1AliasBlockOperator N ∧
    q1AliasBlockGreen N * q1AliasBlockOperator N * q1AliasBlockGreen N = q1AliasBlockGreen N ∧
    (q1AliasBlockGreen N)ᴴ = q1AliasBlockGreen N ∧
    (q1AliasBlockProjection N)ᴴ = q1AliasBlockProjection N := q1_alias_block_green_penrose N
example (N : ℕ) [NeZero N] :
    q1AliasBlockGreen N - q1AliasBlockCoarseInverse N = q1AliasBlockCorrection N :=
  q1_alias_block_ritz_difference N
example (N : ℕ) [NeZero N] : ‖q1AliasBlockCorrection N‖ ≤ (4/3 : ℝ) :=
  q1_alias_block_correction_norm N
example (N : ℕ) [NeZero N] :
    ‖(q1FineEnergyScale N)⁻¹ • q1AliasBlockCorrection N‖ ≤
      (4/3 : ℝ) * (1 / ((2*N : ℕ) : ℝ))^2 := q1_alias_block_correction_scaled_norm N
-- Smallest coarse grid: only the constant coarse label, but the details survive.
example : q1AliasBlockCorrection 1 ((0,1),(0,0)) ((0,1),(0,0)) = (1/12 : ℂ) := by
  have hz : q1SymbolCoarseValue (q1AliasCos 1 0) (q1AliasCos 1 0) = 0 := by
    norm_num [q1AliasCos, q1SymbolCoarseValue]
  have hc := q1_symbol_zero_correction _ _ (q1_alias_cos_bounds 1 0).1
    (q1_alias_cos_bounds 1 0).2 (q1_alias_cos_bounds 1 0).1 (q1_alias_cos_bounds 1 0).2 hz
  simpa [q1AliasBlockCorrection, Matrix.blockDiagonal_apply, q1SymbolZeroGreen] using
    congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ => M (0,1) (0,1)) hc
example : ‖(q1FineEnergyScale 4)⁻¹ • q1AliasBlockCorrection 4‖ ≤ (1/48 : ℝ) := by
  have h := q1_alias_block_correction_scaled_norm 4
  norm_num at h ⊢
  exact h

#print axioms q1_alias_block_green_penrose
#print axioms q1_alias_block_ritz_difference
#print axioms q1_alias_block_correction_norm
#print axioms q1_alias_block_correction_scaled_norm
#print axioms q1_symbol_green_penrose
#print axioms q1_symbol_green_ritz_difference
#print axioms q1_symbol_ritz_correction_norm_all
#print axioms q1_frequency_coarse_gap
#print axioms q1_symbol_ritz_correction_norm
#print axioms q1_periodic_mass_galerkin
#print axioms q1_periodic_stiffness_galerkin
#print axioms q1_periodic_energy_green_2d
