import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicTransferData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicAlias
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicFrequencies
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicCoordinates
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SignedSymbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-!
# Complete Fourier and physical-mass coarse transfer

The two-alias matrices represent the actual full nodal interpolator. All coarse
frequencies are retained, including the negative-cosine representatives. A sparse
matrix identity is not by itself a state-preparation or circuit-cost theorem.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix

/-- Both alias and coarse label are determined by the fine frequency. -/
theorem q1_alias_index_eq_iff (N : ℕ) (e f : Fin 2) (k l : Fin N) :
    q1AliasIndex N e k = q1AliasIndex N f l ↔ e = f ∧ k = l := by
  constructor
  · intro h
    have hp : (e,k) = (f,l) := finProdFinEquiv.injective h
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Every column of the actual nodal interpolator is represented in one matrix identity. -/
theorem q1_grid_interpolation_fourier_matrix (N : ℕ) [NeZero N] :
    q1GridInterpolation N * QFTMatrix N =
      QFTMatrix (2*N) * q1PeriodicFourierTransfer N := by
  ext i k
  change (q1GridInterpolation N *ᵥ (fun j => QFTMatrix N j k)) i = _
  rw [q1_grid_interpolation_qft]
  simp [q1PeriodicFourierTransfer, Matrix.mul_apply, mul_add, add_mul, Finset.sum_add_distrib,
    mul_ite, ite_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The full transfer in the unitary Fourier coordinates, not a single column. -/
theorem q1_grid_interpolation_fourier (N : ℕ) [NeZero N] :
    (QFTMatrix (2*N))ᴴ * q1GridInterpolation N * QFTMatrix N =
      q1PeriodicFourierTransfer N := by
  rw [Matrix.mul_assoc, q1_grid_interpolation_fourier_matrix,
    ← Matrix.mul_assoc, (q1_grid_fourier_unitary (2*N)).1, Matrix.one_mul]

/-- Actual mass eigenvalue of the first fine alias. -/
theorem q1_alias_mass_low (N : ℕ) [NeZero N] (k : Fin N) :
    q1PeriodicMassSymbol (2*N) (q1AliasIndex N 0 k) =
      (2 + q1AliasCos N k) / (6 * (N : ℝ)) := by
  rw [q1PeriodicMassSymbol, q1_alias_cos_low]
  push_cast
  ring

/-- Actual mass eigenvalue of the second fine alias. -/
theorem q1_alias_mass_high (N : ℕ) [NeZero N] (k : Fin N) :
    q1PeriodicMassSymbol (2*N) (q1AliasIndex N 1 k) =
      (2 - q1AliasCos N k) / (6 * (N : ℝ)) := by
  rw [q1PeriodicMassSymbol, q1_alias_cos_high]
  push_cast
  ring

/-- Actual coarse mass eigenvalue at the same integer label. -/
theorem q1_alias_mass_coarse (N : ℕ) (k : Fin N) :
    q1PeriodicMassSymbol N k = (1 + 2 * (q1AliasCos N k)^2) / (3 * (N : ℝ)) := by
  rw [q1PeriodicMassSymbol, q1_alias_cos_coarse]
  ring

private theorem q1_normalized_mass_ratio (N : ℕ) [NeZero N]
    (c : ℝ) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    ((1+c)/Real.sqrt 2) * Real.sqrt ((2+c)/(6*(N:ℝ))) /
        Real.sqrt ((1+2*c^2)/(3*(N:ℝ))) = q1PPlus c ∧
    ((1-c)/Real.sqrt 2) * Real.sqrt ((2-c)/(6*(N:ℝ))) /
        Real.sqrt ((1+2*c^2)/(3*(N:ℝ))) = q1PMinus c := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (NeZero.pos N)
  have hD : 0 < 1 + 2*c^2 := by positivity
  have hq (a : ℝ) (ha : 0 ≤ a) :
      Real.sqrt (a/(6*(N:ℝ))) / Real.sqrt ((1+2*c^2)/(3*(N:ℝ))) =
        Real.sqrt (a/(1+2*c^2)) / Real.sqrt 2 := by
    rw [← Real.sqrt_div (div_nonneg ha (by positivity))]
    have hf : (a/(6*(N:ℝ))) / ((1+2*c^2)/(3*(N:ℝ))) = (a/(1+2*c^2))/2 := by
      field_simp [hN.ne', hD.ne']
      ring
    rw [hf, Real.sqrt_div (div_nonneg ha hD.le)]
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  constructor
  · calc
      _ = ((1+c)/Real.sqrt 2) *
          (Real.sqrt ((2+c)/(6*(N:ℝ))) / Real.sqrt ((1+2*c^2)/(3*(N:ℝ)))) := by ring
      _ = ((1+c)/Real.sqrt 2) * (Real.sqrt ((2+c)/(1+2*c^2))/Real.sqrt 2) := by
        rw [hq (2+c) (by linarith)]
      _ = q1PPlus c := by
        rw [div_mul_div_comm, hs]
        unfold q1PPlus
        ring
  · calc
      _ = ((1-c)/Real.sqrt 2) *
          (Real.sqrt ((2-c)/(6*(N:ℝ))) / Real.sqrt ((1+2*c^2)/(3*(N:ℝ)))) := by ring
      _ = ((1-c)/Real.sqrt 2) * (Real.sqrt ((2-c)/(1+2*c^2))/Real.sqrt 2) := by
        rw [hq (2-c) (by linarith)]
      _ = q1PMinus c := by
        rw [div_mul_div_comm, hs]
        unfold q1PMinus
        ring

private theorem q1_inverse_mass_weight (a p mf mc : ℝ) (hf : 0 < mf) (hc : 0 < mc)
    (h : a * Real.sqrt mf / Real.sqrt mc = p) :
    (a : ℂ) * (Real.sqrt mc : ℂ)⁻¹ = (Real.sqrt mf : ℂ)⁻¹ * (p : ℂ) := by
  have hf' : (Real.sqrt mf : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hf).ne'
  have hc' : (Real.sqrt mc : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hc).ne'
  have hh : (p : ℂ) = (a : ℂ) * (Real.sqrt mf : ℂ) / (Real.sqrt mc : ℂ) := by
    exact_mod_cast h.symm
  rw [hh]
  field_simp [hf', hc']

/-- The explicit two-alias weights account for the actual coarse and fine masses. -/
theorem q1_periodic_transfer_normalizers (N : ℕ) [NeZero N] :
    q1PeriodicFourierTransfer N * q1PeriodicNormalizer N =
      q1PeriodicNormalizer (2*N) * q1PeriodicMassTransfer N := by
  ext i k
  simp only [q1PeriodicNormalizer, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hb := q1_alias_cos_bounds N k
  have hr := q1_normalized_mass_ratio N (q1AliasCos N k) hb.1 hb.2
  have hlow : q1AliasIndex N 0 k ≠ q1AliasIndex N 1 k := by
    simp [q1_alias_index_eq_iff]
  by_cases hi : i = q1AliasIndex N 0 k
  · subst i
    simp only [q1PeriodicFourierTransfer, q1PeriodicMassTransfer,
      if_neg hlow, add_zero]
    apply q1_inverse_mass_weight _ _ _ _
      (q1_periodic_mass_symbol_pos (2*N) _) (q1_periodic_mass_symbol_pos N _)
    rw [q1_alias_mass_low, q1_alias_mass_coarse]
    exact hr.1
  · by_cases hj : i = q1AliasIndex N 1 k
    · subst i
      simp only [q1PeriodicFourierTransfer, q1PeriodicMassTransfer, if_neg hi,
        zero_add]
      apply q1_inverse_mass_weight _ _ _ _
        (q1_periodic_mass_symbol_pos (2*N) _) (q1_periodic_mass_symbol_pos N _)
      rw [q1_alias_mass_high, q1_alias_mass_coarse]
      exact hr.2
    · simp [q1PeriodicFourierTransfer, q1PeriodicMassTransfer, hi, hj]

/-- All actual coarse physical Fourier columns embed with the stated mass weights. -/
theorem q1_grid_interpolation_mass_matrix (N : ℕ) [NeZero N] :
    q1GridInterpolation N * q1PeriodicFrame N =
      q1PeriodicFrame (2*N) * q1PeriodicMassTransfer N := by
  simp only [q1PeriodicFrame, ← Matrix.mul_assoc]
  rw [q1_grid_interpolation_fourier_matrix, Matrix.mul_assoc,
    q1_periodic_transfer_normalizers, ← Matrix.mul_assoc]

/-- The complete mass transfer has one pair of weights per coarse frequency. -/
theorem q1_periodic_mass_transfer_alias (N : ℕ) (e : Fin 2) (k l : Fin N) :
    q1PeriodicMassTransfer N (q1AliasIndex N e k) l =
      if k = l then
        (if e = 0 then (q1PPlus (q1AliasCos N l) : ℂ) else (q1PMinus (q1AliasCos N l) : ℂ))
      else 0 := by
  fin_cases e <;> simp [q1PeriodicMassTransfer, q1_alias_index_eq_iff]

/-- The full physical coarse embedding is an isometry, including every coarse mode. -/
theorem q1_periodic_mass_transfer_isometry (N : ℕ) [NeZero N] :
    (q1PeriodicMassTransfer N)ᴴ * q1PeriodicMassTransfer N = 1 := by
  ext k l
  rw [Matrix.mul_apply, ← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := N)),
    Fintype.sum_prod_type, Fin.sum_univ_two]
  change (∑ j : Fin N, star (q1PeriodicMassTransfer N (q1AliasIndex N 0 j) k) *
      q1PeriodicMassTransfer N (q1AliasIndex N 0 j) l) +
    (∑ j : Fin N, star (q1PeriodicMassTransfer N (q1AliasIndex N 1 j) k) *
      q1PeriodicMassTransfer N (q1AliasIndex N 1 j) l) = _
  simp only [q1_periodic_mass_transfer_alias]
  by_cases hkl : k = l
  · subst l
    have hb := q1_alias_cos_bounds N k
    have hn := q1_p_norm_sq_signed (q1AliasCos N k) hb.1 hb.2
    simp
    rw [pow_two, pow_two] at hn
    exact_mod_cast hn
  · simp [hkl, Ne.symm hkl, mul_ite]

private theorem q1_periodic_transfer_energy_weight (N : ℕ) [NeZero N] (k : Fin N) :
    q1PPlus (q1AliasCos N k) * q1PeriodicEnergySymbol (2*N) (q1AliasIndex N 0 k) *
        q1PPlus (q1AliasCos N k) +
      q1PMinus (q1AliasCos N k) * q1PeriodicEnergySymbol (2*N) (q1AliasIndex N 1 k) *
        q1PMinus (q1AliasCos N k) = q1PeriodicEnergySymbol N k := by
  let c := q1AliasCos N k
  have hb := q1_alias_cos_bounds N k
  have hr := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0)
    (q1_rotation_symbol_signed c hb.1 hb.2)
  simp [q1Rotation, q1RotatedSymbol, Matrix.mul_apply, Fin.sum_univ_two] at hr
  have ht : q1Lambda (2*c^2-1) = 4*(3*(1-c^2)/(1+2*c^2)) := by
    unfold q1Lambda
    rw [show 2+(2*c^2-1)=1+2*c^2 by ring]
    ring
  unfold q1PeriodicEnergySymbol
  rw [q1_alias_cos_low, q1_alias_cos_high, q1_alias_cos_coarse]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  change q1PPlus c * ((2*(N:ℝ))^2*q1Lambda c) * q1PPlus c +
    q1PMinus c * ((2*(N:ℝ))^2*q1Lambda (-c)) * q1PMinus c =
    (N:ℝ)^2*q1Lambda (2*c^2-1)
  calc
    _ = (2*(N:ℝ))^2 *
        (q1PPlus c*q1Lambda c*q1PPlus c + q1PMinus c*q1Lambda (-c)*q1PMinus c) := by ring
    _ = (2*(N:ℝ))^2 * (3*(1-c^2)/(1+2*c^2)) := by rw [hr]
    _ = (N:ℝ)^2*q1Lambda (2*c^2-1) := by rw [ht]; ring

/-- The actual coarse energy is preserved by the complete mass-coordinate embedding. -/
theorem q1_periodic_mass_transfer_energy (N : ℕ) [NeZero N] :
    (q1PeriodicMassTransfer N)ᴴ * q1PeriodicEnergy (2*N) * q1PeriodicMassTransfer N =
      q1PeriodicEnergy N := by
  ext k l
  rw [Matrix.mul_apply, ← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := N)),
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [q1PeriodicEnergy, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  change (∑ j : Fin N, star (q1PeriodicMassTransfer N (q1AliasIndex N 0 j) k) *
      (q1PeriodicEnergySymbol (2*N) (q1AliasIndex N 0 j) : ℂ) *
      q1PeriodicMassTransfer N (q1AliasIndex N 0 j) l) +
    (∑ j : Fin N, star (q1PeriodicMassTransfer N (q1AliasIndex N 1 j) k) *
      (q1PeriodicEnergySymbol (2*N) (q1AliasIndex N 1 j) : ℂ) *
      q1PeriodicMassTransfer N (q1AliasIndex N 1 j) l) = _
  simp only [q1_periodic_mass_transfer_alias]
  by_cases hkl : k = l
  · subst l
    simp
    exact_mod_cast q1_periodic_transfer_energy_weight N k
  · simp [hkl, Ne.symm hkl, mul_ite]

private theorem q1_periodic_frame_form_injective (N : ℕ) [NeZero N]
    (A B : Matrix (Fin N) (Fin N) ℂ)
    (h : (q1PeriodicFrame N)ᴴ * A * q1PeriodicFrame N =
      (q1PeriodicFrame N)ᴴ * B * q1PeriodicFrame N) : A = B := by
  let Y := (q1PeriodicFrame N)ᴴ * q1GridMass N
  have hr : q1PeriodicFrame N * Y = 1 := by
    simpa only [Y, Matrix.mul_assoc] using q1_periodic_frame_complete N
  have hl : Yᴴ * (q1PeriodicFrame N)ᴴ = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose hr
  calc
    A = (Yᴴ * (q1PeriodicFrame N)ᴴ) * A * (q1PeriodicFrame N * Y) := by rw [hl, hr]; simp
    _ = Yᴴ * ((q1PeriodicFrame N)ᴴ * A * q1PeriodicFrame N) * Y := by
      simp only [Matrix.mul_assoc]
    _ = Yᴴ * ((q1PeriodicFrame N)ᴴ * B * q1PeriodicFrame N) * Y := by rw [h]
    _ = (Yᴴ * (q1PeriodicFrame N)ᴴ) * B * (q1PeriodicFrame N * Y) := by
      simp only [Matrix.mul_assoc]
    _ = B := by rw [hl, hr]; simp

private theorem q1_periodic_coarse_form (N : ℕ) [NeZero N]
    (A : Matrix (Fin (2*N)) (Fin (2*N)) ℂ) :
    (q1PeriodicFrame N)ᴴ * ((q1GridInterpolation N)ᴴ * A * q1GridInterpolation N) *
        q1PeriodicFrame N =
      (q1PeriodicMassTransfer N)ᴴ * ((q1PeriodicFrame (2*N))ᴴ * A * q1PeriodicFrame (2*N)) *
        q1PeriodicMassTransfer N := by
  calc
    _ = (q1GridInterpolation N * q1PeriodicFrame N)ᴴ * A *
        (q1GridInterpolation N * q1PeriodicFrame N) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (q1PeriodicFrame (2*N) * q1PeriodicMassTransfer N)ᴴ * A *
        (q1PeriodicFrame (2*N) * q1PeriodicMassTransfer N) := by
      rw [q1_grid_interpolation_mass_matrix]
    _ = _ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Full raw-matrix Galerkin mass identity for every positive periodic grid size. -/
theorem q1_periodic_mass_galerkin (N : ℕ) [NeZero N] :
    (q1GridInterpolation N)ᴴ * q1GridMass (2*N) * q1GridInterpolation N = q1GridMass N := by
  apply q1_periodic_frame_form_injective N
  rw [q1_periodic_coarse_form, q1_periodic_frame_mass, Matrix.mul_one,
    q1_periodic_mass_transfer_isometry, q1_periodic_frame_mass]

/-- Full raw-matrix Galerkin stiffness identity, with the same actual interpolator. -/
theorem q1_periodic_stiffness_galerkin (N : ℕ) [NeZero N] :
    (q1GridInterpolation N)ᴴ * q1GridStiffness (2*N) * q1GridInterpolation N =
      q1GridStiffness N := by
  apply q1_periodic_frame_form_injective N
  rw [q1_periodic_coarse_form, q1_periodic_frame_stiffness,
    q1_periodic_mass_transfer_energy, q1_periodic_frame_stiffness]

end QuantumAlgorithmResearch.RitzQuantumAccess
