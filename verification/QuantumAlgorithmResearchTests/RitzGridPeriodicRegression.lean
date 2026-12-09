import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicFourier
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicAlias
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicFrequencies
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SignedConsumer
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicCoordinates
import Mathlib.Tactic.FinCases
open Qatlib.Concepts.SpectralFilter.PhaseReadout

open Matrix
open QuantumAlgorithmResearch.RitzQuantumAccess

-- G11 binds the original nodal matrices for all inputs, not only eigenvectors.
example {N : ℕ} [NeZero N] (v : Fin N → ℂ) (i : Fin N) :
    (q1GridMass N *ᵥ v) i =
      (4*v i + v (q1Next i) + v (q1Prev i))/(6*(N:ℂ)) := q1_grid_mass_apply v i
example {N : ℕ} [NeZero N] (v : Fin N → ℂ) (i : Fin N) :
    (q1GridStiffness N *ᵥ v) i =
      (N:ℂ)*(2*v i-v (q1Next i)-v (q1Prev i)) := q1_grid_stiffness_apply v i
example {N : ℕ} [NeZero N] (v : Fin N → ℂ) (i : Fin (2*N)) :
    (q1GridInterpolation N *ᵥ v) i =
      if i.val%2=0 then v (q1CoarseFloor i)
      else (v (q1CoarseFloor i)+v (q1Next (q1CoarseFloor i)))/2 :=
  q1_grid_interpolation_apply v i

-- G12 does not silently recenter negative cosines or discard their coupling signs.
example (c : ℝ) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    (q1Rotation c).transpose * q1Rotation c = 1 ∧
      q1Rotation c * (q1Rotation c).transpose = 1 := q1_rotation_orthogonal_signed c hlo hhi
example (c : ℝ) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    (q1Rotation c).transpose * Matrix.diagonal ![q1Lambda c,q1Lambda (-c)] *
      q1Rotation c = q1RotatedSymbol c := q1_rotation_symbol_signed c hlo hhi
example (c : ℝ) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    ((1+c)/2)*Real.sqrt ((2+c)/3)/Real.sqrt ((1+2*c^2)/3)=q1PPlus c ∧
      ((1-c)/2)*Real.sqrt ((2-c)/3)/Real.sqrt ((1+2*c^2)/3)=q1PMinus c :=
  q1_mass_ratio_signed c hlo hhi
example (c₁ c₂ : ℝ) (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1)
    (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1) (hne : c₁^2 ≠ 1 ∨ c₂^2 ≠ 1) :
    q1SymbolSchur c₁ c₂ * (q1SymbolSchur c₁ c₂)⁻¹ = 1 ∧
      (q1SymbolSchur c₁ c₂)⁻¹ * q1SymbolSchur c₁ c₂ = 1 :=
  q1_symbol_schur_inverse_signed c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hne
example : q1SymbolSchur (-1) 0 * (q1SymbolSchur (-1) 0)⁻¹ = 1 ∧
    (q1SymbolSchur (-1) 0)⁻¹ * q1SymbolSchur (-1) 0 = 1 :=
  q1_symbol_schur_inverse_signed (-1) 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Or.inr (by norm_num))

-- G13: the same complete QFT gives both directions of each matrix identity.
example (N : ℕ) [NeZero N] :
    (QFTMatrix N)ᴴ * QFTMatrix N = 1 ∧ QFTMatrix N * (QFTMatrix N)ᴴ = 1 :=
  q1_grid_fourier_unitary N
example (N : ℕ) [NeZero N] : q1GridMass N * QFTMatrix N = QFTMatrix N *
    Matrix.diagonal (fun k => (q1PeriodicMassSymbol N k : ℂ)) := q1_grid_mass_fourier N
example (N : ℕ) [NeZero N] : q1GridStiffness N * QFTMatrix N = QFTMatrix N *
    Matrix.diagonal (fun k => (q1PeriodicStiffnessSymbol N k : ℂ)) := q1_grid_stiffness_fourier N
example (N : ℕ) [NeZero N] :
    (QFTMatrix N)ᴴ * q1GridMass N * QFTMatrix N =
      Matrix.diagonal (fun k => (q1PeriodicMassSymbol N k : ℂ)) ∧
    (QFTMatrix N)ᴴ * q1GridStiffness N * QFTMatrix N =
      Matrix.diagonal (fun k => (q1PeriodicStiffnessSymbol N k : ℂ)) ∧
    q1GridMass N = QFTMatrix N *
      Matrix.diagonal (fun k => (q1PeriodicMassSymbol N k : ℂ)) * (QFTMatrix N)ᴴ ∧
    q1GridStiffness N = QFTMatrix N *
      Matrix.diagonal (fun k => (q1PeriodicStiffnessSymbol N k : ℂ)) * (QFTMatrix N)ᴴ :=
  q1_grid_fourier_diagonal N

-- G14: every coarse column, including the negative-cosine half, uses actual interpolation.
example (N : ℕ) [NeZero N] (k : Fin N) :
    q1GridInterpolation N *ᵥ (fun j => QFTMatrix N j k) =
      (((1+q1AliasCos N k)/Real.sqrt 2 : ℝ):ℂ) •
        (fun i => QFTMatrix (2*N) i (q1AliasIndex N 0 k)) +
      (((1-q1AliasCos N k)/Real.sqrt 2 : ℝ):ℂ) •
        (fun i => QFTMatrix (2*N) i (q1AliasIndex N 1 k)) := q1_grid_interpolation_qft N k

-- G15: unique actual coarse zero mode; no artificial nonzero promise on labels.
example (N : ℕ) [NeZero N] (k : Fin N) :
    q1PeriodicCos (2*N) (q1AliasIndex N 0 k) = q1AliasCos N k := q1_alias_cos_low N k
example (N : ℕ) [NeZero N] (k : Fin N) :
    q1PeriodicCos (2*N) (q1AliasIndex N 1 k) = -q1AliasCos N k := q1_alias_cos_high N k
example (N : ℕ) [NeZero N] (k : Fin N) :
    q1PeriodicCos N k = 2*(q1AliasCos N k)^2-1 := q1_alias_cos_coarse N k
example (N : ℕ) [NeZero N] (k : Fin N) :
    (q1AliasCos N k)^2=1 ↔ k=0 := q1_alias_cos_sq_eq_one_iff N k

-- An actual negative representative, which the old c≥0 certificate could not consume.
example : q1AliasCos 4 (3 : Fin 4) = -Real.sqrt 2 / 2 := by
  change Real.cos (Real.pi * 3 / 4) = _
  rw [show Real.pi * 3 / 4 = Real.pi - Real.pi / 4 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_four]
  ring

-- The one-node coarse grid keeps both odd-row contributions, even when they coincide.
example : q1GridInterpolation 1 *ᵥ (fun _ : Fin 1 => (1 : ℂ)) =
    fun _ : Fin 2 => (1 : ℂ) := by
  funext i
  fin_cases i <;> norm_num [q1GridInterpolation, Matrix.mulVec, dotProduct, Fin.sum_univ_one]

-- Bind the full signed coupling certificate, not merely its inverse consumer.
example (c₁ c₂ : ℝ) (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1)
    (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1) (hne : c₁^2 ≠ 1 ∨ c₂^2 ≠ 1) :
    let t : ℝ → ℝ := fun c => 3*(1-c^2)/(1+2*c^2)
    let r : ℝ → ℝ := fun c => 3*c/Real.sqrt (4-c^2)
    let s : ℝ → ℝ := fun c => 12*(1+2*c^2)/(4-c^2)
    (0 ≤ t c₁ ∧ t c₁ ≤ 3 ∧ (r c₁)^2 ≤ 3 ∧ 3 ≤ s c₁ ∧ s c₁ ≤ 12) ∧
    (0 ≤ t c₂ ∧ t c₂ ≤ 3 ∧ (r c₂)^2 ≤ 3 ∧ 3 ≤ s c₂ ∧ s c₂ ≤ 12) ∧
    0 < t c₁+t c₂ ∧ (t c₂*r c₂/(t c₁+t c₂))^2 +
      (t c₁*r c₁/(t c₁+t c₂))^2 ≤ 3 :=
  q1_alias_coupling_bound_signed c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hne
example (c₁ c₂ : ℝ) (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1)
    (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1) (hne : c₁^2 ≠ 1 ∨ c₂^2 ≠ 1) (z : Fin 3 → ℂ) :
    3*(∑ i, Complex.normSq (z i)) ≤
      (dotProduct (star z) (q1SymbolSchur c₁ c₂ *ᵥ z)).re :=
  q1_symbol_schur_lower_signed c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hne z

-- G16: the complete physical frame includes the mass matrix in its inverse.
example (N : ℕ) [NeZero N] :
    (q1PeriodicFrame N)ᴴ * q1GridMass N * q1PeriodicFrame N = 1 := q1_periodic_frame_mass N
example (N : ℕ) [NeZero N] :
    (q1PeriodicFrame N)ᴴ * q1GridStiffness N * q1PeriodicFrame N = q1PeriodicEnergy N :=
  q1_periodic_frame_stiffness N
example (N : ℕ) [NeZero N] : q1GridStiffness N * q1PeriodicFrame N =
    q1GridMass N * q1PeriodicFrame N * q1PeriodicEnergy N := q1_periodic_frame_invariant N
example (N : ℕ) [NeZero N] :
    q1PeriodicFrame N * (q1PeriodicFrame N)ᴴ * q1GridMass N = 1 := q1_periodic_frame_complete N

#print axioms q1_periodic_frame_complete
#print axioms q1_periodic_frame_invariant
#print axioms q1_grid_fourier_diagonal
#print axioms q1_grid_interpolation_qft
#print axioms q1_alias_cos_sq_eq_one_iff
#print axioms q1_rotation_symbol_signed
#print axioms q1_symbol_schur_inverse_signed
