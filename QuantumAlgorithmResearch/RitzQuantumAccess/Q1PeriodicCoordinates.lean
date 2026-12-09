import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicCoordinatesData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicFourier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-!
# Complete physical mass coordinates on every periodic Q1 grid

The synthesis frame is the full existing QFT followed by the inverse square
roots of the actual, strictly positive mass eigenvalues. The proofs establish
physical mass orthonormality, complete reconstruction, and the generalized
stiffness action. They do not identify the nodal Euclidean norm with the physical
mass norm, nor invert the constant zero-energy mode.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix

/-- The physical stiffness multiplier is derived from the ratio of the actual
raw stiffness and mass symbols, with the full `N^2` mesh factor. -/
theorem q1_periodic_energy_factor (N : ℕ) [NeZero N] (k : Fin N) :
    q1PeriodicStiffnessSymbol N k =
      q1PeriodicMassSymbol N k * q1PeriodicEnergySymbol N k := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hc : 0 < 2 + q1PeriodicCos N k := by
    have h := Real.neg_one_le_cos (q1PeriodicAngle N k)
    unfold q1PeriodicCos
    linarith
  unfold q1PeriodicStiffnessSymbol q1PeriodicMassSymbol q1PeriodicEnergySymbol q1Lambda
  field_simp [hN, hc.ne']
  ring

private theorem q1_periodic_normalizer_adjoint (N : ℕ) :
    (q1PeriodicNormalizer N)ᴴ = q1PeriodicNormalizer N := by
  simp [q1PeriodicNormalizer, Matrix.diagonal_conjTranspose]

private theorem q1_periodic_normalizer_mass (N : ℕ) [NeZero N] :
    (q1PeriodicNormalizer N)ᴴ *
        Matrix.diagonal (fun k => (q1PeriodicMassSymbol N k : ℂ)) *
      q1PeriodicNormalizer N = 1 := by
  rw [q1_periodic_normalizer_adjoint]
  simp only [q1PeriodicNormalizer, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext k
  have hpos := q1_periodic_mass_symbol_pos N k
  have hs : (Real.sqrt (q1PeriodicMassSymbol N k) : ℂ) ^ 2 =
      (q1PeriodicMassSymbol N k : ℂ) := by
    exact_mod_cast Real.sq_sqrt hpos.le
  have hne : (Real.sqrt (q1PeriodicMassSymbol N k) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  rw [← hs]
  simp [pow_two, hne]

private theorem q1_periodic_spectral_factor (N : ℕ) [NeZero N] :
    Matrix.diagonal (fun k => (q1PeriodicStiffnessSymbol N k : ℂ)) =
      Matrix.diagonal (fun k => (q1PeriodicMassSymbol N k : ℂ)) *
        q1PeriodicEnergy N := by
  unfold q1PeriodicEnergy
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  exact_mod_cast q1_periodic_energy_factor N k

/-- The complete actual Fourier synthesis is orthonormal in physical mass,
not in the raw nodal Euclidean inner product. -/
theorem q1_periodic_frame_mass (N : ℕ) [NeZero N] :
    (q1PeriodicFrame N)ᴴ * q1GridMass N * q1PeriodicFrame N = 1 := by
  calc
    _ = (q1PeriodicNormalizer N)ᴴ *
        ((QFTMatrix N)ᴴ * q1GridMass N * QFTMatrix N) *
          q1PeriodicNormalizer N := by
      simp only [q1PeriodicFrame, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (q1PeriodicNormalizer N)ᴴ *
        Matrix.diagonal (fun k => (q1PeriodicMassSymbol N k : ℂ)) *
          q1PeriodicNormalizer N := by rw [(q1_grid_fourier_diagonal N).1]
    _ = 1 := q1_periodic_normalizer_mass N

/-- The complete frame intertwines the actual generalized stiffness/mass pair
with the explicit physical energy operator. -/
theorem q1_periodic_frame_invariant (N : ℕ) [NeZero N] :
    q1GridStiffness N * q1PeriodicFrame N =
      q1GridMass N * q1PeriodicFrame N * q1PeriodicEnergy N := by
  have hcomm : q1PeriodicEnergy N * q1PeriodicNormalizer N =
      q1PeriodicNormalizer N * q1PeriodicEnergy N := by
    exact (Matrix.commute_diagonal _ _).eq
  calc
    _ = (q1GridStiffness N * QFTMatrix N) * q1PeriodicNormalizer N := by
      simp only [q1PeriodicFrame, Matrix.mul_assoc]
    _ = (QFTMatrix N *
        Matrix.diagonal (fun k => (q1PeriodicStiffnessSymbol N k : ℂ))) *
          q1PeriodicNormalizer N := by rw [q1_grid_stiffness_fourier]
    _ = QFTMatrix N *
        (Matrix.diagonal (fun k => (q1PeriodicMassSymbol N k : ℂ)) *
          (q1PeriodicEnergy N * q1PeriodicNormalizer N)) := by
      rw [q1_periodic_spectral_factor]
      simp only [Matrix.mul_assoc]
    _ = ((QFTMatrix N *
        Matrix.diagonal (fun k => (q1PeriodicMassSymbol N k : ℂ))) *
          q1PeriodicNormalizer N) * q1PeriodicEnergy N := by
      rw [hcomm]
      simp only [Matrix.mul_assoc]
    _ = q1GridMass N * q1PeriodicFrame N * q1PeriodicEnergy N := by
      rw [← q1_grid_mass_fourier]
      simp only [q1PeriodicFrame, Matrix.mul_assoc]

/-- The physical stiffness form has the explicit complete diagonal energy
matrix; no energy equality is included among the inputs. -/
theorem q1_periodic_frame_stiffness (N : ℕ) [NeZero N] :
    (q1PeriodicFrame N)ᴴ * q1GridStiffness N * q1PeriodicFrame N =
      q1PeriodicEnergy N := by
  rw [Matrix.mul_assoc, q1_periodic_frame_invariant]
  simp only [← Matrix.mul_assoc]
  rw [q1_periodic_frame_mass, Matrix.one_mul]

/-- All nodal vectors are reconstructed by the physical mass-coordinate frame.
The adjoint is followed by the actual mass matrix; this is not nodal unitarity. -/
theorem q1_periodic_frame_complete (N : ℕ) [NeZero N] :
    q1PeriodicFrame N * (q1PeriodicFrame N)ᴴ * q1GridMass N = 1 := by
  have h := mul_eq_one_comm.mp (q1_periodic_frame_mass N)
  simpa only [Matrix.mul_assoc] using h

end QuantumAlgorithmResearch.RitzQuantumAccess
