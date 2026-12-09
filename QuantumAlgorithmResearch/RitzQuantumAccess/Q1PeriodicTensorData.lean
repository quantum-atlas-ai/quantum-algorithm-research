import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicCoordinatesData
import Mathlib.LinearAlgebra.Matrix.Kronecker
/-!
# Full two-dimensional periodic Q1 data

All coarse and fine frequencies belong to the same grid here. The diagonal
reciprocal explicitly annihilates only the constant mode; it is not the ordinary
inverse of a singular matrix. Physical frame identities are proved separately.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix
open scoped Kronecker

/-- Assembled tensor-product mass matrix on the full `N × N` nodal grid. -/
noncomputable def q1PeriodicMass2D (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  q1GridMass N ⊗ₖ q1GridMass N

/-- Assembled constant-coefficient Q1 stiffness on the full periodic grid. -/
noncomputable def q1PeriodicStiffness2D (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  q1GridStiffness N ⊗ₖ q1GridMass N + q1GridMass N ⊗ₖ q1GridStiffness N

/-- The full physical mass-coordinate synthesis, not a selected alias frame. -/
noncomputable def q1PeriodicFrame2D (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  q1PeriodicFrame N ⊗ₖ q1PeriodicFrame N

/-- The physical energy at a genuine two-dimensional frequency. -/
noncomputable def q1PeriodicEnergySymbol2D (N : ℕ) (k : Fin N × Fin N) : ℝ :=
  q1PeriodicEnergySymbol N k.1 + q1PeriodicEnergySymbol N k.2

/-- Complete physical-coordinate energy matrix, including the constant zero mode. -/
noncomputable def q1PeriodicEnergy2D (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.diagonal fun k => (q1PeriodicEnergySymbol2D N k : ℂ)

/-- Spectral reciprocal with the one constant mode explicitly removed. -/
noncomputable def q1PeriodicEnergyGreen2D (N : ℕ) [NeZero N] :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.diagonal fun k => if k = (0,0) then 0 else (q1PeriodicEnergySymbol2D N k : ℂ)⁻¹

/-- Mean-zero projection in the complete physical Fourier coordinates. -/
def q1PeriodicMeanZero2D (N : ℕ) [NeZero N] :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.diagonal fun k => if k = (0,0) then 0 else 1

/-- Candidate Green matrix from nodal dual loads to nodal coefficients. -/
noncomputable def q1PeriodicGreen2D (N : ℕ) [NeZero N] :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  q1PeriodicFrame2D N * q1PeriodicEnergyGreen2D N * (q1PeriodicFrame2D N)ᴴ

end QuantumAlgorithmResearch.RitzQuantumAccess
