import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicTransferData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicTensorData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SymbolGreenData
import Mathlib.Data.Matrix.Block
import Mathlib.Logic.Equiv.Prod
/-!
# Full-grid alias coordinates and block operators

`Matrix.blockDiagonal` places the small within-block coordinate first, followed
by the coarse-frequency label. The transformations below use that actual order.
They do not assume unitarity or an energy/Ritz identity.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix
open scoped Kronecker

/-- Two-bit alias coordinate, then the genuine two-dimensional coarse frequency. -/
abbrev Q1AliasCoords (N : ℕ) := (Fin 2 × Fin 2) × (Fin N × Fin N)

/-- All one-dimensional signed rotations as a block-diagonal matrix. -/
noncomputable def q1AliasBlockRotation (N : ℕ) :
    Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℂ :=
  Matrix.blockDiagonal fun k => (q1Rotation (q1AliasCos N k)).map Complex.ofReal

/-- The same complete rotations, with rows relabeled to actual fine frequencies. -/
noncomputable def q1PeriodicAliasTransform (N : ℕ) :
    Matrix (Fin (2*N)) (Fin 2 × Fin N) ℂ :=
  (q1AliasBlockRotation N).submatrix (finProdFinEquiv.symm) id

/-- Regroup tensor alias labels without changing either coordinate or frequency. -/
def q1AliasTensorShuffle (N : ℕ) : Q1AliasCoords N ≃
    ((Fin 2 × Fin N) × (Fin 2 × Fin N)) :=
  Equiv.prodProdProdComm (Fin 2) (Fin 2) (Fin N) (Fin N)

/-- Complete two-dimensional change from grouped alias coordinates to fine Fourier coordinates. -/
noncomputable def q1PeriodicAliasTransform2D (N : ℕ) :
    Matrix (Fin (2*N) × Fin (2*N)) (Q1AliasCoords N) ℂ :=
  (q1PeriodicAliasTransform N ⊗ₖ q1PeriodicAliasTransform N).submatrix id
    (q1AliasTensorShuffle N)

/-- The actual scale on a fine grid of size `2*N` in each direction. -/
noncomputable def q1FineEnergyScale (N : ℕ) : ℝ := ((2*N : ℕ) : ℝ)^2

/-- Dimensionless signed operator in every genuine coarse-frequency block. -/
noncomputable def q1AliasBlockOperator (N : ℕ) : Matrix (Q1AliasCoords N) (Q1AliasCoords N) ℂ :=
  Matrix.blockDiagonal fun k : Fin N × Fin N =>
    q1SymbolOperator (q1AliasCos N k.1) (q1AliasCos N k.2)

/-- Green blocks, including the explicit constant-mode branch. -/
noncomputable def q1AliasBlockGreen (N : ℕ) : Matrix (Q1AliasCoords N) (Q1AliasCoords N) ℂ :=
  Matrix.blockDiagonal fun k : Fin N × Fin N =>
    q1SymbolGreen (q1AliasCos N k.1) (q1AliasCos N k.2)

/-- Complete coarse inverse lifted into each block, including its zero mode. -/
noncomputable def q1AliasBlockCoarseInverse (N : ℕ) : Matrix (Q1AliasCoords N) (Q1AliasCoords N) ℂ :=
  Matrix.blockDiagonal fun k : Fin N × Fin N =>
    q1SymbolCoarseInverse (q1AliasCos N k.1) (q1AliasCos N k.2)

/-- All explicit Ritz corrections, with no sum over their operator norms. -/
noncomputable def q1AliasBlockCorrection (N : ℕ) : Matrix (Q1AliasCoords N) (Q1AliasCoords N) ℂ :=
  Matrix.blockDiagonal fun k : Fin N × Fin N =>
    q1SymbolRitzCorrection (q1AliasCos N k.1) (q1AliasCos N k.2)

/-- Range projections associated with the same complete collection of Green blocks. -/
noncomputable def q1AliasBlockProjection (N : ℕ) : Matrix (Q1AliasCoords N) (Q1AliasCoords N) ℂ :=
  Matrix.blockDiagonal fun k : Fin N × Fin N =>
    q1SymbolRangeProjection (q1AliasCos N k.1) (q1AliasCos N k.2)

/-- The actual coarse Fourier register included at coordinate `00` in every block. -/
noncomputable def q1AliasCoarseInclusion (N : ℕ) :
    Matrix (Q1AliasCoords N) (Fin N × Fin N) ℂ :=
  fun ek k => if ek = ((0,0),k) then 1 else 0

/-- Full tensor mass-coordinate coarse embedding from the original interpolator. -/
noncomputable def q1PeriodicMassTransfer2D (N : ℕ) :
    Matrix (Fin (2*N) × Fin (2*N)) (Fin N × Fin N) ℂ :=
  q1PeriodicMassTransfer N ⊗ₖ q1PeriodicMassTransfer N

/-- Original bilinear nodal interpolator, without a mass-coordinate identification. -/
noncomputable def q1PeriodicInterpolation2D (N : ℕ) :
    Matrix (Fin (2*N) × Fin (2*N)) (Fin N × Fin N) ℂ :=
  q1GridInterpolation N ⊗ₖ q1GridInterpolation N

/-- Fine-minus-lifted-coarse Green difference in the complete physical mass coordinates. -/
noncomputable def q1PeriodicRitz2D (N : ℕ) [NeZero N] :
    Matrix (Fin (2*N) × Fin (2*N)) (Fin (2*N) × Fin (2*N)) ℂ :=
  q1PeriodicEnergyGreen2D (2*N) -
    q1PeriodicMassTransfer2D N * q1PeriodicEnergyGreen2D N * (q1PeriodicMassTransfer2D N)ᴴ

/-- The corresponding original nodal dual-load Green difference; its Euclidean
norm is not identified with the mass-coordinate norm. -/
noncomputable def q1PeriodicNodalRitz2D (N : ℕ) [NeZero N] :
    Matrix (Fin (2*N) × Fin (2*N)) (Fin (2*N) × Fin (2*N)) ℂ :=
  q1PeriodicGreen2D (2*N) -
    q1PeriodicInterpolation2D N * q1PeriodicGreen2D N * (q1PeriodicInterpolation2D N)ᴴ

end QuantumAlgorithmResearch.RitzQuantumAccess
