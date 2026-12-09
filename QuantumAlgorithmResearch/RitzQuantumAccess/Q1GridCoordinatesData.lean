import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GridData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1AliasData
import Mathlib.LinearAlgebra.Matrix.Kronecker
/-!
# Physical mass coordinates for a genuine eight-node Q1 alias

The columns are obtained from the raw nodal Fourier vectors and their explicit
mass norms. They are not defined by prescribing the desired stiffness block.
The tensor product selects the genuine coarse frequency `(1,1)` of an 8×8 grid.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix
open scoped Kronecker

/-- Raw frequency-one and frequency-five columns. -/
noncomputable def q1Grid8RawFrame : Matrix (Fin 8) (Fin 2) ℂ :=
  Matrix.transpose (![q1Wave8Plus, q1Wave8Minus] : Matrix (Fin 2) (Fin 8) ℂ)

/-- Physical mass squared norms of the two unnormalized columns. -/
noncomputable def q1Grid8MassWeight : Fin 2 → ℝ :=
  ![(2 + q1GridGamma) / 3, (2 - q1GridGamma) / 3]

/-- Diagonal inverse square root of the two physical mass norms. -/
noncomputable def q1Grid8Normalizer : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun j => (Real.sqrt (q1Grid8MassWeight j) : ℂ)⁻¹

/-- Explicit physical mass-normalized Fourier synthesis for the selected aliases. -/
noncomputable def q1Grid8Frame : Matrix (Fin 8) (Fin 2) ℂ :=
  q1Grid8RawFrame * q1Grid8Normalizer

/-- The same coarse Fourier wave, normalized in its own physical mass norm. -/
noncomputable def q1Grid4CoarseWave : Fin 4 → ℂ :=
  (Real.sqrt (2/3 : ℝ) : ℂ)⁻¹ • q1Wave4

/-- Complex version of the explicit real alias rotation. -/
noncomputable def q1Grid8Rotation : Matrix (Fin 2) (Fin 2) ℂ :=
  (q1Rotation q1GridGamma).map Complex.ofReal

/-- Raw nodal coarse/detail frame; its first column must be identified with
actual nodal interpolation, rather than assumed to be the coarse space. -/
noncomputable def q1Grid8CoarseDetail : Matrix (Fin 8) (Fin 2) ℂ :=
  q1Grid8Frame * q1Grid8Rotation

/-- Actual tensor-product nodal mass matrix of the eight-by-eight grid. -/
noncomputable def q1Grid8Mass2D : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ :=
  q1GridMass 8 ⊗ₖ q1GridMass 8

/-- Actual tensor-product nodal stiffness for scalar coefficient one. -/
noncomputable def q1Grid8Stiffness2D : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ :=
  q1GridStiffness 8 ⊗ₖ q1GridMass 8 + q1GridMass 8 ⊗ₖ q1GridStiffness 8

/-- The coarse/detail tensor frame at the actual nonzero coarse mode `(1,1)`. -/
noncomputable def q1Grid8TensorFrame : Matrix (Fin 8 × Fin 8) (Fin 2 × Fin 2) ℂ :=
  q1Grid8CoarseDetail ⊗ₖ q1Grid8CoarseDetail

/-- Raw stiffness evaluated in that physical mass-coordinate frame. -/
noncomputable def q1Grid8Operator : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  q1Grid8TensorFrameᴴ * q1Grid8Stiffness2D * q1Grid8TensorFrame

/-- Actual coarse elimination, formed from entries of the assembled stiffness.
Nonzero coarse stiffness and the resulting Schur identity are proved separately. -/
noncomputable def q1Grid8Schur : Matrix (Fin 3) (Fin 3) ℂ := fun i j =>
  q1Grid8Operator (q1DetailIndex i) (q1DetailIndex j) -
    q1Grid8Operator (q1DetailIndex i) (0, 0) *
      (q1Grid8Operator (0, 0) (0, 0))⁻¹ *
      q1Grid8Operator (0, 0) (q1DetailIndex j)

end QuantumAlgorithmResearch.RitzQuantumAccess
