import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SymbolRitzData
import Mathlib.LinearAlgebra.Matrix.Kronecker
/-!
# Full signed Q1 alias operator and its explicitly separated zero-mode Green matrix

The ordinary matrix inverse is used only by the nonzero coarse-symbol branch.
At a vanishing coarse symbol the three nonconstant detail modes remain present.
The correctness of this piecewise spectral interpretation is proved separately.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix
open scoped Kronecker

/-- The dimensionless stiffness on the actual coarse interpolation column. -/
noncomputable def q1SymbolCoarseValue (c₁ c₂ : ℝ) : ℝ :=
  3 * (1-c₁^2)/(1+2*c₁^2) + 3 * (1-c₂^2)/(1+2*c₂^2)

/-- Coarse/detail stiffness, as the tensor sum of the same explicit rotations. -/
noncomputable def q1SymbolOperator (c₁ c₂ : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (q1RotatedSymbol c₁).map Complex.ofReal ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (q1RotatedSymbol c₂).map Complex.ofReal

/-- Lift of the coarse inverse, zero at a zero coarse stiffness. -/
noncomputable def q1SymbolCoarseInverse (c₁ c₂ : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun i => if i = (0,0) then (q1SymbolCoarseValue c₁ c₂ : ℂ)⁻¹ else 0

/-- The constant-mode branch retains all three positive detail eigenvalues. -/
noncomputable def q1SymbolZeroGreen : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun i => if i = (0,0) then 0 else if i = (1,1) then 1/24 else 1/12

/-- Explicit Green matrix: ordinary inverse only in the nonzero coarse branch. -/
noncomputable def q1SymbolGreen (c₁ c₂ : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  if q1SymbolCoarseValue c₁ c₂ = 0 then q1SymbolZeroGreen else (q1SymbolOperator c₁ c₂)⁻¹

/-- Range projection corresponding to the same Green branch. -/
noncomputable def q1SymbolRangeProjection (c₁ c₂ : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  if q1SymbolCoarseValue c₁ c₂ = 0 then
    Matrix.diagonal fun i => if i = (0,0) then 0 else 1
  else 1

end QuantumAlgorithmResearch.RitzQuantumAccess
