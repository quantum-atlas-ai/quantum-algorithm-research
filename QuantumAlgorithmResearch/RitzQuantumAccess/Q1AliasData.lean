import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Sqrt
/-!
# Explicit mass-coordinate Q1 alias data

These are the formulae associated with a periodic Q1 interpolation column, not
assumed orthogonality or spectral certificates. The one-dimensional alias order
is `(θ, θ + π)`; the detail column has orientation `(-p₋, p₊)`.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

/-- Dimensionless stiffness divided by mass at cosine `c`. -/
noncomputable def q1Lambda (c : ℝ) : ℝ := 6 * (1 - c) / (2 + c)

/-- Positive-frequency component of the mass-normalized interpolation column. -/
noncomputable def q1PPlus (c : ℝ) : ℝ :=
  (1 + c) / 2 * Real.sqrt ((2 + c) / (1 + 2 * c ^ 2))

/-- Aliased component of the mass-normalized interpolation column. -/
noncomputable def q1PMinus (c : ℝ) : ℝ :=
  (1 - c) / 2 * Real.sqrt ((2 - c) / (1 + 2 * c ^ 2))

/-- The explicit coarse/detail change of basis. -/
noncomputable def q1Rotation (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![q1PPlus c, -q1PMinus c; q1PMinus c, q1PPlus c]

/-- The proposed rotated symbol; its equality to a rotation is proved separately. -/
noncomputable def q1RotatedSymbol (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let t := 3 * (1 - c ^ 2) / (1 + 2 * c ^ 2)
  let r := 3 * c / Real.sqrt (4 - c ^ 2)
  let s := 12 * (1 + 2 * c ^ 2) / (4 - c ^ 2)
  !![t, t * r; t * r, s + t * r ^ 2]

/-- The detail coordinate order, distinct from the coarse `(0,0)` coordinate. -/
def q1DetailIndex : Fin 3 → Fin 2 × Fin 2 := ![(0, 1), (1, 0), (1, 1)]

end QuantumAlgorithmResearch.RitzQuantumAccess
