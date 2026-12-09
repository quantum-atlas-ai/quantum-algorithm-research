import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Complex.Basic
/-!
# Periodic nodal Q1 matrices and exact small-grid Fourier vectors

The domain has length one and mesh width `1 / N`. Both cyclic neighbors are
counted separately, also when they coincide at `N = 2`. Interpolation copies
even nodes and averages the two adjacent coarse nodes at odd nodes. None of
these definitions contains an assumed Fourier or Galerkin identity.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

/-- Assembled periodic linear-element mass matrix, before mass normalization. -/
noncomputable def q1GridMass (N : ℕ) : Matrix (Fin N) (Fin N) ℂ := fun i j =>
  ((if j.val = i.val then 4 else 0) +
    (if j.val = (i.val + 1) % N then 1 else 0) +
    (if j.val = (i.val + N - 1) % N then 1 else 0)) / (6 * N)

/-- Assembled periodic linear-element stiffness matrix. -/
noncomputable def q1GridStiffness (N : ℕ) : Matrix (Fin N) (Fin N) ℂ := fun i j =>
  (N : ℂ) * ((if j.val = i.val then 2 else 0) -
    (if j.val = (i.val + 1) % N then 1 else 0) -
    (if j.val = (i.val + N - 1) % N then 1 else 0))

/-- Actual nodal interpolation from the `N`-node grid to the `2*N`-node grid. -/
noncomputable def q1GridInterpolation (N : ℕ) :
    Matrix (Fin (2 * N)) (Fin N) ℂ := fun i j =>
  if i.val % 2 = 0 then (if j.val = i.val / 2 then 1 else 0)
  else ((if j.val = i.val / 2 then 1 else 0) +
    (if j.val = (i.val / 2 + 1) % N then 1 else 0)) / 2

/-- The real part of the positive primitive eighth root of unity. -/
noncomputable def q1GridGamma : ℝ := Real.sqrt 2 / 2

/-- Unnormalized positive frequency-one vector on the four-node grid. -/
def q1Wave4 : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

/-- Unnormalized positive frequency-one vector on the eight-node grid. -/
noncomputable def q1Wave8Plus : Fin 8 → ℂ :=
  let g : ℂ := q1GridGamma
  ![1, g + g * Complex.I, Complex.I, -g + g * Complex.I,
    -1, -g - g * Complex.I, -Complex.I, g - g * Complex.I]

/-- The frequency-five alias; its signs differ on odd fine-grid nodes. -/
noncomputable def q1Wave8Minus : Fin 8 → ℂ :=
  let g : ℂ := q1GridGamma
  ![1, -g - g * Complex.I, Complex.I, g - g * Complex.I,
    -1, g + g * Complex.I, -Complex.I, -g + g * Complex.I]

end QuantumAlgorithmResearch.RitzQuantumAccess
