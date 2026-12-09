module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2OddSectorPositivity
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly

@[expose] public section

/-! # Fixed coordinates and scalar models for the coherence sectors

The original four-coordinate orders are `E01,E10,E13,E31` and
`E02,E20,E23,E32`. The transpose basis orders its columns as the first
positive pair, second positive pair, first negative pair, second negative
pair. All columns have the normalization `1/sqrt(2)`.

These definitions do not assert that the model blocks equal physical
entries. The actual entry module proves that connection from the complete
six-Pauli parent; the positivity module then consumes those equalities.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

noncomputable def tfim2CohHalfA (x y : ℝ) : ℝ := (x - y) / 2
noncomputable def tfim2CohHalfB (x y : ℝ) : ℝ := (x + y) / 2

noncomputable def tfim2CohQa (x y : ℝ) : ℝ := Real.exp (-(tfim2CohHalfA x y) ^ 2)
noncomputable def tfim2CohQb (x y : ℝ) : ℝ := Real.exp (-(tfim2CohHalfB x y) ^ 2)
noncomputable def tfim2CohA (x y : ℝ) : ℝ := tfim2CohQa x y * Real.cosh (tfim2CohHalfA x y)
noncomputable def tfim2CohB (x y : ℝ) : ℝ := tfim2CohQb x y * Real.cosh (tfim2CohHalfB x y)
noncomputable def tfim2CohFa (x y : ℝ) : ℝ := tfim2CohA x y * tfim2OddEta (tfim2CohHalfA x y)
noncomputable def tfim2CohFb (x y : ℝ) : ℝ := tfim2CohB x y * tfim2OddEta (tfim2CohHalfB x y)

/-- The exponential form of `sqrt(qa*qb)` avoids an unnecessary square-root
transport in the exact physical entry identity. -/
noncomputable def tfim2CohM (x y : ℝ) : ℝ :=
  Real.exp (-((tfim2CohHalfA x y) ^ 2 + (tfim2CohHalfB x y) ^ 2) / 2) *
    Real.cosh (y / 2) * tfim2OddEta (y / 2)

noncomputable def tfim2CohQ (x y : ℝ) : ℝ :=
  tfim2CohQa x y * tfim2CohQb x y * Real.cosh (y / 2) ^ 2

/-- A real symmetric matrix acts on the full complex two-coordinate space. -/
def fullRealSymmTwo (a b d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ), (b : ℂ); (b : ℂ), (d : ℂ)]

/-- Equation (12), with `tau` later specialized to `+1` or `-1`. -/
noncomputable def tfim2CohXYMinus (x y t u tau : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fullRealSymmTwo
    (tfim2CohA x y + tfim2CohQb x y * Real.exp (-tfim2CohHalfB x y) -
      tau * t * tfim2CohFa x y)
    (-u * tfim2CohM x y)
    (tfim2CohQa x y * Real.exp (tfim2CohHalfA x y) + tfim2CohB x y +
      tau * t * tfim2CohFb x y)

/-- Equation (13), using the same thermal half-gaps and proposal parameters. -/
noncomputable def tfim2CohXYPlus (x y t u tau : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fullRealSymmTwo
    (tfim2CohQa x y * Real.exp (-tfim2CohHalfA x y) + tfim2CohB x y +
      tau * t * tfim2CohFb x y)
    (u * tfim2CohM x y)
    (tfim2CohA x y + tfim2CohQb x y * Real.exp (tfim2CohHalfB x y) -
      tau * t * tfim2CohFa x y)

/-- Equation (18). The off diagonal uses `u*t*exp(-x^2/2)`;
for physical positive `u,t` this is exactly `sqrt(U*V)`. -/
noncomputable def tfim2CohZ (x t u tau v : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fullRealSymmTwo
    ((u ^ 2 + t ^ 2 * Real.exp (-(x ^ 2)) * Real.exp (-x) + v) / 2)
    (-tau * u * t * Real.exp (-(x ^ 2) / 2) * Real.sinh (x / 2) *
      tfim2OddEta (x / 2))
    ((u ^ 2 + t ^ 2 * Real.exp (-(x ^ 2)) * Real.exp x + v) / 2)

def tfim2CohMinusCoord : Fin 4 → Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4 := ![(0, 1), (1, 0), (1, 3), (3, 1)]
def tfim2CohPlusCoord : Fin 4 → Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4 := ![(0, 2), (2, 0), (2, 3), (3, 2)]

noncomputable def tfim2CohMinusBlock (J h β : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (tfim2FullDifferenceMatrix J h β).submatrix tfim2CohMinusCoord tfim2CohMinusCoord

noncomputable def tfim2CohPlusBlock (J h β : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (tfim2FullDifferenceMatrix J h β).submatrix tfim2CohPlusCoord tfim2CohPlusCoord

/-- Columns are `(+first,+second,-first,-second)` in either original sector. -/
noncomputable def tfim2CohTransposeBasis : Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    !![1, 0, 1, 0; 1, 0, -1, 0; 0, 1, 0, 1; 0, 1, 0, -1]

/-- Direct sum with the two positive-transpose coordinates first. -/
def tfim2CohJoin (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![A 0 0, A 0 1, 0, 0; A 1 0, A 1 1, 0, 0;
    0, 0, B 0 0, B 0 1; 0, 0, B 1 0, B 1 1]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
