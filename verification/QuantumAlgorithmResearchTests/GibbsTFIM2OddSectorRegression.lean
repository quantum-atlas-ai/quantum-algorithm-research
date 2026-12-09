import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2OddSectorPositivity
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight


/-! Strict consumers for the actual two-dimensional odd-swap sector.

The coordinates are written literally as `E12,E21` inside the complete
six-Pauli parent. The entry identity, strict scalar floor, and arbitrary
complex two-coefficient consumer all concern that actual submatrix.
No positivity assertion about the remaining fourteen directions is made.
-/

open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

namespace GibbsTFIM2OddSectorRegression

private noncomputable def expectedS (J h β : ℝ) : ℝ :=
  Real.exp (-((β * (Real.sqrt (J ^ 2 + 4 * h ^ 2) - J) / 2) ^ 2)) *
      Real.cosh (β * (Real.sqrt (J ^ 2 + 4 * h ^ 2) - J) / 2) +
    Real.exp (-((β * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + J) / 2) ^ 2)) *
      Real.cosh (β * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + J) / 2)

private noncomputable def expectedT (J β : ℝ) : ℝ :=
  Real.exp (-((β * J) ^ 2)) * Real.cosh (β * J)

private noncomputable def expectedEta (y : ℝ) : ℝ :=
  Real.exp (-(y ^ 2)) * (3 - 2 / Real.cosh y)

/-- The scalar estimate is global, including zero and negative arguments. -/
example (y : ℝ) :
    0 < Real.exp (-(y ^ 2)) * (3 - 2 / Real.cosh y) ∧
      Real.exp (-(y ^ 2)) * (3 - 2 / Real.cosh y) ≤ 1 :=
  ⟨tfim2OddEta_pos y, tfim2OddEta_le_one y⟩

/-- This is the actual complete comparison matrix's literal `E12,E21`
submatrix. The scalar formulas are independently restated above. -/
example (J h β : ℝ) (hJ : J ≠ 0) :
    (((3 / 2 : ℂ) • tfim2FullPlainMatrix J h β - tfim2FullDampedMatrix J h β).submatrix
      (![ (1, 2), (2, 1)] : Fin 2 → Fin 4 × Fin 4)
      (![ (1, 2), (2, 1)] : Fin 2 → Fin 4 × Fin 4)) =
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) •
        (!![((expectedS J h β + expectedT J β : ℝ) : ℂ),
              -((expectedT J β * expectedEta (β * J) : ℝ) : ℂ);
            -((expectedT J β * expectedEta (β * J) : ℝ) : ℂ),
              ((expectedS J h β + expectedT J β : ℝ) : ℂ)] :
          Matrix (Fin 2) (Fin 2) ℂ) := by
  simpa only [tfim2OddDifferenceBlock, tfim2FullDifferenceMatrix, tfim2OddCoord,
    tfim2OddS, tfim2OddT, tfim2OddEta, expectedS, expectedT, expectedEta] using
    tfim2OddDifferenceBlock_eq J h β hJ

/-- The exact positive floor is `ckgC*S`, with no extra factor of two. -/
example (J h β : ℝ) (hJ : J ≠ 0) :
    ((((3 / 2 : ℂ) • tfim2FullPlainMatrix J h β - tfim2FullDampedMatrix J h β).submatrix
        (![ (1, 2), (2, 1)] : Fin 2 → Fin 4 × Fin 4)
        (![ (1, 2), (2, 1)] : Fin 2 → Fin 4 × Fin 4)) -
      ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * expectedS J h β : ℝ) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef := by
  simpa only [tfim2OddDifferenceBlock, tfim2FullDifferenceMatrix, tfim2OddCoord,
    tfim2OddS, expectedS] using tfim2OddDifferenceBlock_lowerBound J h β hJ

/-- Positive definiteness is consumed for the actual submatrix, without a
block-equality, target-positivity, or extra scalar-bound premise. -/
example (J h β : ℝ) (hJ : J ≠ 0) :
    (((3 / 2 : ℂ) • tfim2FullPlainMatrix J h β - tfim2FullDampedMatrix J h β).submatrix
      (![ (1, 2), (2, 1)] : Fin 2 → Fin 4 × Fin 4)
      (![ (1, 2), (2, 1)] : Fin 2 → Fin 4 × Fin 4)).PosDef := by
  simpa only [tfim2OddDifferenceBlock, tfim2FullDifferenceMatrix, tfim2OddCoord] using
    tfim2OddDifferenceBlock_posDef J h β hJ

/-- Every nonzero pair of complex coefficients has strictly positive
comparison form on these two actual full-space matrix-unit directions. -/
example (J h β : ℝ) (hJ : J ≠ 0) (u v : ℂ) (hne : u ≠ 0 ∨ v ≠ 0) :
    (0 : ℂ) <
      star u * (tfim2FullDifferenceMatrix J h β (1, 2) (1, 2) * u +
        tfim2FullDifferenceMatrix J h β (1, 2) (2, 1) * v) +
      star v * (tfim2FullDifferenceMatrix J h β (2, 1) (1, 2) * u +
        tfim2FullDifferenceMatrix J h β (2, 1) (2, 1) * v) := by
  have hz : (![u, v] : Fin 2 → ℂ) ≠ 0 := by
    intro hzero
    have hu : u = 0 := by simpa using congrFun hzero 0
    have hv : v = 0 := by simpa using congrFun hzero 1
    rcases hne with hne | hne
    · exact hne hu
    · exact hne hv
  have hpos := (tfim2OddDifferenceBlock_posDef J h β hJ).dotProduct_mulVec_pos hz
  simpa [tfim2OddDifferenceBlock, tfim2OddCoord, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two] using hpos

end GibbsTFIM2OddSectorRegression
