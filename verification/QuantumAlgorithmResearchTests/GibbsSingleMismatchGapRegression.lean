import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPauliSingleMismatchGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliCoordinates
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry


/-! Strict consumers of the source single-mismatch coherence floor.

The first two statements spell out the actual full-source principal
submatrices for both orientations. Their inputs contain no matrix-entry
comparison, coordinate equivalence, or spectral lower-bound assumption.
Every fiber vector remains complex.
-/

open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

namespace GibbsSingleMismatchGapRegression

/-- The zero-to-one orientation in the unchanged computational basis. -/
example (n : ℕ) (j : Fin n) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ)
    {β : ℝ} (hβ : 0 < β) (z : FullPauliZeroFiber n j → ℂ) :
    fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) * (star z ⬝ᵥ z).re ≤
      (star z ⬝ᵥ
        ((Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).submatrix
          (fun x : FullPauliZeroFiber n j => (x.val, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val))
          (fun x : FullPauliZeroFiber n j => (x.val, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val)) *ᵥ z)).re := by
  simpa [fullPauliSingleMismatchMatrix, fullPauliSingleMismatchCoord,
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh, Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq] using!
    fullPauliSingleMismatch_gap_quadratic n j 0 lam hβ z

/-- The reverse orientation has the same floor without imposing
Hermiticity on the vector of matrix-unit coefficients. -/
example (n : ℕ) (j : Fin n) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ)
    {β : ℝ} (hβ : 0 < β) (z : FullPauliZeroFiber n j → ℂ) :
    fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) * (star z ⬝ᵥ z).re ≤
      (star z ⬝ᵥ
        ((Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).submatrix
          (fun x : FullPauliZeroFiber n j => (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val, x.val))
          (fun x : FullPauliZeroFiber n j => (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val, x.val)) *ᵥ z)).re := by
  simpa [fullPauliSingleMismatchMatrix, fullPauliSingleMismatchCoord,
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh, Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq] using!
    fullPauliSingleMismatch_gap_quadratic n j 1 lam hβ z

/-- The lower bound is a positive-semidefinite statement about the
actual principal block, rather than an entrywise matrix order. -/
example (n : ℕ) (j : Fin n) (a : Fin 2)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β) :
    ((Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).submatrix
        (fullPauliSingleMismatchCoord n j a) (fullPauliSingleMismatchCoord n j a) -
      ((fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) : ℝ) : ℂ) •
        (1 : Matrix (FullPauliZeroFiber n j) (FullPauliZeroFiber n j) ℂ)).PosSemidef :=
  fullPauliSingleMismatch_gap_lowerBound n j a lam hβ

end GibbsSingleMismatchGapRegression
