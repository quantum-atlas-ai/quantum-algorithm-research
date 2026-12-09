import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPauliFiberGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliCoordinates
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry


/-! Strict consumers of the actual physical-site population-fiber bridge.

The coordinate equivalence is constructed from the original site flip.
The matrix consumers retain both complete principal submatrices, including
their diagonal escape rates. No equivalence, invariant-subspace premise,
or target spectral comparison is supplied as an input.
-/

open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

namespace GibbsPauliFiberRegression

/-- The two bit fibers cover every computational coordinate once. -/
example (n : ℕ) (j : Fin n) :
    Function.Bijective
      (fun p : Fin 2 × FullPauliZeroFiber n j =>
        if p.1 = 0 then p.2.val else Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j p.2.val) :=
  (fullPauliSiteFiberEquiv n j).bijective

/-- The actual two bit-fiber principal compressions of the complete Pauli
source obey the delta_pop/2 lower bound in the original computational basis. -/
example (n : ℕ) (j : Fin n) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ)
    {β : ℝ} (hβ : 0 < β) :
    (((1 / 2 : ℝ) : ℂ) •
        ((fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).submatrix
            (fun x : FullPauliZeroFiber n j => x.val)
            (fun x : FullPauliZeroFiber n j => x.val) +
          (fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).submatrix
            (fun x : FullPauliZeroFiber n j => Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val)
            (fun x : FullPauliZeroFiber n j => Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val)) -
      ((fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) / 2 : ℝ) : ℂ) •
        (1 : Matrix (FullPauliZeroFiber n j) (FullPauliZeroFiber n j) ℂ)).PosSemidef :=
  fullPauliPopulationFiberAverage_gap_lowerBound n j lam hβ

/-- The corresponding explicit quadratic inequality permits every complex
amplitude on the zero-bit fiber, with no reality or Hermiticity restriction. -/
example (n : ℕ) (j : Fin n) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ)
    {β : ℝ} (hβ : 0 < β) (z : FullPauliZeroFiber n j → ℂ) :
    (fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) / 2) * (star z ⬝ᵥ z).re ≤
      (1 / 2 : ℝ) *
        ((star z ⬝ᵥ
          ((fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).submatrix
            (fun x : FullPauliZeroFiber n j => x.val)
            (fun x : FullPauliZeroFiber n j => x.val) *ᵥ z)).re +
          (star z ⬝ᵥ
            ((fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).submatrix
              (fun x : FullPauliZeroFiber n j => Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val)
              (fun x : FullPauliZeroFiber n j => Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val) *ᵥ z)).re) := by
  have h := fullPauliPopulationFiberAverage_gap_quadratic n j lam hβ z
  rw [fullPauliPopulationFiberAverage, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_real_smul] at h
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh, Matrix.add_mulVec, dotProduct_add,
    Complex.add_re] using h

end GibbsPauliFiberRegression
