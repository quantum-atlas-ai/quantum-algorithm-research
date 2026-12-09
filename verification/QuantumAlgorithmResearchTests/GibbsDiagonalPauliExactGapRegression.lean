import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullDiagonalPauliExactGap
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.FullSourceGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGibbs


/-! Strict consumers of the unconditional diagonal full-Pauli result.

No scalar upper bound on the population gap, proposed invariant sector,
real-vector restriction, or target comparison inequality is assumed here.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearchTests.GibbsDiagonalPauliExactGapRegression

open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

-- Both exact minima agree with the literal population principal submatrix.
example {n : ℕ} (hn : 0 < n) (E : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ)
    {β : ℝ} (hβ : 0 < β) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix E β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))
        (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector E β) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap
        ((Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix E β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).submatrix
          (fun i => (i, i)) (fun i => (i, i)))
        (fun i => Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector E β (i, i)) ∧
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap
        (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix E β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))
        (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector E β) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap
        ((Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix E β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).submatrix
          (fun i => (i, i)) (fun i => (i, i)))
        (fun i => Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector E β (i, i)) :=
  fullDiagonalPauli_gaps_eq_population hn E hβ

-- The complete source sum retains its physical half and every repeated
-- frequency; the actual proposal matrices appear in the literal factors.
example {n : ℕ} (hn : 0 < n) (E : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ)
    {β : ℝ} (hβ : 0 < β) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap
        (∑ P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n,
          ∑ a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n), ∑ b : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
            ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (Qatlib.Concepts.GibbsSource.SourceForms.fullNu E a) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu E b) / 2 : ℝ) : ℂ) •
              ((Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix E β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P) a)ᴴ *
                Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix E β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P) b))
        (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector E β) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap (fullPopulationMatrix E β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))
        (fullPopulationGibbsVector E β) := by
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap, fullPopulationGap, Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix, Qatlib.Concepts.GibbsSource.SourceForms.fullWeight, mul_one]
    using (fullDiagonalPauli_gaps_eq_population hn E hβ).1

-- No Hermiticity or reality condition is imposed on the coherence vector.
example {n : ℕ} (hn : 0 < n) (E : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ)
    {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : ∀ i, X i i = 0) :
    fullPopulationGap E β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *
        (star (Qatlib.Concepts.GibbsSource.SourceForms.fullVec X) ⬝ᵥ Qatlib.Concepts.GibbsSource.SourceForms.fullVec X).re ≤
      (star (Qatlib.Concepts.GibbsSource.SourceForms.fullVec X) ⬝ᵥ
        (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix E β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ Qatlib.Concepts.GibbsSource.SourceForms.fullVec X)).re :=
  fullDiagonalPauli_coherence_population_gap_lowerBound hn E hβ (Qatlib.Concepts.GibbsSource.SourceForms.fullVec X) hX

-- The result identifies the two physical gaps without any population-gap
-- hypothesis such as delta_pop ≤ 2 C.
example {n : ℕ} (hn : 0 < n) (E : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ)
    {β : ℝ} (hβ : 0 < β) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap E β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap E β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) :=
  fullDiagonalPauli_plainGap_eq_dampedGap hn E hβ

-- A single qubit is included, with no nondegeneracy assumption on its two
-- energies and no need for a nontrivial zero-bit fiber dimension.
example (E : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1) → ℝ) {β : ℝ} (hβ : 0 < β) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap E β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1) =
        fullPopulationGap E β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1) ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap E β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1) =
        fullPopulationGap E β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1) :=
  fullDiagonalPauli_gaps_eq_population (by decide) E hβ

-- Fully repeated energies at arbitrary positive size remain admissible.
example {n : ℕ} (hn : 0 < n) (c : ℝ) {β : ℝ} (hβ : 0 < β) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap (fun _ : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) => c) β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap (fun _ : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) => c) β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) :=
  fullDiagonalPauli_plainGap_eq_dampedGap hn (fun _ => c) hβ

end QuantumAlgorithmResearchTests.GibbsDiagonalPauliExactGapRegression
