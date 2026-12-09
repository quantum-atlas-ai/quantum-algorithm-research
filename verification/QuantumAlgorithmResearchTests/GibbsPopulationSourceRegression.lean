import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPopulationSource
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
import Qatlib.Concepts.GibbsSource.SourceForms.FullSourceGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGibbs
import QuantumAlgorithmResearch.GibbsParentForm.FormAlgebra.PauliCommutantFin


/-! Strict consumers of the common complete-source population compression.

Proposals and diagonal amplitudes may be complex, energies may repeat, and
no invariance of the population subspace is assumed.  The gap conclusions
are variational upper bounds by the actual compressed minimum; they do not
assert equality of a full gap and the population gap, or of the two full gaps.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

namespace GibbsPopulationSourceRegression

/-- The two literal complete parents have the same diagonal-coordinate
compression. No Hermiticity, sparsity, or population-invariance premise is
imposed on the supplied proposal family. -/
example {D : ℕ} {ι : Type*} [Fintype ι] (lam : Fin D → ℝ) (β : ℝ)
    (A : ι → Operator D) :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) A).submatrix
        (fun i : Fin D => (i, i)) (fun i : Fin D => (i, i)) =
      (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) A).submatrix
        (fun i : Fin D => (i, i)) (fun i : Fin D => (i, i)) :=
  fullPopulationMatrix_damped lam β A

/-- Equality holds for every complex diagonal test operator, as an actual
full-space quadratic form with conjugation on the first factor. -/
example {D : ℕ} {ι : Type*} [Fintype ι] (lam : Fin D → ℝ) (β : ℝ)
    (A : ι → Operator D) (z : Fin D → ℂ) :
    (star (fun p : Fin D × Fin D => (Matrix.diagonal z) p.1 p.2) ⬝ᵥ
      (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) A *ᵥ
        (fun p : Fin D × Fin D => (Matrix.diagonal z) p.1 p.2))).re =
      (star (fun p : Fin D × Fin D => (Matrix.diagonal z) p.1 p.2) ⬝ᵥ
        (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) A *ᵥ
          (fun p : Fin D × Fin D => (Matrix.diagonal z) p.1 p.2))).re := by
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh, fullDiagonalVec, Qatlib.Concepts.GibbsSource.SourceForms.fullVec] using!
    fullGramMatrix_parents_diagonal_rayleigh lam β A z

/-- The population unit sphere orthogonal to the actual Gibbs vector is
nonempty in dimension at least two, even with completely repeated energies. -/
example {D : ℕ} (hD : 2 ≤ D) (lam : Fin D → ℝ) (β : ℝ) :
    ∃ z : Fin D → ℂ,
      Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z = 1 ∧ star (fullPopulationGibbsVector lam β) ⬝ᵥ z = 0 :=
  fullPopulationUnitOrthogonal_nonempty hD lam β

/-- Both full minima are bounded by the same actual population minimum.
The direction of these inequalities needs no invariant-subspace claim. -/
example {D : ℕ} {ι : Type*} [Fintype ι] (hD : 2 ≤ D)
    (lam : Fin D → ℝ) (β : ℝ) (A : ι → Operator D) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap lam β A ≤ fullPopulationGap lam β A ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap lam β A ≤ fullPopulationGap lam β A :=
  ⟨fullSourcePlainGap_le_population hD lam β A,
    fullSourceDampedGap_le_population hD lam β A⟩

/-- Expanding the compressed gap shows that the comparison uses the
infimum of the actual compressed matrix on its full complex Gibbs complement. -/
example {D : ℕ} {ι : Type*} [Fintype ι] (hD : 2 ≤ D)
    (lam : Fin D → ℝ) (β : ℝ) (A : ι → Operator D) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap lam β A ≤
      sInf (Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh
        ((Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) A).submatrix
          (fun i : Fin D => (i, i)) (fun i : Fin D => (i, i))) ''
        Qatlib.Concepts.GibbsSource.SourceForms.fullUnitOrthogonal (fun i : Fin D => Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector lam β (i, i))) := by
  simpa only [fullPopulationGap, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap, fullPopulationMatrix,
    fullPopulationGibbsVector] using! fullSourceDampedGap_le_population hD lam β A

/-- All actual `3n` unscaled local Pauli proposals are supplied for every
positive register size and arbitrary diagonal energy table. -/
example {n : ℕ} (hn : 0 < n) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ≤
        fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ≤
        fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) :=
  ⟨fullSourcePlainGap_le_population (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim_ge_two n hn) lam β
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n),
    fullSourceDampedGap_le_population (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim_ge_two n hn) lam β
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)⟩

end GibbsPopulationSourceRegression
