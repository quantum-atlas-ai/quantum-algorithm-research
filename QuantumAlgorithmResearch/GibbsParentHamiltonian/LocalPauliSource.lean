module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.SpectralSource
public import Qatlib.Concepts.GibbsSource.FormAlgebra.PauliCommutantFin
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
public import QuantumAlgorithmResearch.GibbsParentForm.FormAlgebra.PauliCommutantFin

@[expose] public section

/-!
# The complete normalized local Pauli source

This module uses the existing computational-basis CSS Pauli matrices and the
existing `regIndexEquiv`; it does not introduce an independent qubit encoding.
The family has all three axes at every site and coefficient `1 / sqrt (3*n)`.
Its physical spectral components reconstruct each original proposal exactly.
The source comparison remains conditional on the complete DLL inequality.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Concepts.CodingDecoding.CssTesters
open Matrix
open scoped BigOperators

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

instance localPauliDimension_neZero (n : ℕ) : NeZero (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
  ⟨ne_of_gt Fintype.card_pos⟩

theorem localPauliMatrix_x (n : ℕ) (i : Fin n) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n (i, 0) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX n i := by simp [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily]

theorem localPauliMatrix_y (n : ℕ) (i : Fin n) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n (i, 1) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY n i := by simp [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily]

theorem localPauliMatrix_z (n : ℕ) (i : Fin n) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n (i, 2) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i := by simp [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily]

/-- The Y matrix is built from the same transported CSS X and Z matrices. -/
theorem localPauliY_eq_reindex_css (n : ℕ) (i : Fin n) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY n i = (Matrix.reindexAlgEquiv ℂ ℂ (Qatlib.Concepts.GibbsSource.FormAlgebra.regIndexEquiv (Fin n)))
      (Complex.I • (cssPauliX (Pi.single i 1) * cssPauliZ (Pi.single i 1))) := by
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim, map_smul, map_mul] <;> rfl

/-- Every normalized physical proposal is exactly reconstructed by its spectral components. -/
theorem normalizedLocalPauli_spectral_reconstruction (n : ℕ)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (p : Fin n × Fin 3) :
    ∑ a, hermPhysicalBohrFamily H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) a =
      Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p :=
  sum_hermPhysicalBohrFamily H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p)

/-- The actual full local-Pauli source is a consumer of the physical Gaussian bridge.
The DLL premise is still a substantive model comparison to be proved separately. -/
theorem localPauliCkg_comparison_of_dll (n : ℕ)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β c : ℝ)
    (hcmp : ∀ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y ≤
        c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalCkg_comparison_of_physicalDll_comparison H hH β c
    (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) hcmp X

end QuantumAlgorithmResearch.GibbsParentHamiltonian
