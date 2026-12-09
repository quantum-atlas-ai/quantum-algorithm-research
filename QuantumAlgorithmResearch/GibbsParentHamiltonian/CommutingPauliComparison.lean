import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductIncidence
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechComparison
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalDllGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-!
# Full DLL and CKG comparison for commuting physical Pauli products

Each interaction is an actual finite product of the original local Pauli
matrices. The Hamiltonian is their real weighted sum. The model assumptions
are Hermiticity of that sum, pairwise commutation of the interactions, a
uniform word length, and a uniform sum of absolute coefficients at a site.
The original complete normalized 3n proposal family is preserved.

The model theorems derive conjugation commutation, incident operator norms,
and the full Gibbs-weighted incidence estimate internally. They have no
matrix-sign, abstract hinc, time-moment, comparison, or form-gap premise.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable def pauliProductParentComparisonConstant (β K : ℝ) (k : ℕ) : ℝ :=
  sechIncidentComparisonConstant β K (pauliProductIncidenceConstant β K k)

theorem pauliProductParentComparisonConstant_pos (β K : ℝ) (k : ℕ) :
    0 < pauliProductParentComparisonConstant β K k :=
  sechIncidentComparisonConstant_pos β K _ (pauliProductIncidenceConstant_nonneg β K k)

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Complete original DLL comparison for every complex input matrix and every positive temperature. -/
theorem physicalPauliProductDll_comparison
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      pauliProductParentComparisonConstant β K k *
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply physicalLocalPauliDll_comparison_of_incidence hn hβ
    (pauliProductHamiltonian w J) hH K (pauliProductIncidenceConstant β K k)
    (pauliProductIncidenceConstant_nonneg β K k)
    (commute_pauliProductHamiltonian_conjugate w J hpair)
    (norm_incidentHamiltonian_pauliProductHamiltonian_le w J K hK)
  exact physicalPauliIncidentGradient_le_pauliProductHamiltonian w J hH β K hK0 k hk hpair hK

/-- The same complete physical CKG source, obtained from the full DLL comparison. -/
theorem physicalPauliProductCkg_comparison
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      pauliProductParentComparisonConstant β K k *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply localPauliCkg_comparison_of_dll n (pauliProductHamiltonian w J) hH β _ _ X
  intro Y
  exact physicalPauliProductDll_comparison hn hβ w J hH K hK0 k hk hpair hK Y

/-- Actual minimum positive DLL eigenvalues, with all model comparison premises discharged. -/
theorem physicalPauliProductDllPositiveGap_comparison
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) :
    physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β /
        pauliProductParentComparisonConstant β K k ≤
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  apply physicalLocalPauliDllPositiveGap_comparison_of_commuting hn
    (pauliProductHamiltonian w J) hH hβ
    (commute_pauliProductHamiltonian_conjugate w J hpair)
    (pauliProductParentComparisonConstant β K k)
    (pauliProductParentComparisonConstant_pos β K k)
  intro X
  exact physicalPauliProductDll_comparison hn hβ w J hH K hK0 k hk hpair hK X

/-- Actual minimum positive CKG eigenvalues for the same model and complete proposals. -/
theorem physicalPauliProductCkgPositiveGap_comparison
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) :
    physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β /
        pauliProductParentComparisonConstant β K k ≤
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  apply physicalLocalPauliCkgPositiveGap_comparison hn (pauliProductHamiltonian w J) hH hβ
    (pauliProductParentComparisonConstant β K k)
    (pauliProductParentComparisonConstant_pos β K k)
  intro X
  exact physicalPauliProductCkg_comparison hn hβ w J hH K hK0 k hk hpair hK X

end QuantumAlgorithmResearch.GibbsParentHamiltonian
