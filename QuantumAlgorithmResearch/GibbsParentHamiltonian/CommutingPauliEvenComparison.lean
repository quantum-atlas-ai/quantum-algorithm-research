import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductEvenConstant
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechEvenComparison
import QuantumAlgorithmResearch.GibbsParentHamiltonian.CommutingPauliRefinedComparison
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalDllGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-!
# Even-time DLL and CKG comparison for the same commuting Pauli product model

Each interaction is an actual finite product of the original local Pauli
matrices. The Hamiltonian is their real weighted sum. The model assumptions
are Hermiticity of that sum, pairwise commutation of the interactions, a
uniform word length, and a uniform sum of absolute coefficients at a site.
The original complete normalized 3n proposal family is preserved.

The exact normalized sech second moment is combined with the exact even-time
KMS identity and the refined incidence estimate. The older APIs are retained.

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

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Complete original DLL comparison for every complex input matrix and every positive temperature. -/
theorem physicalPauliProductDll_comparison_even
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      pauliProductParentEvenComparisonConstant β K k *
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply physicalLocalPauliDll_comparison_even_of_incidence hn hβ
    (pauliProductHamiltonian w J) hH K (pauliProductIncidenceRefinedConstant β K k)
    (pauliProductIncidenceRefinedConstant_nonneg β K k)
    (commute_pauliProductHamiltonian_conjugate w J hpair)
    (norm_incidentHamiltonian_pauliProductHamiltonian_le w J K hK)
  exact physicalPauliIncidentGradient_le_pauliProductHamiltonian_refined w J hH β K hK0 k hk hpair hK

/-- The same complete physical CKG source, obtained from the full DLL comparison. -/
theorem physicalPauliProductCkg_comparison_even
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      pauliProductParentEvenComparisonConstant β K k *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply localPauliCkg_comparison_of_dll n (pauliProductHamiltonian w J) hH β _ _ X
  intro Y
  exact physicalPauliProductDll_comparison_even hn hβ w J hH K hK0 k hk hpair hK Y

/-- Actual minimum positive DLL eigenvalues, with all model comparison premises discharged. -/
theorem physicalPauliProductDllPositiveGap_comparison_even
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) :
    physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β /
        pauliProductParentEvenComparisonConstant β K k ≤
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  apply physicalLocalPauliDllPositiveGap_comparison_of_commuting hn
    (pauliProductHamiltonian w J) hH hβ
    (commute_pauliProductHamiltonian_conjugate w J hpair)
    (pauliProductParentEvenComparisonConstant β K k)
    (pauliProductParentEvenComparisonConstant_pos β K k)
  intro X
  exact physicalPauliProductDll_comparison_even hn hβ w J hH K hK0 k hk hpair hK X

/-- Actual minimum positive CKG eigenvalues for the same model and complete proposals. -/
theorem physicalPauliProductCkgPositiveGap_comparison_even
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) :
    physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β /
        pauliProductParentEvenComparisonConstant β K k ≤
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  apply physicalLocalPauliCkgPositiveGap_comparison hn (pauliProductHamiltonian w J) hH hβ
    (pauliProductParentEvenComparisonConstant β K k)
    (pauliProductParentEvenComparisonConstant_pos β K k)
  intro X
  exact physicalPauliProductCkg_comparison_even hn hβ w J hH K hK0 k hk hpair hK X

end QuantumAlgorithmResearch.GibbsParentHamiltonian
