import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductIncidenceRefined
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechOptimizedComparison
import QuantumAlgorithmResearch.GibbsParentHamiltonian.CommutingPauliComparison
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalDllGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-!
# Refined DLL and CKG comparison for the same commuting Pauli product model

Each interaction is an actual finite product of the original local Pauli
matrices. The Hamiltonian is their real weighted sum. The model assumptions
are Hermiticity of that sum, pairwise commutation of the interactions, a
uniform word length, and a uniform sum of absolute coefficients at a site.
The original complete normalized 3n proposal family is preserved.

The exact normalized sech second moment and optimized Young parameter are used
after the improved combined-length incidence estimate. The older API is retained.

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

noncomputable def pauliProductParentRefinedComparisonConstant (β K : ℝ) (k : ℕ) : ℝ :=
  sechOptimizedComparisonConstant β K (pauliProductIncidenceRefinedConstant β K k)

theorem pauliProductParentRefinedComparisonConstant_pos (β K : ℝ) (k : ℕ) :
    0 < pauliProductParentRefinedComparisonConstant β K k :=
  sechOptimizedComparisonConstant_pos β K _

/-- No additional model assumption is needed to improve the previous constant. -/
theorem pauliProductParentRefinedComparisonConstant_le_legacy
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) :
    pauliProductParentRefinedComparisonConstant β K k ≤
      pauliProductParentComparisonConstant β K k := by
  unfold pauliProductParentRefinedComparisonConstant pauliProductParentComparisonConstant
  exact (sechOptimizedComparisonConstant_mono β K
    (pauliProductIncidenceRefinedConstant_le β K hK0 k)).trans
    (sechOptimizedComparisonConstant_le_legacy β K _
      (pauliProductIncidenceConstant_nonneg β K k))

@[simp] theorem pauliProductParentRefinedComparisonConstant_zero_strength (β : ℝ) (k : ℕ) :
    pauliProductParentRefinedComparisonConstant β 0 k = 1 := by
  simp [pauliProductParentRefinedComparisonConstant, pauliProductIncidenceRefinedConstant]

@[simp] theorem pauliProductParentRefinedComparisonConstant_zero_length (β K : ℝ) :
    pauliProductParentRefinedComparisonConstant β K 0 = 1 := by
  simp [pauliProductParentRefinedComparisonConstant, pauliProductIncidenceRefinedConstant]

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Complete original DLL comparison for every complex input matrix and every positive temperature. -/
theorem physicalPauliProductDll_comparison_refined
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      pauliProductParentRefinedComparisonConstant β K k *
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply physicalLocalPauliDll_comparison_optimized_of_incidence hn hβ
    (pauliProductHamiltonian w J) hH K (pauliProductIncidenceRefinedConstant β K k)
    (pauliProductIncidenceRefinedConstant_nonneg β K k)
    (commute_pauliProductHamiltonian_conjugate w J hpair)
    (norm_incidentHamiltonian_pauliProductHamiltonian_le w J K hK)
  exact physicalPauliIncidentGradient_le_pauliProductHamiltonian_refined w J hH β K hK0 k hk hpair hK

/-- The same complete physical CKG source, obtained from the full DLL comparison. -/
theorem physicalPauliProductCkg_comparison_refined
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      pauliProductParentRefinedComparisonConstant β K k *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply localPauliCkg_comparison_of_dll n (pauliProductHamiltonian w J) hH β _ _ X
  intro Y
  exact physicalPauliProductDll_comparison_refined hn hβ w J hH K hK0 k hk hpair hK Y

/-- Actual minimum positive DLL eigenvalues, with all model comparison premises discharged. -/
theorem physicalPauliProductDllPositiveGap_comparison_refined
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) :
    physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β /
        pauliProductParentRefinedComparisonConstant β K k ≤
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  apply physicalLocalPauliDllPositiveGap_comparison_of_commuting hn
    (pauliProductHamiltonian w J) hH hβ
    (commute_pauliProductHamiltonian_conjugate w J hpair)
    (pauliProductParentRefinedComparisonConstant β K k)
    (pauliProductParentRefinedComparisonConstant_pos β K k)
  intro X
  exact physicalPauliProductDll_comparison_refined hn hβ w J hH K hK0 k hk hpair hK X

/-- Actual minimum positive CKG eigenvalues for the same model and complete proposals. -/
theorem physicalPauliProductCkgPositiveGap_comparison_refined
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) :
    physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β /
        pauliProductParentRefinedComparisonConstant β K k ≤
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  apply physicalLocalPauliCkgPositiveGap_comparison hn (pauliProductHamiltonian w J) hH hβ
    (pauliProductParentRefinedComparisonConstant β K k)
    (pauliProductParentRefinedComparisonConstant_pos β K k)
  intro X
  exact physicalPauliProductCkg_comparison_refined hn hβ w J hH K hK0 k hk hpair hK X

end QuantumAlgorithmResearch.GibbsParentHamiltonian
