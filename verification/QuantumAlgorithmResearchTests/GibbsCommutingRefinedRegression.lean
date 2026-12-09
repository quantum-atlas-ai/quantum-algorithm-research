import QuantumAlgorithmResearch.GibbsParentHamiltonian.CommutingPauliRefinedComparison
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Literal same-model consumers, explicit constants, and actual zero-strength boundaries. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearchTests.GibbsCommutingRefined

example (β K : ℝ) (k : ℕ) : 0 < pauliProductParentRefinedComparisonConstant β K k :=
  pauliProductParentRefinedComparisonConstant_pos β K k

example (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) :
    pauliProductParentRefinedComparisonConstant β K k ≤ pauliProductParentComparisonConstant β K k :=
  pauliProductParentRefinedComparisonConstant_le_legacy β K hK0 k

example (β : ℝ) (k : ℕ) : pauliProductParentRefinedComparisonConstant β 0 k = 1 :=
  pauliProductParentRefinedComparisonConstant_zero_strength β k

example (β K : ℝ) : pauliProductParentRefinedComparisonConstant β K 0 = 1 :=
  pauliProductParentRefinedComparisonConstant_zero_length β K

variable {n : ℕ} {ι : Type*} [Fintype ι]

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (1 + |β| / 2 * Real.exp (|β| * K / 2) *
        Real.sqrt (2 * (k : ℝ) ^ 3 * K ^ 2 *
          (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2) *
        incidentGaussianRecoveryConstant β K) ^ 2 *
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductDll_comparison_refined hn hβ w J hH K hK0 k hk hpair hK X

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      pauliProductParentRefinedComparisonConstant β K k *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductCkg_comparison_refined hn hβ w J hH K hK0 k hk hpair hK X

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) :
    physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β /
        ((1 + |β| / 2 * Real.exp (|β| * K / 2) *
        Real.sqrt (2 * (k : ℝ) ^ 3 * K ^ 2 *
          (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2) *
        incidentGaussianRecoveryConstant β K) ^ 2) ≤
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β :=
  physicalPauliProductDllPositiveGap_comparison_refined hn hβ w J hH K hK0 k hk hpair hK

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) :
    physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β /
        pauliProductParentRefinedComparisonConstant β K k ≤
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β :=
  physicalPauliProductCkgPositiveGap_comparison_refined hn hβ w J hH K hK0 k hk hpair hK

example (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ 0)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  simpa only [pauliProductParentRefinedComparisonConstant_zero_strength, one_mul] using
    physicalPauliProductDll_comparison_refined hn hβ w J hH 0 le_rfl k hk hpair hK X

example (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ 0) :
    physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  simpa only [pauliProductParentRefinedComparisonConstant_zero_strength, div_one] using
    physicalPauliProductCkgPositiveGap_comparison_refined hn hβ w J hH 0 le_rfl k hk hpair hK

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalPauliProductDll_comparison_refined
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalPauliProductCkg_comparison_refined
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalPauliProductDllPositiveGap_comparison_refined
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalPauliProductCkgPositiveGap_comparison_refined

end QuantumAlgorithmResearchTests.GibbsCommutingRefined
