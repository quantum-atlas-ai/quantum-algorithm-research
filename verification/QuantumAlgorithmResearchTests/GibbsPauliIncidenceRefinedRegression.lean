import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductIncidenceRefined
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechComparison
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Literal consumers of the refined same-model incidence bound and its empty boundaries. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearchTests.GibbsPauliIncidenceRefined

example (β K : ℝ) (k : ℕ) :
    pauliProductIncidenceRefinedConstant β K k =
      2 * (k : ℝ) ^ 3 * K ^ 2 * (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2 := rfl

example (β K : ℝ) (k : ℕ) : 0 ≤ pauliProductIncidenceRefinedConstant β K k :=
  pauliProductIncidenceRefinedConstant_nonneg β K k

example (β K : ℝ) : pauliProductIncidenceRefinedConstant β K 0 = 0 := by
  simp [pauliProductIncidenceRefinedConstant]

example (β K : ℝ) : pauliProductIncidenceRefinedConstant β K 1 = 2 * K ^ 2 := by
  simp [pauliProductIncidenceRefinedConstant]

example (K : ℝ) (k : ℕ) : pauliProductIncidenceRefinedConstant 0 K k =
    2 * (k : ℝ) ^ 3 * K ^ 2 := by
  simp [pauliProductIncidenceRefinedConstant]

example (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) :
    2 * (k : ℝ) ^ 3 * K ^ 2 * (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2 ≤
      2 * (k : ℝ) ^ 3 * K ^ 2 * (Real.exp (|β| * K / 2) ^ k) ^ 4 :=
  pauliProductIncidenceRefinedConstant_le β K hK0 k

example (ρ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) :
    (∑ p : Fin 0 × Fin 3, kmsNorm ρ
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 0 p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 0 p) ^ 2) = 0 := by
  simp

example {n : ℕ} {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hρ : ρ.PosDef)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (M : ℝ) (hM : 1 ≤ M)
    (hsharp : ∀ p : Fin n × Fin 3, ‖sharp ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (hflat : ∀ p : Fin n × Fin 3, ‖flat ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M) :
    kmsNorm ρ (pauliProduct ([] : List (Fin n × Fin 3)) * Y -
      Y * pauliProduct ([] : List (Fin n × Fin 3))) ≤ 0 := by
  simpa only [List.length_nil, Finset.range_zero, Finset.sum_empty, mul_zero] using
    kmsNorm_pauliProduct_commutator_le_sum_refined hρ [] Y M hM 0 (by simp) hsharp hflat

section Model

variable {n : ℕ} {ι : Type*} [Fintype ι]

example (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian) (β K : ℝ) (hK0 : 0 ≤ K)
    (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      (incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
        Y * incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      (2 * (k : ℝ) ^ 3 * K ^ 2 * (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 :=
  physicalPauliIncidentGradient_le_pauliProductHamiltonian_refined w J hH β K hK0 k hk hpair hK Y

example (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian) (K : ℝ) (hK0 : 0 ≤ K)
    (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      sechIncidentComparisonConstant β K (pauliProductIncidenceRefinedConstant β K k) *
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  exact physicalLocalPauliDll_comparison_of_incidence hn hβ (pauliProductHamiltonian w J) hH
    K (pauliProductIncidenceRefinedConstant β K k) (pauliProductIncidenceRefinedConstant_nonneg β K k)
    (commute_pauliProductHamiltonian_conjugate w J hpair)
    (norm_incidentHamiltonian_pauliProductHamiltonian_le w J K hK)
    (physicalPauliIncidentGradient_le_pauliProductHamiltonian_refined
      w J hH β K hK0 k hk hpair hK) X

example (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian) (K : ℝ) (hK0 : 0 ≤ K)
    (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      sechIncidentComparisonConstant β K (pauliProductIncidenceRefinedConstant β K k) *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  exact physicalLocalPauliCkg_comparison_of_incidence hn hβ (pauliProductHamiltonian w J) hH
    K (pauliProductIncidenceRefinedConstant β K k) (pauliProductIncidenceRefinedConstant_nonneg β K k)
    (commute_pauliProductHamiltonian_conjugate w J hpair)
    (norm_incidentHamiltonian_pauliProductHamiltonian_le w J K hK)
    (physicalPauliIncidentGradient_le_pauliProductHamiltonian_refined
      w J hH β K hK0 k hk hpair hK) X

end Model

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.kmsNorm_pauliProduct_commutator_le_sum_refined
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.pauliProductIncidenceRefinedConstant_le
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalPauliIncidentGradient_le_pauliProductHamiltonian_refined

end QuantumAlgorithmResearchTests.GibbsPauliIncidenceRefined
