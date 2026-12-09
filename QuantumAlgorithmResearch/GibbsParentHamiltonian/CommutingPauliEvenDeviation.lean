import QuantumAlgorithmResearch.GibbsParentHamiltonian.CommutingPauliEvenComparison
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechEvenDeviation
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalGapLowerComparison
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-!
# Two-sided energies and actual positive gaps for the commuting Pauli product model

The exact squared scale controls both signs of the complete physical source
deviation. The model assumptions remain those of the preceding comparison.
The spectral result uses the actual minimum positive eigenvalues and their
proved common Gibbs kernel; no externally supplied form gap is assumed.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ} {ι : Type*} [Fintype ι]

theorem physicalPauliProductDll_comparison_even_lower
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 - pauliProductEvenRelativeError β K k) *
      physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply physicalLocalPauliDll_comparison_even_lower_of_incidence hn hβ
    (pauliProductHamiltonian w J) hH K (pauliProductIncidenceRefinedConstant β K k)
    (pauliProductIncidenceRefinedConstant_nonneg β K k)
    (commute_pauliProductHamiltonian_conjugate w J hpair)
    (norm_incidentHamiltonian_pauliProductHamiltonian_le w J K hK)
  exact physicalPauliIncidentGradient_le_pauliProductHamiltonian_refined w J hH β K hK0 k hk hpair hK

theorem physicalPauliProductDll_deviation_even
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
      physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      pauliProductEvenRelativeError β K k * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply physicalLocalPauliDll_deviation_even_of_incidence hn hβ
    (pauliProductHamiltonian w J) hH K (pauliProductIncidenceRefinedConstant β K k)
    (pauliProductIncidenceRefinedConstant_nonneg β K k)
    (commute_pauliProductHamiltonian_conjugate w J hpair)
    (norm_incidentHamiltonian_pauliProductHamiltonian_le w J K hK)
  exact physicalPauliIncidentGradient_le_pauliProductHamiltonian_refined w J hH β K hK0 k hk hpair hK

theorem physicalPauliProductDllPositiveGap_even_lower
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) :
    (1 - pauliProductEvenRelativeError β K k) *
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β := by
  apply physicalLocalPauliDllPositiveGap_lower_comparison_of_commuting hn (pauliProductHamiltonian w J) hH hβ
    (commute_pauliProductHamiltonian_conjugate w J hpair)
    (1 - pauliProductEvenRelativeError β K k)
  intro X
  exact physicalPauliProductDll_comparison_even_lower hn hβ w J hH K hK0 k hk hpair hK X

theorem physicalPauliProductDllPositiveGap_deviation_even
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) :
    |physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β -
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β| ≤
      pauliProductEvenRelativeError β K k * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have hl := physicalPauliProductDllPositiveGap_even_lower hn hβ w J hH K hK0 k hk hpair hK
  have hu := physicalPauliProductDllPositiveGap_comparison_even hn hβ w J hH K hK0 k hk hpair hK
  have hp := (div_le_iff₀ (pauliProductParentEvenComparisonConstant_pos β K k)).mp hu
  rw [pauliProductParentEvenComparisonConstant_eq_one_add_error] at hp
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem physicalPauliProductDll_energy_eq_of_zero_strength_or_length
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hzero : K = 0 ∨ k = 0) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
      physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have he : pauliProductEvenRelativeError β K k = 0 := by
    rcases hzero with hzero | hzero
    · simp [hzero]
    · simp [hzero]
  have h := physicalPauliProductDll_deviation_even hn hβ w J hH K hK0 k hk hpair hK X
  rw [he, zero_mul] at h
  have hl := (abs_le.mp h).1
  have hu := (abs_le.mp h).2
  linarith

theorem physicalPauliProductDllPositiveGap_eq_of_zero_strength_or_length
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hzero : K = 0 ∨ k = 0) :
    physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β =
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have he : pauliProductEvenRelativeError β K k = 0 := by
    rcases hzero with hzero | hzero
    · simp [hzero]
    · simp [hzero]
  have h := physicalPauliProductDllPositiveGap_deviation_even hn hβ w J hH K hK0 k hk hpair hK
  rw [he, zero_mul] at h
  have hl := (abs_le.mp h).1
  have hu := (abs_le.mp h).2
  linarith

theorem physicalPauliProductCkg_comparison_even_lower
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 - pauliProductEvenRelativeError β K k) *
      physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply physicalLocalPauliCkg_comparison_even_lower_of_incidence hn hβ
    (pauliProductHamiltonian w J) hH K (pauliProductIncidenceRefinedConstant β K k)
    (pauliProductIncidenceRefinedConstant_nonneg β K k)
    (commute_pauliProductHamiltonian_conjugate w J hpair)
    (norm_incidentHamiltonian_pauliProductHamiltonian_le w J K hK)
  exact physicalPauliIncidentGradient_le_pauliProductHamiltonian_refined w J hH β K hK0 k hk hpair hK

theorem physicalPauliProductCkg_deviation_even
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
      physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      pauliProductEvenRelativeError β K k * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply physicalLocalPauliCkg_deviation_even_of_incidence hn hβ
    (pauliProductHamiltonian w J) hH K (pauliProductIncidenceRefinedConstant β K k)
    (pauliProductIncidenceRefinedConstant_nonneg β K k)
    (commute_pauliProductHamiltonian_conjugate w J hpair)
    (norm_incidentHamiltonian_pauliProductHamiltonian_le w J K hK)
  exact physicalPauliIncidentGradient_le_pauliProductHamiltonian_refined w J hH β K hK0 k hk hpair hK

theorem physicalPauliProductCkgPositiveGap_even_lower
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) :
    (1 - pauliProductEvenRelativeError β K k) *
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β := by
  apply physicalLocalPauliCkgPositiveGap_lower_comparison hn (pauliProductHamiltonian w J) hH hβ
    (1 - pauliProductEvenRelativeError β K k)
  intro X
  exact physicalPauliProductCkg_comparison_even_lower hn hβ w J hH K hK0 k hk hpair hK X

theorem physicalPauliProductCkgPositiveGap_deviation_even
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) :
    |physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β -
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β| ≤
      pauliProductEvenRelativeError β K k * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have hl := physicalPauliProductCkgPositiveGap_even_lower hn hβ w J hH K hK0 k hk hpair hK
  have hu := physicalPauliProductCkgPositiveGap_comparison_even hn hβ w J hH K hK0 k hk hpair hK
  have hp := (div_le_iff₀ (pauliProductParentEvenComparisonConstant_pos β K k)).mp hu
  rw [pauliProductParentEvenComparisonConstant_eq_one_add_error] at hp
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem physicalPauliProductCkg_energy_eq_of_zero_strength_or_length
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hzero : K = 0 ∨ k = 0) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
      physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have he : pauliProductEvenRelativeError β K k = 0 := by
    rcases hzero with hzero | hzero
    · simp [hzero]
    · simp [hzero]
  have h := physicalPauliProductCkg_deviation_even hn hβ w J hH K hK0 k hk hpair hK X
  rw [he, zero_mul] at h
  have hl := (abs_le.mp h).1
  have hu := (abs_le.mp h).2
  linarith

theorem physicalPauliProductCkgPositiveGap_eq_of_zero_strength_or_length
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hzero : K = 0 ∨ k = 0) :
    physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β =
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have he : pauliProductEvenRelativeError β K k = 0 := by
    rcases hzero with hzero | hzero
    · simp [hzero]
    · simp [hzero]
  have h := physicalPauliProductCkgPositiveGap_deviation_even hn hβ w J hH K hK0 k hk hpair hK
  rw [he, zero_mul] at h
  have hl := (abs_le.mp h).1
  have hu := (abs_le.mp h).2
  linarith

end QuantumAlgorithmResearch.GibbsParentHamiltonian
