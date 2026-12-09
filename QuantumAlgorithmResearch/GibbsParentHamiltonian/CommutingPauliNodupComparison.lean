import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductNodupConstant
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechEvenComparison
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechEvenDeviation
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalGapLowerComparison
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-!
# Full source and gap comparisons for site-distinct Pauli interactions

Each interaction visits every physical site at most once. This additional
hypothesis improves the incidence coefficient from k cubed to k squared.
Both complete source families retain all proposals, Bohr terms and complex
inputs. The older arbitrary-word theorems and their assumptions are unchanged.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ} {ι : Type*} [Fintype ι]

theorem physicalPauliProductDll_comparison_even_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      pauliProductNodupParentEvenComparisonConstant β K k *
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply physicalLocalPauliDll_comparison_even_of_incidence hn hβ
    (pauliProductHamiltonian w J) hH K (pauliProductIncidenceNodupConstant β K k)
    (pauliProductIncidenceNodupConstant_nonneg β K k)
    (commute_pauliProductHamiltonian_conjugate w J hpair)
    (norm_incidentHamiltonian_pauliProductHamiltonian_le w J K hK)
  exact physicalPauliIncidentGradient_le_pauliProductHamiltonian_nodup w J hH β K hK0 k hk hpair hK hnodup

/-- The same complete physical CKG source, obtained from the full DLL comparison. -/
theorem physicalPauliProductCkg_comparison_even_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      pauliProductNodupParentEvenComparisonConstant β K k *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply localPauliCkg_comparison_of_dll n (pauliProductHamiltonian w J) hH β _ _ X
  intro Y
  exact physicalPauliProductDll_comparison_even_nodup hn hβ w J hH K hK0 k hk hpair hK hnodup Y

/-- Actual minimum positive DLL eigenvalues, with all model comparison premises discharged. -/
theorem physicalPauliProductDllPositiveGap_comparison_even_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup) :
    physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β /
        pauliProductNodupParentEvenComparisonConstant β K k ≤
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  apply physicalLocalPauliDllPositiveGap_comparison_of_commuting hn
    (pauliProductHamiltonian w J) hH hβ
    (commute_pauliProductHamiltonian_conjugate w J hpair)
    (pauliProductNodupParentEvenComparisonConstant β K k)
    (pauliProductNodupParentEvenComparisonConstant_pos β K k)
  intro X
  exact physicalPauliProductDll_comparison_even_nodup hn hβ w J hH K hK0 k hk hpair hK hnodup X

/-- Actual minimum positive CKG eigenvalues for the same model and complete proposals. -/
theorem physicalPauliProductCkgPositiveGap_comparison_even_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup) :
    physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β /
        pauliProductNodupParentEvenComparisonConstant β K k ≤
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  apply physicalLocalPauliCkgPositiveGap_comparison hn (pauliProductHamiltonian w J) hH hβ
    (pauliProductNodupParentEvenComparisonConstant β K k)
    (pauliProductNodupParentEvenComparisonConstant_pos β K k)
  intro X
  exact physicalPauliProductCkg_comparison_even_nodup hn hβ w J hH K hK0 k hk hpair hK hnodup X

theorem physicalPauliProductDll_comparison_even_lower_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 - pauliProductNodupEvenRelativeError β K k) *
      physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply physicalLocalPauliDll_comparison_even_lower_of_incidence hn hβ
    (pauliProductHamiltonian w J) hH K (pauliProductIncidenceNodupConstant β K k)
    (pauliProductIncidenceNodupConstant_nonneg β K k)
    (commute_pauliProductHamiltonian_conjugate w J hpair)
    (norm_incidentHamiltonian_pauliProductHamiltonian_le w J K hK)
  exact physicalPauliIncidentGradient_le_pauliProductHamiltonian_nodup w J hH β K hK0 k hk hpair hK hnodup

theorem physicalPauliProductDll_deviation_even_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
      physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      pauliProductNodupEvenRelativeError β K k * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply physicalLocalPauliDll_deviation_even_of_incidence hn hβ
    (pauliProductHamiltonian w J) hH K (pauliProductIncidenceNodupConstant β K k)
    (pauliProductIncidenceNodupConstant_nonneg β K k)
    (commute_pauliProductHamiltonian_conjugate w J hpair)
    (norm_incidentHamiltonian_pauliProductHamiltonian_le w J K hK)
  exact physicalPauliIncidentGradient_le_pauliProductHamiltonian_nodup w J hH β K hK0 k hk hpair hK hnodup

theorem physicalPauliProductDllPositiveGap_even_lower_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup) :
    (1 - pauliProductNodupEvenRelativeError β K k) *
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β := by
  apply physicalLocalPauliDllPositiveGap_lower_comparison_of_commuting hn (pauliProductHamiltonian w J) hH hβ
    (commute_pauliProductHamiltonian_conjugate w J hpair)
    (1 - pauliProductNodupEvenRelativeError β K k)
  intro X
  exact physicalPauliProductDll_comparison_even_lower_nodup hn hβ w J hH K hK0 k hk hpair hK hnodup X

theorem physicalPauliProductDllPositiveGap_deviation_even_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup) :
    |physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β -
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β| ≤
      pauliProductNodupEvenRelativeError β K k * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have hl := physicalPauliProductDllPositiveGap_even_lower_nodup hn hβ w J hH K hK0 k hk hpair hK hnodup
  have hu := physicalPauliProductDllPositiveGap_comparison_even_nodup hn hβ w J hH K hK0 k hk hpair hK hnodup
  have hp := (div_le_iff₀ (pauliProductNodupParentEvenComparisonConstant_pos β K k)).mp hu
  rw [pauliProductNodupParentEvenComparisonConstant_eq_one_add_error] at hp
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem physicalPauliProductDll_energy_eq_of_zero_strength_or_length_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (hzero : K = 0 ∨ k = 0) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
      physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have he : pauliProductNodupEvenRelativeError β K k = 0 := by
    rcases hzero with hzero | hzero
    · simp [hzero]
    · simp [hzero]
  have h := physicalPauliProductDll_deviation_even_nodup hn hβ w J hH K hK0 k hk hpair hK hnodup X
  rw [he, zero_mul] at h
  have hl := (abs_le.mp h).1
  have hu := (abs_le.mp h).2
  linarith

theorem physicalPauliProductDllPositiveGap_eq_of_zero_strength_or_length_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (hzero : K = 0 ∨ k = 0) :
    physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β =
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have he : pauliProductNodupEvenRelativeError β K k = 0 := by
    rcases hzero with hzero | hzero
    · simp [hzero]
    · simp [hzero]
  have h := physicalPauliProductDllPositiveGap_deviation_even_nodup hn hβ w J hH K hK0 k hk hpair hK hnodup
  rw [he, zero_mul] at h
  have hl := (abs_le.mp h).1
  have hu := (abs_le.mp h).2
  linarith

theorem physicalPauliProductCkg_comparison_even_lower_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 - pauliProductNodupEvenRelativeError β K k) *
      physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply physicalLocalPauliCkg_comparison_even_lower_of_incidence hn hβ
    (pauliProductHamiltonian w J) hH K (pauliProductIncidenceNodupConstant β K k)
    (pauliProductIncidenceNodupConstant_nonneg β K k)
    (commute_pauliProductHamiltonian_conjugate w J hpair)
    (norm_incidentHamiltonian_pauliProductHamiltonian_le w J K hK)
  exact physicalPauliIncidentGradient_le_pauliProductHamiltonian_nodup w J hH β K hK0 k hk hpair hK hnodup

theorem physicalPauliProductCkg_deviation_even_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
      physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      pauliProductNodupEvenRelativeError β K k * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply physicalLocalPauliCkg_deviation_even_of_incidence hn hβ
    (pauliProductHamiltonian w J) hH K (pauliProductIncidenceNodupConstant β K k)
    (pauliProductIncidenceNodupConstant_nonneg β K k)
    (commute_pauliProductHamiltonian_conjugate w J hpair)
    (norm_incidentHamiltonian_pauliProductHamiltonian_le w J K hK)
  exact physicalPauliIncidentGradient_le_pauliProductHamiltonian_nodup w J hH β K hK0 k hk hpair hK hnodup

theorem physicalPauliProductCkgPositiveGap_even_lower_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup) :
    (1 - pauliProductNodupEvenRelativeError β K k) *
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β := by
  apply physicalLocalPauliCkgPositiveGap_lower_comparison hn (pauliProductHamiltonian w J) hH hβ
    (1 - pauliProductNodupEvenRelativeError β K k)
  intro X
  exact physicalPauliProductCkg_comparison_even_lower_nodup hn hβ w J hH K hK0 k hk hpair hK hnodup X

theorem physicalPauliProductCkgPositiveGap_deviation_even_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup) :
    |physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β -
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β| ≤
      pauliProductNodupEvenRelativeError β K k * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have hl := physicalPauliProductCkgPositiveGap_even_lower_nodup hn hβ w J hH K hK0 k hk hpair hK hnodup
  have hu := physicalPauliProductCkgPositiveGap_comparison_even_nodup hn hβ w J hH K hK0 k hk hpair hK hnodup
  have hp := (div_le_iff₀ (pauliProductNodupParentEvenComparisonConstant_pos β K k)).mp hu
  rw [pauliProductNodupParentEvenComparisonConstant_eq_one_add_error] at hp
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem physicalPauliProductCkg_energy_eq_of_zero_strength_or_length_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (hzero : K = 0 ∨ k = 0) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
      physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have he : pauliProductNodupEvenRelativeError β K k = 0 := by
    rcases hzero with hzero | hzero
    · simp [hzero]
    · simp [hzero]
  have h := physicalPauliProductCkg_deviation_even_nodup hn hβ w J hH K hK0 k hk hpair hK hnodup X
  rw [he, zero_mul] at h
  have hl := (abs_le.mp h).1
  have hu := (abs_le.mp h).2
  linarith

theorem physicalPauliProductCkgPositiveGap_eq_of_zero_strength_or_length_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (hzero : K = 0 ∨ k = 0) :
    physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β =
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have he : pauliProductNodupEvenRelativeError β K k = 0 := by
    rcases hzero with hzero | hzero
    · simp [hzero]
    · simp [hzero]
  have h := physicalPauliProductCkgPositiveGap_deviation_even_nodup hn hβ w J hH K hK0 k hk hpair hK hnodup
  rw [he, zero_mul] at h
  have hl := (abs_le.mp h).1
  have hu := (abs_le.mp h).2
  linarith

end QuantumAlgorithmResearch.GibbsParentHamiltonian
