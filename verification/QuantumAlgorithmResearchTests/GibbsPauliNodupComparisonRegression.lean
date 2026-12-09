import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductNodupHighTemperature
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Independent literal consumers for both complete physical models. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearchTests.GibbsPauliNodupComparisonRegression

variable {n : ℕ} {ι : Type*} [Fintype ι]

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    : |physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      (|β| * Real.exp (|β| * K / 2) *
        Real.sqrt (2 * (k : ℝ) ^ 2 * K ^ 2 *
          (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2) *
        incidentGaussianRecoveryConstant β K / 2) ^ 2 *
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  simpa only [pauliProductNodupEvenRelativeError,
    pauliProductIncidenceNodupConstant, sechComparisonScale, div_mul_eq_mul_div] using
    physicalPauliProductDll_deviation_even_nodup
      hn hβ w J hH K hK0 k hk hpair hK hnodup X

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (hk1 : 1 ≤ k) (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    : (5 / 8 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        (11 / 8 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  exact physicalPauliProductDll_comparison_five_eighths_eleven_eighths_nodup
    hn hβ w J hH K hK0 k hk hpair hK hnodup hk1 hsmall X

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (hzero : K = 0 ∨ k = 0)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    : physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
      physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  exact physicalPauliProductDll_energy_eq_of_zero_strength_or_length_nodup
    hn hβ w J hH K hK0 k hk hpair hK hnodup hzero X

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    : |physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β -
        physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β| ≤
      (|β| * Real.exp (|β| * K / 2) *
        Real.sqrt (2 * (k : ℝ) ^ 2 * K ^ 2 *
          (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2) *
        incidentGaussianRecoveryConstant β K / 2) ^ 2 *
        physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  simpa only [pauliProductNodupEvenRelativeError,
    pauliProductIncidenceNodupConstant, sechComparisonScale, div_mul_eq_mul_div] using
    physicalPauliProductDllPositiveGap_deviation_even_nodup
      hn hβ w J hH K hK0 k hk hpair hK hnodup

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (hk1 : 1 ≤ k) (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    : (5 / 8 : ℝ) * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (11 / 8 : ℝ) * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  exact physicalPauliProductDllPositiveGap_comparison_five_eighths_eleven_eighths_nodup
    hn hβ w J hH K hK0 k hk hpair hK hnodup hk1 hsmall

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (hzero : K = 0 ∨ k = 0)
    : physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β =
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  exact physicalPauliProductDllPositiveGap_eq_of_zero_strength_or_length_nodup
    hn hβ w J hH K hK0 k hk hpair hK hnodup hzero

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    : |physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      (|β| * Real.exp (|β| * K / 2) *
        Real.sqrt (2 * (k : ℝ) ^ 2 * K ^ 2 *
          (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2) *
        incidentGaussianRecoveryConstant β K / 2) ^ 2 *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  simpa only [pauliProductNodupEvenRelativeError,
    pauliProductIncidenceNodupConstant, sechComparisonScale, div_mul_eq_mul_div] using
    physicalPauliProductCkg_deviation_even_nodup
      hn hβ w J hH K hK0 k hk hpair hK hnodup X

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (hk1 : 1 ≤ k) (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    : (5 / 8 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        (11 / 8 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  exact physicalPauliProductCkg_comparison_five_eighths_eleven_eighths_nodup
    hn hβ w J hH K hK0 k hk hpair hK hnodup hk1 hsmall X

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (hzero : K = 0 ∨ k = 0)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    : physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
      physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  exact physicalPauliProductCkg_energy_eq_of_zero_strength_or_length_nodup
    hn hβ w J hH K hK0 k hk hpair hK hnodup hzero X

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    : |physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β -
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β| ≤
      (|β| * Real.exp (|β| * K / 2) *
        Real.sqrt (2 * (k : ℝ) ^ 2 * K ^ 2 *
          (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2) *
        incidentGaussianRecoveryConstant β K / 2) ^ 2 *
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  simpa only [pauliProductNodupEvenRelativeError,
    pauliProductIncidenceNodupConstant, sechComparisonScale, div_mul_eq_mul_div] using
    physicalPauliProductCkgPositiveGap_deviation_even_nodup
      hn hβ w J hH K hK0 k hk hpair hK hnodup

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (hk1 : 1 ≤ k) (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    : (5 / 8 : ℝ) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (11 / 8 : ℝ) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  exact physicalPauliProductCkgPositiveGap_comparison_five_eighths_eleven_eighths_nodup
    hn hβ w J hH K hK0 k hk hpair hK hnodup hk1 hsmall

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (hzero : K = 0 ∨ k = 0)
    : physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β =
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  exact physicalPauliProductCkgPositiveGap_eq_of_zero_strength_or_length_nodup
    hn hβ w J hH K hK0 k hk hpair hK hnodup hzero

-- The temperature endpoint is included.
example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (hk1 : 1 ≤ k) (hboundary : |β| * K * (k : ℝ) = 1 / 4)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    : (5 / 8 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        (11 / 8 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  exact physicalPauliProductDll_comparison_five_eighths_eleven_eighths_nodup
    hn hβ w J hH K hK0 k hk hpair hK hnodup hk1 (le_of_eq hboundary) X

-- The theorem accepts a non-Hermitian complex input.
example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    : |physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        ((Complex.I : ℂ) • (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) -
      physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        ((Complex.I : ℂ) • (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)))| ≤
      pauliProductNodupEvenRelativeError β K k *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        ((Complex.I : ℂ) • (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) := by
  exact physicalPauliProductCkg_deviation_even_nodup
    hn hβ w J hH K hK0 k hk hpair hK hnodup
    ((Complex.I : ℂ) • (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)))

example : pauliProductNodupEvenRelativeError 1 (1 / 8) 2 ≤ 3 / 8 := by
  apply pauliProductNodupEvenRelativeError_le_three_eighths
  · norm_num
  · norm_num
  · norm_num

example (β K : ℝ) (k : ℕ) :
    (k : ℝ) * pauliProductNodupEvenRelativeError β K k =
      pauliProductEvenRelativeError β K k :=
  pauliProductNodupEvenRelativeError_mul_length_eq β K k

#print axioms physicalPauliProductDll_deviation_even_nodup
#print axioms physicalPauliProductCkg_deviation_even_nodup
#print axioms physicalPauliProductDllPositiveGap_deviation_even_nodup
#print axioms physicalPauliProductCkgPositiveGap_deviation_even_nodup
#print axioms physicalPauliProductDll_comparison_five_eighths_eleven_eighths_nodup
#print axioms physicalPauliProductCkgPositiveGap_comparison_five_eighths_eleven_eighths_nodup
#print axioms pauliProductNodupEvenRelativeError_mul_length_eq

end QuantumAlgorithmResearchTests.GibbsPauliNodupComparisonRegression
