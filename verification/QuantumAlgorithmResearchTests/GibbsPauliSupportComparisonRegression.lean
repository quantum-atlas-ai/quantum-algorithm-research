import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductSupportHighTemperature
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Full-space literal consumers with only a distinct-site cardinality bound.

These preserve the original Hamiltonian and all complex inputs. The locality
bound is not a bound on raw word length; a concrete three-letter word on one
site below directly tests that distinction at the temperature endpoint.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearchTests.GibbsPauliSupportComparisonRegression

variable {n : ℕ} {ι : Type*} [Fintype ι]

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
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
    physicalPauliProductDll_deviation_even_support_card
      hn hβ w J hH K hK0 k hk hpair hK X

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hk1 : 1 ≤ k) (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    : (5 / 8 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        (11 / 8 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  exact physicalPauliProductDll_comparison_five_eighths_eleven_eighths_support_card
    hn hβ w J hH K hK0 k hk hpair hK hk1 hsmall X

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hzero : K = 0 ∨ k = 0)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    : physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
      physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  exact physicalPauliProductDll_energy_eq_of_zero_strength_or_length_support_card
    hn hβ w J hH K hK0 k hk hpair hK hzero X

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    : |physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β -
        physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β| ≤
      (|β| * Real.exp (|β| * K / 2) *
        Real.sqrt (2 * (k : ℝ) ^ 2 * K ^ 2 *
          (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2) *
        incidentGaussianRecoveryConstant β K / 2) ^ 2 *
        physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  simpa only [pauliProductNodupEvenRelativeError,
    pauliProductIncidenceNodupConstant, sechComparisonScale, div_mul_eq_mul_div] using
    physicalPauliProductDllPositiveGap_deviation_even_support_card
      hn hβ w J hH K hK0 k hk hpair hK

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hk1 : 1 ≤ k) (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    : (5 / 8 : ℝ) * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (11 / 8 : ℝ) * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  exact physicalPauliProductDllPositiveGap_comparison_five_eighths_eleven_eighths_support_card
    hn hβ w J hH K hK0 k hk hpair hK hk1 hsmall

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hzero : K = 0 ∨ k = 0)
    : physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β =
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  exact physicalPauliProductDllPositiveGap_eq_of_zero_strength_or_length_support_card
    hn hβ w J hH K hK0 k hk hpair hK hzero

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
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
    physicalPauliProductCkg_deviation_even_support_card
      hn hβ w J hH K hK0 k hk hpair hK X

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hk1 : 1 ≤ k) (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    : (5 / 8 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        (11 / 8 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  exact physicalPauliProductCkg_comparison_five_eighths_eleven_eighths_support_card
    hn hβ w J hH K hK0 k hk hpair hK hk1 hsmall X

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hzero : K = 0 ∨ k = 0)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    : physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
      physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  exact physicalPauliProductCkg_energy_eq_of_zero_strength_or_length_support_card
    hn hβ w J hH K hK0 k hk hpair hK hzero X

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    : |physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β -
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β| ≤
      (|β| * Real.exp (|β| * K / 2) *
        Real.sqrt (2 * (k : ℝ) ^ 2 * K ^ 2 *
          (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2) *
        incidentGaussianRecoveryConstant β K / 2) ^ 2 *
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  simpa only [pauliProductNodupEvenRelativeError,
    pauliProductIncidenceNodupConstant, sechComparisonScale, div_mul_eq_mul_div] using
    physicalPauliProductCkgPositiveGap_deviation_even_support_card
      hn hβ w J hH K hK0 k hk hpair hK

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hk1 : 1 ≤ k) (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    : (5 / 8 : ℝ) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (11 / 8 : ℝ) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  exact physicalPauliProductCkgPositiveGap_comparison_five_eighths_eleven_eighths_support_card
    hn hβ w J hH K hK0 k hk hpair hK hk1 hsmall

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hzero : K = 0 ∨ k = 0)
    : physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β =
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  exact physicalPauliProductCkgPositiveGap_eq_of_zero_strength_or_length_support_card
    hn hβ w J hH K hK0 k hk hpair hK hzero

-- The temperature endpoint is included.
example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hk1 : 1 ≤ k) (hboundary : |β| * K * (k : ℝ) = 1 / 4)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    : (5 / 8 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        (11 / 8 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  exact physicalPauliProductDll_comparison_five_eighths_eleven_eighths_support_card
    hn hβ w J hH K hK0 k hk hpair hK hk1 (le_of_eq hboundary) X

-- The theorem accepts a non-Hermitian complex input.
example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    : |physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        ((Complex.I : ℂ) • (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) -
      physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        ((Complex.I : ℂ) • (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)))| ≤
      pauliProductNodupEvenRelativeError β K k *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        ((Complex.I : ℂ) • (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) := by
  exact physicalPauliProductCkg_deviation_even_support_card
    hn hβ w J hH K hK0 k hk hpair hK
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

#print axioms physicalPauliProductDll_deviation_even_support_card
#print axioms physicalPauliProductCkg_deviation_even_support_card
#print axioms physicalPauliProductDllPositiveGap_deviation_even_support_card
#print axioms physicalPauliProductCkgPositiveGap_deviation_even_support_card
#print axioms physicalPauliProductDll_comparison_five_eighths_eleven_eighths_support_card
#print axioms physicalPauliProductCkgPositiveGap_comparison_five_eighths_eleven_eighths_support_card
#print axioms pauliProductNodupEvenRelativeError_mul_length_eq


-- Actual three-letter input on one site: the old length-one hypothesis is false.
private def paddedWord : Unit → List (Fin 1 × Fin 3) :=
  fun _ => [(0, 0), (0, 0), (0, 2)]

private def paddedCoefficient : Unit → ℝ := fun _ => 1

private theorem paddedWord_product :
    pauliProduct (paddedWord ()) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
  change Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) *
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * 1)) = _
  rw [mul_one, ← Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul, one_mul]

private theorem paddedWord_hamiltonian :
    pauliProductHamiltonian paddedWord paddedCoefficient = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
  simpa only [pauliProductHamiltonian, Fintype.sum_unique, paddedCoefficient,
    Complex.ofReal_one, one_smul] using paddedWord_product

private theorem paddedWord_hermitian :
    (pauliProductHamiltonian paddedWord paddedCoefficient).IsHermitian := by
  rw [paddedWord_hamiltonian]
  exact Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 2)

private theorem paddedWord_support : ∀ j, (pauliProductSupport (paddedWord j)).card ≤ 1 := by
  intro j
  simp [paddedWord, pauliProductSupport]

private theorem paddedWord_pair : ∀ j l,
    Commute (pauliProduct (paddedWord j)) (pauliProduct (paddedWord l)) := by
  intro j l
  cases j
  cases l
  exact Commute.refl _

private theorem paddedWord_strength : ∀ i,
    pauliProductLocalStrength paddedWord paddedCoefficient i ≤ 1 := by
  intro i
  fin_cases i
  norm_num [pauliProductLocalStrength, pauliProductIncidentTerms,
    pauliProductSupport, paddedWord, paddedCoefficient]

example : ¬ (paddedWord ()).length ≤ 1 := by decide

example : (pauliProductSupport (paddedWord ())).card = 1 := by decide

example (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    (5 / 8 : ℝ) * physicalDllPlainEnergy
        (pauliProductHamiltonian paddedWord paddedCoefficient) paddedWord_hermitian
        (1 / 4) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X ≤
      physicalDllDampedEnergy
        (pauliProductHamiltonian paddedWord paddedCoefficient) paddedWord_hermitian
        (1 / 4) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X ∧
      physicalDllDampedEnergy
        (pauliProductHamiltonian paddedWord paddedCoefficient) paddedWord_hermitian
        (1 / 4) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X ≤
        (11 / 8 : ℝ) * physicalDllPlainEnergy
        (pauliProductHamiltonian paddedWord paddedCoefficient) paddedWord_hermitian
        (1 / 4) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X := by
  exact physicalPauliProductDll_comparison_five_eighths_eleven_eighths_support_card
    (by norm_num) (by norm_num) paddedWord paddedCoefficient paddedWord_hermitian
    1 (by norm_num) 1 paddedWord_support paddedWord_pair paddedWord_strength
    (by norm_num) (by norm_num) X

example :
    (5 / 8 : ℝ) * physicalLocalPauliCkgPlainPositiveGap 1
        (pauliProductHamiltonian paddedWord paddedCoefficient) paddedWord_hermitian (1 / 4) ≤
      physicalLocalPauliCkgDampedPositiveGap 1
        (pauliProductHamiltonian paddedWord paddedCoefficient) paddedWord_hermitian (1 / 4) ∧
      physicalLocalPauliCkgDampedPositiveGap 1
        (pauliProductHamiltonian paddedWord paddedCoefficient) paddedWord_hermitian (1 / 4) ≤
        (11 / 8 : ℝ) * physicalLocalPauliCkgPlainPositiveGap 1
        (pauliProductHamiltonian paddedWord paddedCoefficient) paddedWord_hermitian (1 / 4) := by
  exact physicalPauliProductCkgPositiveGap_comparison_five_eighths_eleven_eighths_support_card
    (by norm_num) (by norm_num) paddedWord paddedCoefficient paddedWord_hermitian
    1 (by norm_num) 1 paddedWord_support paddedWord_pair paddedWord_strength
    (by norm_num) (by norm_num)

example (L : List (Fin n × Fin 3)) :
    (∑ p : Fin n × Fin 3, if pauliProductAffected p L then (1 : ℝ) else 0) ≤
      2 * ((pauliProductSupport L).card : ℝ) :=
  sum_pauliProductAffected_le_support_card L

example : (∑ p : Fin 0 × Fin 3,
    if pauliProductAffected p [] then (1 : ℝ) else 0) = 0 := by simp

#print axioms pauliProductFlip_site_xor
#print axioms sum_pauliProductAffected_le_support_card
#print axioms physicalPauliIncidentGradient_le_pauliProductHamiltonian_support_card
#print axioms paddedWord_hermitian

-- A total-Hermitian cancellation family whose individual words are anti-Hermitian.
private def cancellationWords : Fin 2 → List (Fin 1 × Fin 3) :=
  fun j => if j = 0 then [(0, 0), (0, 1)] else [(0, 1), (0, 0)]

private def cancellationCoefficients : Fin 2 → ℝ := fun _ => 1

private theorem xyProduct :
    pauliProduct ([(0, 0), (0, 1)] : List (Fin 1 × Fin 3)) =
      Complex.I • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ 1 0 := by
  simp only [pauliProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    localPauliMatrix_x, localPauliMatrix_y, mul_one]
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY, Matrix.mul_smul, ← Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.localPauliX_self_mul, one_mul]

private theorem yxProduct :
    pauliProduct ([(0, 1), (0, 0)] : List (Fin 1 × Fin 3)) =
      -Complex.I • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ 1 0 := by
  simp only [pauliProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    localPauliMatrix_x, localPauliMatrix_y, mul_one]
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY, Matrix.smul_mul, Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_mul_X,
    mul_neg, ← Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.localPauliX_self_mul, one_mul]
  simp

private theorem cancellation_hamiltonian :
    pauliProductHamiltonian cancellationWords cancellationCoefficients = 0 := by
  simp [pauliProductHamiltonian, Fin.sum_univ_two, cancellationWords,
    cancellationCoefficients, xyProduct, yxProduct]

private theorem cancellation_hermitian :
    (pauliProductHamiltonian cancellationWords cancellationCoefficients).IsHermitian := by
  rw [cancellation_hamiltonian]
  exact Matrix.isHermitian_zero

private theorem cancellation_support : ∀ j,
    (pauliProductSupport (cancellationWords j)).card ≤ 1 := by
  intro j
  fin_cases j <;> decide

private theorem cancellation_pair : ∀ j l,
    Commute (pauliProduct (cancellationWords j)) (pauliProduct (cancellationWords l)) := by
  intro j l
  change _ * _ = _ * _
  fin_cases j <;> fin_cases l <;>
    simp [cancellationWords, xyProduct, yxProduct, smul_smul]

private theorem cancellation_strength : ∀ i,
    pauliProductLocalStrength cancellationWords cancellationCoefficients i ≤ 2 := by
  intro i
  fin_cases i
  norm_num [pauliProductLocalStrength, pauliProductIncidentTerms, Finset.sum_filter,
    Fin.sum_univ_two, cancellationWords, cancellationCoefficients, pauliProductSupport]
  exact Finset.card_le_univ _

-- This is an energy-deviation bound on the original H, not a claim E₀=0.
example {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    |physicalDllDampedEnergy
        (pauliProductHamiltonian cancellationWords cancellationCoefficients)
        cancellation_hermitian β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X -
      physicalDllPlainEnergy
        (pauliProductHamiltonian cancellationWords cancellationCoefficients)
        cancellation_hermitian β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X| ≤
      pauliProductNodupEvenRelativeError β 2 1 * physicalDllPlainEnergy
        (pauliProductHamiltonian cancellationWords cancellationCoefficients)
        cancellation_hermitian β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X := by
  exact physicalPauliProductDll_deviation_even_support_card (by norm_num) hβ
    cancellationWords cancellationCoefficients cancellation_hermitian 2 (by norm_num)
    1 cancellation_support cancellation_pair cancellation_strength X

#print axioms cancellation_hamiltonian


end QuantumAlgorithmResearchTests.GibbsPauliSupportComparisonRegression
