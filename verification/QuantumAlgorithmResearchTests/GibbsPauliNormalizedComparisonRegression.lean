import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductNormalizedHighTemperature
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Full-space literal consumers with no site-distinctness input.

These preserve the original Hamiltonian and all complex inputs while applying
the k-squared scalar bound. Concrete repeated-site inputs are tested separately.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearchTests.GibbsPauliNormalizedComparisonRegression

variable {n : ℕ} {ι : Type*} [Fintype ι]

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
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
    physicalPauliProductDll_deviation_even_normalized
      hn hβ w J hH K hK0 k hk hpair hK X

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hk1 : 1 ≤ k) (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    : (5 / 8 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        (11 / 8 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  exact physicalPauliProductDll_comparison_five_eighths_eleven_eighths_normalized
    hn hβ w J hH K hK0 k hk hpair hK hk1 hsmall X

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hzero : K = 0 ∨ k = 0)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    : physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
      physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  exact physicalPauliProductDll_energy_eq_of_zero_strength_or_length_normalized
    hn hβ w J hH K hK0 k hk hpair hK hzero X

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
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
    physicalPauliProductDllPositiveGap_deviation_even_normalized
      hn hβ w J hH K hK0 k hk hpair hK

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hk1 : 1 ≤ k) (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    : (5 / 8 : ℝ) * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (11 / 8 : ℝ) * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  exact physicalPauliProductDllPositiveGap_comparison_five_eighths_eleven_eighths_normalized
    hn hβ w J hH K hK0 k hk hpair hK hk1 hsmall

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hzero : K = 0 ∨ k = 0)
    : physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β =
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  exact physicalPauliProductDllPositiveGap_eq_of_zero_strength_or_length_normalized
    hn hβ w J hH K hK0 k hk hpair hK hzero

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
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
    physicalPauliProductCkg_deviation_even_normalized
      hn hβ w J hH K hK0 k hk hpair hK X

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hk1 : 1 ≤ k) (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    : (5 / 8 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        (11 / 8 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  exact physicalPauliProductCkg_comparison_five_eighths_eleven_eighths_normalized
    hn hβ w J hH K hK0 k hk hpair hK hk1 hsmall X

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hzero : K = 0 ∨ k = 0)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    : physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
      physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  exact physicalPauliProductCkg_energy_eq_of_zero_strength_or_length_normalized
    hn hβ w J hH K hK0 k hk hpair hK hzero X

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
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
    physicalPauliProductCkgPositiveGap_deviation_even_normalized
      hn hβ w J hH K hK0 k hk hpair hK

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hk1 : 1 ≤ k) (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    : (5 / 8 : ℝ) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (11 / 8 : ℝ) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  exact physicalPauliProductCkgPositiveGap_comparison_five_eighths_eleven_eighths_normalized
    hn hβ w J hH K hK0 k hk hpair hK hk1 hsmall

example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hzero : K = 0 ∨ k = 0)
    : physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β =
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  exact physicalPauliProductCkgPositiveGap_eq_of_zero_strength_or_length_normalized
    hn hβ w J hH K hK0 k hk hpair hK hzero

-- The temperature endpoint is included.
example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hk1 : 1 ≤ k) (hboundary : |β| * K * (k : ℝ) = 1 / 4)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    : (5 / 8 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        (11 / 8 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  exact physicalPauliProductDll_comparison_five_eighths_eleven_eighths_normalized
    hn hβ w J hH K hK0 k hk hpair hK hk1 (le_of_eq hboundary) X

-- The theorem accepts a non-Hermitian complex input.
example
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    : |physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        ((Complex.I : ℂ) • (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) -
      physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        ((Complex.I : ℂ) • (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)))| ≤
      pauliProductNodupEvenRelativeError β K k *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        ((Complex.I : ℂ) • (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) := by
  exact physicalPauliProductCkg_deviation_even_normalized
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

#print axioms physicalPauliProductDll_deviation_even_normalized
#print axioms physicalPauliProductCkg_deviation_even_normalized
#print axioms physicalPauliProductDllPositiveGap_deviation_even_normalized
#print axioms physicalPauliProductCkgPositiveGap_deviation_even_normalized
#print axioms physicalPauliProductDll_comparison_five_eighths_eleven_eighths_normalized
#print axioms physicalPauliProductCkgPositiveGap_comparison_five_eighths_eleven_eighths_normalized
#print axioms pauliProductNodupEvenRelativeError_mul_length_eq

-- Total Hermiticity cannot be silently dropped: a lone XY term fails it.
example {n : ℕ} (i : Fin n) :
    ¬ (pauliProduct [(i, 0), (i, 1)]).IsHermitian := by
  have hxy : pauliProduct [(i, 0), (i, 1)] = Complex.I • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i := by
    simp only [pauliProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      localPauliMatrix_x, localPauliMatrix_y, mul_one]
    rw [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY, Matrix.mul_smul, ← Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.localPauliX_self_mul, one_mul]
  intro h
  rw [hxy] at h
  have heq : -(Complex.I • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i) = Complex.I • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_I, (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_isHermitian n i).eq, neg_smul] using h
  have hzero : Complex.I • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i = 0 := by
    ext a b
    have he := congrArg (fun A : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) => A a b) heq
    change -(Complex.I * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i a b) = Complex.I * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i a b at he
    exact CharZero.neg_eq_self_iff.mp he
  have hZ : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i = 0 := (smul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero
  have hone := Qatlib.Concepts.GibbsSource.SourceForms.localPauliZ_self_mul n i
  rw [hZ, zero_mul] at hone
  exact zero_ne_one hone


end QuantumAlgorithmResearchTests.GibbsPauliNormalizedComparisonRegression
