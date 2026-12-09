import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductHighTemperatureComparison
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    (hk1 : 1 ≤ k) (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    : |physicalDllDampedEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X - physicalDllPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      (2 * Real.exp 1 * (k : ℝ) ^ 3 * (|β| * K) ^ 2) * physicalDllPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  simpa only [pauliProductHighTemperatureError] using
    physicalPauliProductDll_deviation_highTemperature hn hβ words coeffs hHerm K hK k hlen hmutual hstrength hk1 hsmall X

-- The literal 1±epsilon bounds add no form-gap, positive-energy or epsilon<1 premise.
example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    (hk1 : 1 ≤ k) (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    (ε : ℝ) (hε : 2 * Real.exp 1 * (k : ℝ) ^ 3 * (|β| * K) ^ 2 ≤ ε)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    : |physicalDllDampedEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X - physicalDllPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤ ε * physicalDllPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      (1 - ε) * physicalDllPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤ physicalDllDampedEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalDllDampedEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤ (1 + ε) * physicalDllPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have h := physicalPauliProductDll_deviation_epsilon
    hn hβ words coeffs hHerm K hK k hlen hmutual hstrength hk1 hsmall ε
    (by simpa only [pauliProductHighTemperatureError] using hε) X
  exact ⟨h, by nlinarith [(abs_le.mp h).1], by nlinarith [(abs_le.mp h).2]⟩

example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    (hk1 : 1 ≤ k) (hsmall : |β| * K * (k : ℝ) ^ 2 ≤ 1 / 4)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    : (5 / 8 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤ physicalDllDampedEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalDllDampedEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤ (11 / 8 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductDll_comparison_five_eighths_eleven_eighths
    hn hβ words coeffs hHerm K hK k hlen hmutual hstrength hk1 hsmall X

example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    (hk1 : 1 ≤ k) (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    : |physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β - physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β| ≤
      (2 * Real.exp 1 * (k : ℝ) ^ 3 * (|β| * K) ^ 2) * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β := by
  simpa only [pauliProductHighTemperatureError] using
    physicalPauliProductDllPositiveGap_deviation_highTemperature hn hβ words coeffs hHerm K hK k hlen hmutual hstrength hk1 hsmall

-- The literal 1±epsilon bounds add no form-gap, positive-energy or epsilon<1 premise.
example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    (hk1 : 1 ≤ k) (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    (ε : ℝ) (hε : 2 * Real.exp 1 * (k : ℝ) ^ 3 * (|β| * K) ^ 2 ≤ ε)
    : |physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β - physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β| ≤ ε * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β ∧
      (1 - ε) * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β ≤ physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β ∧
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β ≤ (1 + ε) * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β := by
  have h := physicalPauliProductDllPositiveGap_deviation_epsilon
    hn hβ words coeffs hHerm K hK k hlen hmutual hstrength hk1 hsmall ε
    (by simpa only [pauliProductHighTemperatureError] using hε)
  exact ⟨h, by nlinarith [(abs_le.mp h).1], by nlinarith [(abs_le.mp h).2]⟩

example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    (hk1 : 1 ≤ k) (hsmall : |β| * K * (k : ℝ) ^ 2 ≤ 1 / 4)
    : (5 / 8 : ℝ) * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β ≤ physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β ∧
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β ≤ (11 / 8 : ℝ) * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β :=
  physicalPauliProductDllPositiveGap_comparison_five_eighths_eleven_eighths
    hn hβ words coeffs hHerm K hK k hlen hmutual hstrength hk1 hsmall

example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    (hk1 : 1 ≤ k) (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    : |physicalCkgDampedEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X - physicalCkgPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      (2 * Real.exp 1 * (k : ℝ) ^ 3 * (|β| * K) ^ 2) * physicalCkgPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  simpa only [pauliProductHighTemperatureError] using
    physicalPauliProductCkg_deviation_highTemperature hn hβ words coeffs hHerm K hK k hlen hmutual hstrength hk1 hsmall X

-- The literal 1±epsilon bounds add no form-gap, positive-energy or epsilon<1 premise.
example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    (hk1 : 1 ≤ k) (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    (ε : ℝ) (hε : 2 * Real.exp 1 * (k : ℝ) ^ 3 * (|β| * K) ^ 2 ≤ ε)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    : |physicalCkgDampedEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X - physicalCkgPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤ ε * physicalCkgPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      (1 - ε) * physicalCkgPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤ physicalCkgDampedEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalCkgDampedEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤ (1 + ε) * physicalCkgPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have h := physicalPauliProductCkg_deviation_epsilon
    hn hβ words coeffs hHerm K hK k hlen hmutual hstrength hk1 hsmall ε
    (by simpa only [pauliProductHighTemperatureError] using hε) X
  exact ⟨h, by nlinarith [(abs_le.mp h).1], by nlinarith [(abs_le.mp h).2]⟩

example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    (hk1 : 1 ≤ k) (hsmall : |β| * K * (k : ℝ) ^ 2 ≤ 1 / 4)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    : (5 / 8 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤ physicalCkgDampedEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalCkgDampedEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤ (11 / 8 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductCkg_comparison_five_eighths_eleven_eighths
    hn hβ words coeffs hHerm K hK k hlen hmutual hstrength hk1 hsmall X

example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    (hk1 : 1 ≤ k) (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    : |physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β - physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β| ≤
      (2 * Real.exp 1 * (k : ℝ) ^ 3 * (|β| * K) ^ 2) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β := by
  simpa only [pauliProductHighTemperatureError] using
    physicalPauliProductCkgPositiveGap_deviation_highTemperature hn hβ words coeffs hHerm K hK k hlen hmutual hstrength hk1 hsmall

-- The literal 1±epsilon bounds add no form-gap, positive-energy or epsilon<1 premise.
example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    (hk1 : 1 ≤ k) (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    (ε : ℝ) (hε : 2 * Real.exp 1 * (k : ℝ) ^ 3 * (|β| * K) ^ 2 ≤ ε)
    : |physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β - physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β| ≤ ε * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β ∧
      (1 - ε) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β ≤ physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β ∧
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β ≤ (1 + ε) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β := by
  have h := physicalPauliProductCkgPositiveGap_deviation_epsilon
    hn hβ words coeffs hHerm K hK k hlen hmutual hstrength hk1 hsmall ε
    (by simpa only [pauliProductHighTemperatureError] using hε)
  exact ⟨h, by nlinarith [(abs_le.mp h).1], by nlinarith [(abs_le.mp h).2]⟩

example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    (hk1 : 1 ≤ k) (hsmall : |β| * K * (k : ℝ) ^ 2 ≤ 1 / 4)
    : (5 / 8 : ℝ) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β ≤ physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β ∧
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β ≤ (11 / 8 : ℝ) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β :=
  physicalPauliProductCkgPositiveGap_comparison_five_eighths_eleven_eighths
    hn hβ words coeffs hHerm K hK k hlen hmutual hstrength hk1 hsmall

#print axioms physicalPauliProductDll_deviation_highTemperature
#print axioms physicalPauliProductDll_deviation_epsilon
#print axioms physicalPauliProductDll_comparison_five_eighths_eleven_eighths
#print axioms physicalPauliProductDllPositiveGap_deviation_highTemperature
#print axioms physicalPauliProductDllPositiveGap_deviation_epsilon
#print axioms physicalPauliProductDllPositiveGap_comparison_five_eighths_eleven_eighths
#print axioms physicalPauliProductCkg_deviation_highTemperature
#print axioms physicalPauliProductCkg_deviation_epsilon
#print axioms physicalPauliProductCkg_comparison_five_eighths_eleven_eighths
#print axioms physicalPauliProductCkgPositiveGap_deviation_highTemperature
#print axioms physicalPauliProductCkgPositiveGap_deviation_epsilon
#print axioms physicalPauliProductCkgPositiveGap_comparison_five_eighths_eleven_eighths
