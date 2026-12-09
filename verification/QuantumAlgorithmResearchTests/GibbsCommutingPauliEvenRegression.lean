import QuantumAlgorithmResearch.GibbsParentHamiltonian.CommutingPauliEvenDeviation
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- These consumer types spell out the refined incidence coefficient.
-- X is an arbitrary complex matrix; no self-adjointness or positive-energy premise is present.

example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (1 + sechComparisonScale β K
        (2 * (k : ℝ) ^ 3 * K ^ 2 * (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2) ^ 2) *
        physicalDllPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  simpa only [pauliProductParentEvenComparisonConstant, sechEvenComparisonConstant,
    pauliProductIncidenceRefinedConstant] using
    physicalPauliProductDll_comparison_even hn hβ words coeffs hHerm K hK k hlen hmutual hstrength X

example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (1 + sechComparisonScale β K
        (2 * (k : ℝ) ^ 3 * K ^ 2 * (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2) ^ 2) *
        physicalCkgPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  simpa only [pauliProductParentEvenComparisonConstant, sechEvenComparisonConstant,
    pauliProductIncidenceRefinedConstant] using
    physicalPauliProductCkg_comparison_even hn hβ words coeffs hHerm K hK k hlen hmutual hstrength X

example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 - sechComparisonScale β K
        (2 * (k : ℝ) ^ 3 * K ^ 2 * (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2) ^ 2) *
        physicalDllPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      physicalDllDampedEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  simpa only [pauliProductEvenRelativeError, pauliProductIncidenceRefinedConstant] using
    physicalPauliProductDll_comparison_even_lower hn hβ words coeffs hHerm K hK k hlen hmutual hstrength X

example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 - sechComparisonScale β K
        (2 * (k : ℝ) ^ 3 * K ^ 2 * (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2) ^ 2) *
        physicalCkgPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      physicalCkgDampedEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  simpa only [pauliProductEvenRelativeError, pauliProductIncidenceRefinedConstant] using
    physicalPauliProductCkg_comparison_even_lower hn hβ words coeffs hHerm K hK k hlen hmutual hstrength X

example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalDllDampedEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
        physicalDllPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      (sechComparisonScale β K
        (2 * (k : ℝ) ^ 3 * K ^ 2 * (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2) ^ 2) *
        physicalDllPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  simpa only [pauliProductEvenRelativeError, pauliProductIncidenceRefinedConstant] using
    physicalPauliProductDll_deviation_even hn hβ words coeffs hHerm K hK k hlen hmutual hstrength X

example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalCkgDampedEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
        physicalCkgPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      (sechComparisonScale β K
        (2 * (k : ℝ) ^ 3 * K ^ 2 * (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2) ^ 2) *
        physicalCkgPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  simpa only [pauliProductEvenRelativeError, pauliProductIncidenceRefinedConstant] using
    physicalPauliProductCkg_deviation_even hn hβ words coeffs hHerm K hK k hlen hmutual hstrength X

example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    : physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β ≤
      (1 + sechComparisonScale β K
        (2 * (k : ℝ) ^ 3 * K ^ 2 * (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2) ^ 2) *
        physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β := by
  have h := physicalPauliProductDllPositiveGap_comparison_even hn hβ words coeffs hHerm K hK k hlen hmutual hstrength
  calc
    _ ≤ physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β *
        pauliProductParentEvenComparisonConstant β K k :=
      (div_le_iff₀ (pauliProductParentEvenComparisonConstant_pos β K k)).mp h
    _ = _ := by
      simp only [pauliProductParentEvenComparisonConstant, sechEvenComparisonConstant,
        pauliProductIncidenceRefinedConstant]
      ring

example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    : physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β ≤
      (1 + sechComparisonScale β K
        (2 * (k : ℝ) ^ 3 * K ^ 2 * (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2) ^ 2) *
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β := by
  have h := physicalPauliProductCkgPositiveGap_comparison_even hn hβ words coeffs hHerm K hK k hlen hmutual hstrength
  calc
    _ ≤ physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β *
        pauliProductParentEvenComparisonConstant β K k :=
      (div_le_iff₀ (pauliProductParentEvenComparisonConstant_pos β K k)).mp h
    _ = _ := by
      simp only [pauliProductParentEvenComparisonConstant, sechEvenComparisonConstant,
        pauliProductIncidenceRefinedConstant]
      ring

example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    : |physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β -
        physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β| ≤
      (sechComparisonScale β K
        (2 * (k : ℝ) ^ 3 * K ^ 2 * (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2) ^ 2) *
        physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β := by
  simpa only [pauliProductEvenRelativeError, pauliProductIncidenceRefinedConstant] using
    physicalPauliProductDllPositiveGap_deviation_even hn hβ words coeffs hHerm K hK k hlen hmutual hstrength

example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    : |physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β -
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β| ≤
      (sechComparisonScale β K
        (2 * (k : ℝ) ^ 3 * K ^ 2 * (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2) ^ 2) *
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β := by
  simpa only [pauliProductEvenRelativeError, pauliProductIncidenceRefinedConstant] using
    physicalPauliProductCkgPositiveGap_deviation_even hn hβ words coeffs hHerm K hK k hlen hmutual hstrength

-- i times identity is a non-Hermitian complex input in this nonzero dimension.
example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    : |physicalDllDampedEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (Complex.I • (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) -
        physicalDllPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (Complex.I • (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)))| ≤
      (sechComparisonScale β K
        (2 * (k : ℝ) ^ 3 * K ^ 2 * (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2) ^ 2) *
        physicalDllPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (Complex.I • (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) := by
  simpa only [pauliProductEvenRelativeError, pauliProductIncidenceRefinedConstant] using
    physicalPauliProductDll_deviation_even hn hβ words coeffs hHerm K hK k hlen hmutual hstrength (Complex.I • (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)))

-- Zero plain energy gives zero damped energy directly; no energy ratio is formed.
example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hzero : physicalDllPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0) :
    physicalDllDampedEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 := by
  have h := physicalPauliProductDll_deviation_even hn hβ words coeffs hHerm K hK k hlen hmutual hstrength X
  rw [hzero, sub_zero, mul_zero] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

-- Zero plain energy gives zero damped energy directly; no energy ratio is formed.
example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hzero : physicalCkgPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0) :
    physicalCkgDampedEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 := by
  have h := physicalPauliProductCkg_deviation_even hn hβ words coeffs hHerm K hK k hlen hmutual hstrength X
  rw [hzero, sub_zero, mul_zero] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

-- The zero-strength boundary is tested for both energies and actual minimum positive eigenvalues.
example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ 0)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = physicalDllPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β = physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β := by
  exact ⟨physicalPauliProductDll_energy_eq_of_zero_strength_or_length
      hn hβ words coeffs hHerm 0 (le_refl 0) k hlen hmutual hstrength (Or.inl rfl) X,
    physicalPauliProductDllPositiveGap_eq_of_zero_strength_or_length
      hn hβ words coeffs hHerm 0 (le_refl 0) k hlen hmutual hstrength (Or.inl rfl)⟩

-- The zero-strength boundary is tested for both energies and actual minimum positive eigenvalues.
example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (k : ℕ)
    (hlen : ∀ a, (words a).length ≤ k)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ 0)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = physicalCkgPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β = physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β := by
  exact ⟨physicalPauliProductCkg_energy_eq_of_zero_strength_or_length
      hn hβ words coeffs hHerm 0 (le_refl 0) k hlen hmutual hstrength (Or.inl rfl) X,
    physicalPauliProductCkgPositiveGap_eq_of_zero_strength_or_length
      hn hβ words coeffs hHerm 0 (le_refl 0) k hlen hmutual hstrength (Or.inl rfl)⟩

-- The zero-length boundary is tested for both energies and actual minimum positive eigenvalues.
example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K)
    (hlen : ∀ a, (words a).length ≤ 0)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = physicalDllPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β = physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β := by
  exact ⟨physicalPauliProductDll_energy_eq_of_zero_strength_or_length
      hn hβ words coeffs hHerm K hK 0 hlen hmutual hstrength (Or.inr rfl) X,
    physicalPauliProductDllPositiveGap_eq_of_zero_strength_or_length
      hn hβ words coeffs hHerm K hK 0 hlen hmutual hstrength (Or.inr rfl)⟩

-- The zero-length boundary is tested for both energies and actual minimum positive eigenvalues.
example
    {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (words : ι → List (Fin n × Fin 3)) (coeffs : ι → ℝ)
    (hHerm : (pauliProductHamiltonian words coeffs).IsHermitian)
    (K : ℝ) (hK : 0 ≤ K)
    (hlen : ∀ a, (words a).length ≤ 0)
    (hmutual : ∀ a b, Commute (pauliProduct (words a)) (pauliProduct (words b)))
    (hstrength : ∀ i, pauliProductLocalStrength words coeffs i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = physicalCkgPlainEnergy (pauliProductHamiltonian words coeffs) hHerm β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β = physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian words coeffs) hHerm β := by
  exact ⟨physicalPauliProductCkg_energy_eq_of_zero_strength_or_length
      hn hβ words coeffs hHerm K hK 0 hlen hmutual hstrength (Or.inr rfl) X,
    physicalPauliProductCkgPositiveGap_eq_of_zero_strength_or_length
      hn hβ words coeffs hHerm K hK 0 hlen hmutual hstrength (Or.inr rfl)⟩

-- The k>=1 exact coefficient checks the combined exponent and its factor one half.
example (β K : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    pauliProductParentEvenComparisonConstant β K k =
      1 + ((k : ℝ) ^ 3 * (|β| * K) ^ 2 / 2) * Real.exp ((k : ℝ) * (|β| * K)) *
        incidentGaussianRecoveryConstant β K ^ 2 :=
  pauliProductParentEvenComparisonConstant_eq β K k hk

example (β K : ℝ) (hK : 0 ≤ K) (k : ℕ) (hk : 1 ≤ k)
    (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4) :
    pauliProductParentEvenComparisonConstant β K k ≤
      1 + 2 * Real.exp 1 * (k : ℝ) ^ 3 * (|β| * K) ^ 2 := by
  simpa only [pauliProductHighTemperatureError] using
    pauliProductParentEvenComparisonConstant_le_highTemperature β K hK k hk hsmall

example (β K : ℝ) (hK : 0 ≤ K) (k : ℕ) (hk : 1 ≤ k)
    (hsmall : |β| * K * (k : ℝ) ^ 2 ≤ 1 / 4) :
    pauliProductParentEvenComparisonConstant β K k ≤ (11 / 8 : ℝ) ∧
      pauliProductEvenRelativeError β K k ≤ (3 / 8 : ℝ) :=
  ⟨pauliProductParentEvenComparisonConstant_le_eleven_eighths β K hK k hk hsmall,
    pauliProductEvenRelativeError_le_three_eighths β K hK k hk hsmall⟩

#print axioms physicalPauliProductDll_comparison_even
#print axioms physicalPauliProductDll_comparison_even_lower
#print axioms physicalPauliProductDll_deviation_even
#print axioms physicalPauliProductDllPositiveGap_comparison_even
#print axioms physicalPauliProductDllPositiveGap_deviation_even
#print axioms physicalPauliProductDll_energy_eq_of_zero_strength_or_length
#print axioms physicalPauliProductDllPositiveGap_eq_of_zero_strength_or_length
#print axioms physicalPauliProductCkg_comparison_even
#print axioms physicalPauliProductCkg_comparison_even_lower
#print axioms physicalPauliProductCkg_deviation_even
#print axioms physicalPauliProductCkgPositiveGap_comparison_even
#print axioms physicalPauliProductCkgPositiveGap_deviation_even
#print axioms physicalPauliProductCkg_energy_eq_of_zero_strength_or_length
#print axioms physicalPauliProductCkgPositiveGap_eq_of_zero_strength_or_length
#print axioms pauliProductParentEvenComparisonConstant_eq
#print axioms pauliProductParentEvenComparisonConstant_le_highTemperature
#print axioms pauliProductEvenRelativeError_le_three_eighths
