import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingEvenComparison
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingTenthScalars
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-!
# DLL and CKG energy and gap comparison at one tenth

On the closed window `|β| * k * K ≤ 1 / 10`, a relative error of at most
`3 / 40` bounds the damped energy between `37 / 40` and `43 / 40` times
the plain energy. The same upper factor controls each actual minimum positive
gap, whose lower bound by the plain gap comes from the original spectral
comparison. Each family compares the two parents at the same Hamiltonian.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open MeasureTheory Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.Elementwise

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ} {ι : Type*} [Fintype ι]

private theorem tenth_energy_sandwich {d p : ℝ} (h : |d - p| ≤ (3 / 40 : ℝ) * p) :
    (37 / 40 : ℝ) * p ≤ d ∧ d ≤ (43 / 40 : ℝ) * p := by
  have hlo : (1 : ℝ) - 3 / 40 = 37 / 40 := by norm_num
  have hup : (1 : ℝ) + 3 / 40 = 43 / 40 := by norm_num
  simpa only [hlo, hup] using energy_two_sided_of_abs_sub h

private theorem tenth_gap_chain {p d δ : ℝ} (hδ : δ ≤ 3 / 40)
    (h : 0 < p ∧ p ≤ d ∧ d ≤ (1 + δ) * p ∧ |d - p| ≤ δ * p) :
    0 < p ∧ p ≤ d ∧ d ≤ (43 / 40 : ℝ) * p ∧ |d - p| ≤ (3 / 40 : ℝ) * p := by
  obtain ⟨hp, hpd, hup, habs⟩ := h
  have hc : 1 + δ ≤ 43 / 40 := by linarith only [hδ]
  exact ⟨hp, hpd, hup.trans (mul_le_mul_of_nonneg_right hc hp.le),
    habs.trans (mul_le_mul_of_nonneg_right hδ hp.le)⟩

/-- Complete DLL energy deviation at one tenth, relative to the plain energy. -/
theorem physicalPauliProductDllDampedEnergy_abs_sub_le_noncommuting_even_oneTenth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 10 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      (3 / 40 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  obtain ⟨hrad, heta, hstrip⟩ := noncommutingEven_oneFifth_sideConditions
    hβ K hK0 k (hsmall.trans (by norm_num))
  have hδ := noncommutingEvenSourceError_le_three_fortieths_oneTenth β K hK0 k hsmall
  have hE := physicalDllPlainEnergy_nonneg (pauliProductHamiltonian w J) hH β
    (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  exact (physicalPauliProductDllDampedEnergy_abs_sub_le_noncommuting_evenTime
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta hstrip X).trans
      (mul_le_mul_of_nonneg_right hδ hE)

/-- Explicit two-sided energy comparison for the complete original DLL family. -/
theorem physicalPauliProductDllDampedEnergy_two_sided_noncommuting_even_oneTenth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 10 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (37 / 40 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        (43 / 40 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  exact tenth_energy_sandwich
    (physicalPauliProductDllDampedEnergy_abs_sub_le_noncommuting_even_oneTenth
      hn w J hH hβ K hK0 k hk1 hk hK hsmall X)

/-- Actual DLL minimum positive gaps at one tenth, including the absolute deviation. -/
theorem physicalPauliProductDllPositiveGap_comparison_noncommuting_even_oneTenth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 10 : ℝ)) :
    0 < physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (43 / 40 : ℝ) * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      |physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β -
          physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β| ≤
        (3 / 40 : ℝ) * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  obtain ⟨hrad, heta, hstrip⟩ := noncommutingEven_oneFifth_sideConditions
    hβ K hK0 k (hsmall.trans (by norm_num))
  have hδ := noncommutingEvenSourceError_le_three_fortieths_oneTenth β K hK0 k hsmall
  exact tenth_gap_chain hδ
    (physicalPauliProductDllPositiveGap_comparison_noncommuting_evenTime
      hn w J hH hβ K hK0 k hk1 hk hK hrad heta hstrip)

/-- Complete CKG energy deviation at one tenth, relative to the plain energy. -/
theorem physicalPauliProductCkgDampedEnergy_abs_sub_le_noncommuting_even_oneTenth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 10 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      (3 / 40 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  obtain ⟨hrad, heta, hstrip⟩ := noncommutingEven_oneFifth_sideConditions
    hβ K hK0 k (hsmall.trans (by norm_num))
  have hδ := noncommutingEvenSourceError_le_three_fortieths_oneTenth β K hK0 k hsmall
  have hE := physicalCkgPlainEnergy_nonneg (pauliProductHamiltonian w J) hH hβ
    (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  exact (physicalPauliProductCkgDampedEnergy_abs_sub_le_noncommuting_evenTime
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta hstrip X).trans
      (mul_le_mul_of_nonneg_right hδ hE)

/-- Explicit two-sided energy comparison for the complete original CKG family. -/
theorem physicalPauliProductCkgDampedEnergy_two_sided_noncommuting_even_oneTenth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 10 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (37 / 40 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        (43 / 40 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  exact tenth_energy_sandwich
    (physicalPauliProductCkgDampedEnergy_abs_sub_le_noncommuting_even_oneTenth
      hn w J hH hβ K hK0 k hk1 hk hK hsmall X)

/-- Actual CKG minimum positive gaps at one tenth, including the absolute deviation. -/
theorem physicalPauliProductCkgPositiveGap_comparison_noncommuting_even_oneTenth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 10 : ℝ)) :
    0 < physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (43 / 40 : ℝ) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      |physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β -
          physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β| ≤
        (3 / 40 : ℝ) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  obtain ⟨hrad, heta, hstrip⟩ := noncommutingEven_oneFifth_sideConditions
    hβ K hK0 k (hsmall.trans (by norm_num))
  have hδ := noncommutingEvenSourceError_le_three_fortieths_oneTenth β K hK0 k hsmall
  exact tenth_gap_chain hδ
    (physicalPauliProductCkgPositiveGap_comparison_noncommuting_evenTime
      hn w J hH hβ K hK0 k hk1 hk hK hrad heta hstrip)

end QuantumAlgorithmResearch.GibbsParentHamiltonian
