import QuantumAlgorithmResearch.GibbsParentHamiltonian.CommutingPauliNodupComparison
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-!
# Linear high-temperature window for site-distinct Pauli interactions

For each interaction, the input sites are pairwise distinct. The improved
incidence estimate gives relative error 2 exp(1) k² (beta K)². The condition
beta K k at most one quarter already yields the factors 5/8 and 11/8 for
both full source energies and actual attained positive gaps.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ} {ι : Type*} [Fintype ι]

theorem physicalPauliProductDll_deviation_highTemperature_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (hk1 : 1 ≤ k)
    (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
      physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      pauliProductNodupHighTemperatureError β K k * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have h0 : 0 ≤ physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := physicalDllPlainEnergy_nonneg (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  have h := physicalPauliProductDll_deviation_even_nodup hn hβ w J hH K hK0 k hk hpair hK hnodup X
  have he := pauliProductNodupEvenRelativeError_le_highTemperature β K hK0 k hk1 hsmall
  exact h.trans (mul_le_mul_of_nonneg_right he h0)

theorem physicalPauliProductDll_deviation_epsilon_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (hk1 : 1 ≤ k)
    (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    (ε : ℝ) (hε : pauliProductNodupHighTemperatureError β K k ≤ ε)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
      physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      ε * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have h0 : 0 ≤ physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := physicalDllPlainEnergy_nonneg (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  have h := physicalPauliProductDll_deviation_even_nodup hn hβ w J hH K hK0 k hk hpair hK hnodup X
  have he := pauliProductNodupEvenRelativeError_le_highTemperature β K hK0 k hk1 hsmall
  exact h.trans (mul_le_mul_of_nonneg_right (he.trans hε) h0)

theorem physicalPauliProductDll_comparison_five_eighths_eleven_eighths_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (hk1 : 1 ≤ k)
    (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (5 / 8 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤ (11 / 8 : ℝ) *
      physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have h0 : 0 ≤ physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := physicalDllPlainEnergy_nonneg (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  have h := physicalPauliProductDll_deviation_even_nodup hn hβ w J hH K hK0 k hk hpair hK hnodup X
  have he := pauliProductNodupEvenRelativeError_le_three_eighths β K hK0 k hk1 hsmall
  have hb := h.trans (mul_le_mul_of_nonneg_right he h0)
  have hl := (abs_le.mp hb).1
  have hu := (abs_le.mp hb).2
  exact ⟨by nlinarith, by nlinarith⟩

theorem physicalPauliProductDllPositiveGap_deviation_highTemperature_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (hk1 : 1 ≤ k)
    (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4) :
    |physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β -
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β| ≤
      pauliProductNodupHighTemperatureError β K k * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have h0 : 0 ≤ physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := (physicalLocalPauliDllPlainPositiveGap_pos_of_commuting hn (pauliProductHamiltonian w J) hH β
      (commute_pauliProductHamiltonian_conjugate w J hpair)).le
  have h := physicalPauliProductDllPositiveGap_deviation_even_nodup hn hβ w J hH K hK0 k hk hpair hK hnodup
  have he := pauliProductNodupEvenRelativeError_le_highTemperature β K hK0 k hk1 hsmall
  exact h.trans (mul_le_mul_of_nonneg_right he h0)

theorem physicalPauliProductDllPositiveGap_deviation_epsilon_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (hk1 : 1 ≤ k)
    (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    (ε : ℝ) (hε : pauliProductNodupHighTemperatureError β K k ≤ ε) :
    |physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β -
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β| ≤
      ε * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have h0 : 0 ≤ physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := (physicalLocalPauliDllPlainPositiveGap_pos_of_commuting hn (pauliProductHamiltonian w J) hH β
      (commute_pauliProductHamiltonian_conjugate w J hpair)).le
  have h := physicalPauliProductDllPositiveGap_deviation_even_nodup hn hβ w J hH K hK0 k hk hpair hK hnodup
  have he := pauliProductNodupEvenRelativeError_le_highTemperature β K hK0 k hk1 hsmall
  exact h.trans (mul_le_mul_of_nonneg_right (he.trans hε) h0)

theorem physicalPauliProductDllPositiveGap_comparison_five_eighths_eleven_eighths_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (hk1 : 1 ≤ k)
    (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4) :
    (5 / 8 : ℝ) * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤ (11 / 8 : ℝ) *
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have h0 : 0 ≤ physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := (physicalLocalPauliDllPlainPositiveGap_pos_of_commuting hn (pauliProductHamiltonian w J) hH β
      (commute_pauliProductHamiltonian_conjugate w J hpair)).le
  have h := physicalPauliProductDllPositiveGap_deviation_even_nodup hn hβ w J hH K hK0 k hk hpair hK hnodup
  have he := pauliProductNodupEvenRelativeError_le_three_eighths β K hK0 k hk1 hsmall
  have hb := h.trans (mul_le_mul_of_nonneg_right he h0)
  have hl := (abs_le.mp hb).1
  have hu := (abs_le.mp hb).2
  exact ⟨by nlinarith, by nlinarith⟩

theorem physicalPauliProductCkg_deviation_highTemperature_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (hk1 : 1 ≤ k)
    (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
      physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      pauliProductNodupHighTemperatureError β K k * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have h0 : 0 ≤ physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
    rw [physicalCkgPlainEnergy_eq_parentOp]
    exact physicalCkgPlainParentOp_nonneg (pauliProductHamiltonian w J) hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  have h := physicalPauliProductCkg_deviation_even_nodup hn hβ w J hH K hK0 k hk hpair hK hnodup X
  have he := pauliProductNodupEvenRelativeError_le_highTemperature β K hK0 k hk1 hsmall
  exact h.trans (mul_le_mul_of_nonneg_right he h0)

theorem physicalPauliProductCkg_deviation_epsilon_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (hk1 : 1 ≤ k)
    (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    (ε : ℝ) (hε : pauliProductNodupHighTemperatureError β K k ≤ ε)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
      physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      ε * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have h0 : 0 ≤ physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
    rw [physicalCkgPlainEnergy_eq_parentOp]
    exact physicalCkgPlainParentOp_nonneg (pauliProductHamiltonian w J) hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  have h := physicalPauliProductCkg_deviation_even_nodup hn hβ w J hH K hK0 k hk hpair hK hnodup X
  have he := pauliProductNodupEvenRelativeError_le_highTemperature β K hK0 k hk1 hsmall
  exact h.trans (mul_le_mul_of_nonneg_right (he.trans hε) h0)

theorem physicalPauliProductCkg_comparison_five_eighths_eleven_eighths_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (hk1 : 1 ≤ k)
    (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (5 / 8 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤ (11 / 8 : ℝ) *
      physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have h0 : 0 ≤ physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
    rw [physicalCkgPlainEnergy_eq_parentOp]
    exact physicalCkgPlainParentOp_nonneg (pauliProductHamiltonian w J) hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  have h := physicalPauliProductCkg_deviation_even_nodup hn hβ w J hH K hK0 k hk hpair hK hnodup X
  have he := pauliProductNodupEvenRelativeError_le_three_eighths β K hK0 k hk1 hsmall
  have hb := h.trans (mul_le_mul_of_nonneg_right he h0)
  have hl := (abs_le.mp hb).1
  have hu := (abs_le.mp hb).2
  exact ⟨by nlinarith, by nlinarith⟩

theorem physicalPauliProductCkgPositiveGap_deviation_highTemperature_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (hk1 : 1 ≤ k)
    (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4) :
    |physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β -
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β| ≤
      pauliProductNodupHighTemperatureError β K k * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have h0 : 0 ≤ physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := (physicalLocalPauliCkgPlainPositiveGap_pos hn (pauliProductHamiltonian w J) hH hβ).le
  have h := physicalPauliProductCkgPositiveGap_deviation_even_nodup hn hβ w J hH K hK0 k hk hpair hK hnodup
  have he := pauliProductNodupEvenRelativeError_le_highTemperature β K hK0 k hk1 hsmall
  exact h.trans (mul_le_mul_of_nonneg_right he h0)

theorem physicalPauliProductCkgPositiveGap_deviation_epsilon_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (hk1 : 1 ≤ k)
    (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4)
    (ε : ℝ) (hε : pauliProductNodupHighTemperatureError β K k ≤ ε) :
    |physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β -
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β| ≤
      ε * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have h0 : 0 ≤ physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := (physicalLocalPauliCkgPlainPositiveGap_pos hn (pauliProductHamiltonian w J) hH hβ).le
  have h := physicalPauliProductCkgPositiveGap_deviation_even_nodup hn hβ w J hH K hK0 k hk hpair hK hnodup
  have he := pauliProductNodupEvenRelativeError_le_highTemperature β K hK0 k hk1 hsmall
  exact h.trans (mul_le_mul_of_nonneg_right (he.trans hε) h0)

theorem physicalPauliProductCkgPositiveGap_comparison_five_eighths_eleven_eighths_nodup
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (hk1 : 1 ≤ k)
    (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4) :
    (5 / 8 : ℝ) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤ (11 / 8 : ℝ) *
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have h0 : 0 ≤ physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := (physicalLocalPauliCkgPlainPositiveGap_pos hn (pauliProductHamiltonian w J) hH hβ).le
  have h := physicalPauliProductCkgPositiveGap_deviation_even_nodup hn hβ w J hH K hK0 k hk hpair hK hnodup
  have he := pauliProductNodupEvenRelativeError_le_three_eighths β K hK0 k hk1 hsmall
  have hb := h.trans (mul_le_mul_of_nonneg_right he h0)
  have hl := (abs_le.mp hb).1
  have hu := (abs_le.mp hb).2
  exact ⟨by nlinarith, by nlinarith⟩

end QuantumAlgorithmResearch.GibbsParentHamiltonian
