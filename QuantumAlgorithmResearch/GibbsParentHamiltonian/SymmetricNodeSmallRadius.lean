import QuantumAlgorithmResearch.GibbsParentHamiltonian.SymmetricCkgNodeSpectrum
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SymmetricNodeRadiusScalars
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingEvenComparison
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-!
# Explicit relative accuracy of small symmetric CKG time rules

The original support-local, noncommuting model at |beta|*k*K <= 1/5 supplies
all local multiplier, filtered coercivity and time assumptions internally.
Only positive pair masses constrain their offsets. The sufficient radius
7*kappa*|offset| <= sqrt epsilon, for 0 <= epsilon <= 1, makes the actual
paired complete source epsilon-relative to the PLAIN parent. Its actual
minimum positive gap is between delta_plain and (1+epsilon)*delta_plain.
A common time center is removed by spectral translation, not by asserting
an unshifted Loewner comparison. This is not a quadrature theorem about the
continuous sech target and does not remove the CKG Gaussian parent frame.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ} {ι ξ : Type*} [Fintype ι] [Fintype ξ]

/-- An explicit epsilon-radius for the full original paired source, all complex inputs. -/
theorem physicalPauliProductCkgSymmetricNodeEnergy_abs_sub_le_epsilon_oneFifth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ))
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (u offsets : ξ → ℝ) (hu : ∀ i, 0 ≤ u i) (hmass : ∑ i, u i = 1)
    (hradius : ∀ i, 0 < u i →
      7 * noncommutingPauliSharpRate β K k * |offsets i| ≤ Real.sqrt ε)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalCkgNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        (symmetricTimeWeights u) (symmetricTimeNodes offsets) X -
      physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      ε * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  obtain ⟨hrad, heta, _⟩ := noncommutingEven_oneFifth_sideConditions hβ K hK0 k hsmall
  have h := physicalPauliProductCkgSymmetricNodeEnergy_abs_sub_le hn w J hH β K hK0 k hk1
    hk hK hrad heta u offsets hu hmass X
  have he := sum_noncommutingEvenTimeError_le_epsilon_oneFifth β K hK0 k hsmall
    ε hε0 hε1 u offsets hu hmass hradius
  exact h.trans (mul_le_mul_of_nonneg_right he
    (physicalCkgPlainEnergy_nonneg (pauliProductHamiltonian w J) hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X))

/-- Both form directions relative to the plain reference, not the continuous target. -/
theorem physicalPauliProductCkgSymmetricNodeEnergy_two_sided_epsilon_oneFifth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ))
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (u offsets : ξ → ℝ) (hu : ∀ i, 0 ≤ u i) (hmass : ∑ i, u i = 1)
    (hradius : ∀ i, 0 < u i →
      7 * noncommutingPauliSharpRate β K k * |offsets i| ≤ Real.sqrt ε)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 - ε) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      physicalCkgNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        (symmetricTimeWeights u) (symmetricTimeNodes offsets) X ∧
      physicalCkgNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        (symmetricTimeWeights u) (symmetricTimeNodes offsets) X ≤
      (1 + ε) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  energy_two_sided_of_abs_sub
    (physicalPauliProductCkgSymmetricNodeEnergy_abs_sub_le_epsilon_oneFifth
      hn w J hH hβ K hK0 k hk1 hk hK hsmall ε hε0 hε1 u offsets hu hmass hradius X)

/-- Explicit full actual spectrum enclosure for arbitrary time center c. -/
theorem physicalPauliProductCkgSymmetricNodePositiveGap_epsilon_oneFifth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ))
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (u offsets : ξ → ℝ) (hu : ∀ i, 0 ≤ u i) (hmass : ∑ i, u i = 1)
    (hradius : ∀ i, 0 < u i →
      7 * noncommutingPauliSharpRate β K k * |offsets i| ≤ Real.sqrt ε)
    (c : ℝ) :
    0 < physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
          (symmetricTimeWeights u) (fun p => c + symmetricTimeNodes offsets p) ∧
      physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
          (symmetricTimeWeights u) (fun p => c + symmetricTimeNodes offsets p) ≤
        (1 + ε) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  obtain ⟨hrad, heta, _⟩ := noncommutingEven_oneFifth_sideConditions hβ K hK0 k hsmall
  have h := physicalPauliProductCkgSymmetricNodePositiveGap_two_sided_centered
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta u offsets hu hmass c
  have he := sum_noncommutingEvenTimeError_le_epsilon_oneFifth β K hK0 k hsmall
    ε hε0 hε1 u offsets hu hmass hradius
  have hp := physicalLocalPauliCkgPlainPositiveGap_pos hn (pauliProductHamiltonian w J) hH hβ
  exact ⟨hp, h.1, h.2.trans (mul_le_mul_of_nonneg_right (by linarith) hp.le)⟩

end QuantumAlgorithmResearch.GibbsParentHamiltonian
