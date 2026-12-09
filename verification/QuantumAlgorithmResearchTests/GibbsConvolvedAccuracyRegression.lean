import QuantumAlgorithmResearch.GibbsParentHamiltonian.ConvolvedDllNodeComparison
import QuantumAlgorithmResearchTests.GibbsEvenComparisonModelRegression
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


set_option backward.isDefEq.respectTransparency false

/-! The convolved atom is a DLL node, with the positive physical constant
multiplying the full sum. The full-space absolute quadrature input is retained. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open QuantumAlgorithmResearchTests.GibbsEvenComparisonModelRegression
open scoped BigOperators MatrixOrder ComplexOrder
namespace QuantumAlgorithmResearchTests.GibbsConvolvedAccuracyRegression

-- The original verified midpoint budgets, embedded as exact rationals.
private def b33 : ℚ := 1615933767395039203899568578988931459310166552695691896747013972305307234003991834660925647640137564733 / 25379968839775127271824239514443111789878503351003536744732344147472240559303633466616837353947350958080

example : (100/37:ℚ) * b33 ≤ 7/40 := by decide +kernel

private def b513 : ℚ := 19088534168465977187468030063670277581399570413994197786213949773408978487909135523879184177515659121 / 17765978187842589090276967660110178252914952345702475721312640903230568391512543426631786147763145670656

example : (100/37:ℚ) * b513 ≤ 1/340 := by decide +kernel

-- The old quarter target for the convolved rule is met already by 33 atoms.
example : (100/37:ℚ) * b33 < 1/4 := by decide +kernel

-- An honest cross-family threshold: the same-family conversion understates this budget.
example : (40/37:ℚ) * b33 < (100/37:ℚ) * b33 := by decide +kernel

-- No high-temperature assumption occurs in the overlap/actual-gap lower bound.
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (2/5 : ℝ)) * physicalLocalPauliDllDampedPositiveGap n H hH β ≤
      physicalLocalPauliCkgDampedPositiveGap n H hH β :=
  physicalLocalPauliDampedCrossFamilyGap_lower_two_fifths hn H hH hβ

-- Test the original interacting X0 X1 + Z0 at beta*k*K = 1/10.
-- The array parameters permit the certified 33-atom list; this example does
-- not claim to derive the missing integration premise from plain arithmetic.
example (q t : Fin 33 → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hquad : ∀ X, |Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllNodeEnergy (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1/40) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) q t X -
      physicalCkgDampedEnergy (pauliProductHamiltonian xz2W xz2J) xz2Pauli_hermitian
        (1/40) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X| ≤
      (b33 : ℝ) * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllPlainEnergy (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1/40) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X)) :
    (33/40 : ℝ) * physicalLocalPauliCkgDampedPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1/40) ≤
      physicalLocalPauliDllNodePositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1/40) (fun i => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * q i) t ∧
    physicalLocalPauliDllNodePositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1/40) (fun i => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * q i) t ≤
      (47/40 : ℝ) * physicalLocalPauliCkgDampedPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1/40) := by
  have hb : 0 ≤ b33 := by decide +kernel
  have hc : (100/37 : ℚ) * b33 ≤ 7/40 := by decide +kernel
  have hb' : 0 ≤ (b33 : ℝ) := by exact_mod_cast hb
  have hc' : (100/37 : ℝ) * (b33 : ℝ) ≤ 7/40 := by
    have hz : (((100/37 : ℚ) * b33 : ℚ) : ℝ) ≤ ((7/40 : ℚ) : ℝ) :=
      Rat.cast_le.mpr hc
    push_cast at hz
    exact hz
  have h := physicalPauliProductDllNodePositiveGap_compare_ckgDamped_oneTenth
    (n := 2) (by norm_num) xz2W xz2J xz2Pauli_hermitian
    (β := 1/40) (by norm_num) 2 (by norm_num) 2 (by norm_num)
    xz2_support_card_le xz2_strength_le (by norm_num) q t hq
    hb' hc' (by norm_num) hquad
  norm_num only [show (1:ℝ)-7/40=33/40 by norm_num,
    show (1:ℝ)+7/40=47/40 by norm_num] at h
  exact h

#print axioms sechGaussianConvolution_lower_iff_le_alpha
#print axioms sechConvAlpha_ge_two_fifths
#print axioms two_fifths_mul_physicalDllDampedEnergy_le_ckgDampedEnergy
#print axioms physicalLocalPauliDampedCrossFamilyGap_lower_two_fifths
#print axioms physicalPauliProductCkgDampedEnergy_ge_ckgC_plainDll_oneTenth
#print axioms physicalDllNodeEnergy_scale_weights
#print axioms physicalLocalPauliDllNodePositiveGap_compare_ckgDamped_of_relativeError
#print axioms physicalPauliProductDllNodePositiveGap_compare_ckgDamped_oneTenth

end QuantumAlgorithmResearchTests.GibbsConvolvedAccuracyRegression
