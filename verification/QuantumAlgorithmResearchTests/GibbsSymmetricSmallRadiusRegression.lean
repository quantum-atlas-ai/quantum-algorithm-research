import QuantumAlgorithmResearch.GibbsParentHamiltonian.SymmetricNodeSmallRadius
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Full-source and actual-spectrum consumers. Symmetry is on the node labels;
zero-weight labels need no radius restriction. All inputs are complex matrices.
The relative reference is plain, not the continuous sech target. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsSymmetricSmallRadiusRegression

variable {n : ℕ} {ι ξ : Type*} [Fintype ι] [Fintype ξ]
variable (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
variable (hH : (pauliProductHamiltonian w J).IsHermitian)
variable {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
variable (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
variable (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
variable (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ))
variable (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
variable (u offsets : ξ → ℝ) (hu : ∀ i, 0 ≤ u i) (hmass : ∑ i, u i = 1)
variable (hradius : ∀ i, 0 < u i →
  7 * noncommutingPauliSharpRate β K k * |offsets i| ≤ Real.sqrt ε)

example (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalCkgNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        (symmetricTimeWeights u) (symmetricTimeNodes offsets) X -
      physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      ε * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductCkgSymmetricNodeEnergy_abs_sub_le_epsilon_oneFifth
    hn w J hH hβ K hK0 k hk1 hk hK hsmall ε hε0 hε1 u offsets hu hmass hradius X

example (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 - ε) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      physicalCkgNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        (symmetricTimeWeights u) (symmetricTimeNodes offsets) X ∧
      physicalCkgNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        (symmetricTimeWeights u) (symmetricTimeNodes offsets) X ≤
      (1 + ε) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductCkgSymmetricNodeEnergy_two_sided_epsilon_oneFifth
    hn w J hH hβ K hK0 k hk1 hk hK hsmall ε hε0 hε1 u offsets hu hmass hradius X

example (c : ℝ) :
    0 < physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
          (symmetricTimeWeights u) (fun p => c + symmetricTimeNodes offsets p) ∧
      physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
          (symmetricTimeWeights u) (fun p => c + symmetricTimeNodes offsets p) ≤
        (1 + ε) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β :=
  physicalPauliProductCkgSymmetricNodePositiveGap_epsilon_oneFifth
    hn w J hH hβ K hK0 k hk1 hk hK hsmall ε hε0 hε1 u offsets hu hmass hradius c

example (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalCkgNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        (symmetricTimeWeights u) (symmetricTimeNodes offsets) X -
      physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      (∑ i, u i * noncommutingEvenTimeError β (noncommutingPauliSharpRate β K k) (offsets i)) *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductCkgSymmetricNodeEnergy_abs_sub_le
    hn w J hH β K hK0 k hk1 hk hK hrad heta u offsets hu hmass X

example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hHerm : H.IsHermitian) (c : ℝ) :
    physicalLocalPauliCkgNodePositiveGap n H hHerm β (symmetricTimeWeights u)
        (fun p => c + symmetricTimeNodes offsets p) =
      physicalLocalPauliCkgNodePositiveGap n H hHerm β (symmetricTimeWeights u)
        (symmetricTimeNodes offsets) :=
  physicalCkgSymmetricNodePositiveGap_center_eq hn H hHerm hβ u offsets hu hmass c

example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hHerm : H.IsHermitian) (c : ℝ) :
    physicalLocalPauliCkgNodePositiveGap n H hHerm β (symmetricTimeWeights u)
        (fun p => c + symmetricTimeNodes (fun _ => 0) p) =
      physicalLocalPauliCkgPlainPositiveGap n H hHerm β :=
  physicalCkgSymmetricNodePositiveGap_zero_offsets hn H hHerm hβ u hu hmass c

private noncomputable def masses (i : Fin 3) : ℝ :=
  if i = 0 then 1 / 3 else if i = 1 then 2 / 3 else 0
private def zeroSupportOffsets (far : ℝ) (i : Fin 3) : ℝ := if i = 2 then far else 0

/-- An arbitrary distant zero-mass pair does not spoil exact plain equality. -/
example (far : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        (symmetricTimeWeights masses) (symmetricTimeNodes (zeroSupportOffsets far)) X =
      physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have h := physicalPauliProductCkgSymmetricNodeEnergy_abs_sub_le_epsilon_oneFifth
    hn w J hH hβ K hK0 k hk1 hk hK hsmall 0 (by norm_num) (by norm_num)
    masses (zeroSupportOffsets far)
    (by intro i; fin_cases i <;> norm_num [masses])
    (by simp [masses, Fin.sum_univ_three]; norm_num)
    (by intro i hi; fin_cases i <;> simp_all [masses, zeroSupportOffsets]) X
  simpa only [zero_mul, abs_nonpos_iff, sub_eq_zero] using h

#print axioms physicalCkgTimePlainEnergy_even_deviation_of_dll
#print axioms physicalCkgTimePlainEnergy_even_deviation_noncommuting
#print axioms physicalPauliProductCkgSymmetricNodeEnergy_abs_sub_le
#print axioms physicalPauliProductCkgSymmetricNodePositiveGap_two_sided
#print axioms physicalPauliProductCkgSymmetricNodePositiveGap_two_sided_centered
#print axioms physicalCkgSymmetricNodePositiveGap_zero_offsets
#print axioms physicalPauliProductCkgSymmetricNodeEnergy_abs_sub_le_epsilon_oneFifth
#print axioms physicalPauliProductCkgSymmetricNodePositiveGap_epsilon_oneFifth

end QuantumAlgorithmResearchTests.GibbsSymmetricSmallRadiusRegression
