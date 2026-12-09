import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalVarianceClockSharp
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalThreeClockPeano
import QuantumAlgorithmResearchTests.GibbsEvenComparisonModelRegression
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Full noncommuting two-qubit example, at the closed temperature endpoint.
The zero-strength case has nonzero, equal, finite physical weights as well. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open QuantumAlgorithmResearchTests.GibbsEvenComparisonModelRegression
namespace QuantumAlgorithmResearchTests.GibbsVarianceClockRegression

theorem xzVarianceGapAtBoundary :
    let H := pauliProductHamiltonian xz2W xz2J
    let G := physicalLocalPauliCkgDampedPositiveGap 2 H xz2Pauli_hermitian (1/40)
    let Q := physicalLocalPauliDllNodePositiveGap 2 H xz2Pauli_hermitian (1/40)
      varianceDllWeight (varianceDllTime (1/40))
    (193/200)*G ≤ Q ∧ Q ≤ (207/200)*G := by
  have h := physicalPauliProduct_varianceDll_positiveGap_fourth_sharpBudget (by norm_num) xz2W xz2J
    xz2Pauli_hermitian (β:=1/40) (by norm_num) 2 (by norm_num) 2 (by norm_num)
    xz2_support_card_le xz2_strength_le (by norm_num)
  norm_num at h ⊢
  exact h

theorem zeroStrengthVarianceExact (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    let H := pauliProductHamiltonian xz2W (fun _ => 0)
    physicalDllNodeEnergy H xz2ZeroJ_hermitian (1/20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)
      varianceDllWeight (varianceDllTime (1/20)) X =
    physicalCkgDampedEnergy H xz2ZeroJ_hermitian (1/20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X := by
  have h := physicalPauliProduct_varianceDll_relative_fourth_sharpBudget (by norm_num) xz2W (fun _ => 0)
    xz2ZeroJ_hermitian (β:=1/20) (by norm_num) 0 (by norm_num) 2 (by norm_num)
    xz2_support_card_le xz2ZeroJ_strength_le (by norm_num) X
  simp only [mul_zero,zero_pow (by decide : 4≠0),zero_mul,abs_nonpos_iff,sub_eq_zero] at h
  exact h

theorem xzThreeNodeAtBoundary :
    let H := pauliProductHamiltonian xz2W xz2J
    let G := physicalLocalPauliCkgDampedPositiveGap 2 H xz2Pauli_hermitian (1/40)
    let Q := physicalLocalPauliDllNodePositiveGap 2 H xz2Pauli_hermitian (1/40)
      threeGaussDllWeights (threeGaussDllTimes (1/40))
    (995727/1000000)*G ≤ Q ∧ Q ≤ (1004273/1000000)*G := by
  have h := physicalPauliProduct_threeGauss_positiveGap_sixth_sharpBudget (by norm_num) xz2W xz2J
    xz2Pauli_hermitian (β:=1/40) (by norm_num) 2 (by norm_num) 2 (by norm_num)
    xz2_support_card_le xz2_strength_le (by norm_num)
  norm_num at h ⊢
  exact h

#print axioms xzVarianceGapAtBoundary
#print axioms zeroStrengthVarianceExact
end QuantumAlgorithmResearchTests.GibbsVarianceClockRegression
