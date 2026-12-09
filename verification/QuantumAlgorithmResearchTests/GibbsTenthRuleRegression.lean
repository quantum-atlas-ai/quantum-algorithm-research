import QuantumAlgorithmResearchTests.GibbsEvenComparisonModelRegression
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PublishedSechRuleSpectrum
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechGaussianOverlap
import QuantumAlgorithmResearch.GibbsParentHamiltonian.MatrixExponentialBridge
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Actual interacting-model boundary and an exact zero-Hamiltonian regression
for the signed physical nodes of the published rules. No quadrature, spectral
gap or coercivity hypothesis is supplied to any model consumer. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open QuantumAlgorithmResearchTests.GibbsEvenComparisonModelRegression
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsTenthRuleRegression

theorem xz2_oneTenth_boundary : |(1 / 40 : ℝ)| * 2 * 2 = 1 / 10 := by norm_num

theorem xz2_nearby_temperature :
    (1 / 40 : ℝ) < 1 / 39 ∧
    ¬ (|(1 / 39 : ℝ)| * 2 * 2 ≤ 1 / 10) ∧
    |(1 / 39 : ℝ)| * 2 * 2 ≤ 1 / 5 := by norm_num

theorem xz2_dll_energy (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    let p := physicalDllPlainEnergy (pauliProductHamiltonian xz2W xz2J)
      xz2Pauli_hermitian (1 / 40) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X
    let d := physicalDllDampedEnergy (pauliProductHamiltonian xz2W xz2J)
      xz2Pauli_hermitian (1 / 40) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X
    (37 / 40 : ℝ) * p ≤ d ∧ d ≤ (43 / 40 : ℝ) * p :=
  physicalPauliProductDllDampedEnergy_two_sided_noncommuting_even_oneTenth
    (by norm_num) xz2W xz2J xz2Pauli_hermitian (by norm_num) 2 (by norm_num) 2
    (by norm_num) xz2_support_card_le xz2_strength_le xz2_oneTenth_boundary.le X

theorem xz2_ckg_energy (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    let p := physicalCkgPlainEnergy (pauliProductHamiltonian xz2W xz2J)
      xz2Pauli_hermitian (1 / 40) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X
    let d := physicalCkgDampedEnergy (pauliProductHamiltonian xz2W xz2J)
      xz2Pauli_hermitian (1 / 40) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X
    (37 / 40 : ℝ) * p ≤ d ∧ d ≤ (43 / 40 : ℝ) * p :=
  physicalPauliProductCkgDampedEnergy_two_sided_noncommuting_even_oneTenth
    (by norm_num) xz2W xz2J xz2Pauli_hermitian (by norm_num) 2 (by norm_num) 2
    (by norm_num) xz2_support_card_le xz2_strength_le xz2_oneTenth_boundary.le X

theorem xz2_dll_gap :
    let p := physicalLocalPauliDllPlainPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
      xz2Pauli_hermitian (1 / 40)
    let d := physicalLocalPauliDllDampedPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
      xz2Pauli_hermitian (1 / 40)
    0 < p ∧ p ≤ d ∧ d ≤ (43 / 40 : ℝ) * p ∧ |d - p| ≤ (3 / 40 : ℝ) * p :=
  physicalPauliProductDllPositiveGap_comparison_noncommuting_even_oneTenth
    (by norm_num) xz2W xz2J xz2Pauli_hermitian (by norm_num) 2 (by norm_num) 2
    (by norm_num) xz2_support_card_le xz2_strength_le xz2_oneTenth_boundary.le

theorem xz2_ckg_gap :
    let p := physicalLocalPauliCkgPlainPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
      xz2Pauli_hermitian (1 / 40)
    let d := physicalLocalPauliCkgDampedPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
      xz2Pauli_hermitian (1 / 40)
    0 < p ∧ p ≤ d ∧ d ≤ (43 / 40 : ℝ) * p ∧ |d - p| ≤ (3 / 40 : ℝ) * p :=
  physicalPauliProductCkgPositiveGap_comparison_noncommuting_even_oneTenth
    (by norm_num) xz2W xz2J xz2Pauli_hermitian (by norm_num) 2 (by norm_num) 2
    (by norm_num) xz2_support_card_le xz2_strength_le xz2_oneTenth_boundary.le

/-- Cross-family gap comparison remains applicable just *outside* the tenth window. -/
theorem xz2_overlap_outside :
    (2 / 5 : ℝ) ≤ sechConvAlpha (1 / 39) ∧
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (2 / 5 : ℝ)) * physicalLocalPauliDllDampedPositiveGap 2
        (pauliProductHamiltonian xz2W xz2J) xz2Pauli_hermitian (1 / 39) ≤
      physicalLocalPauliCkgDampedPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1 / 39) :=
  ⟨sechConvAlpha_ge_two_fifths (by norm_num),
    physicalLocalPauliDampedCrossFamilyGap_lower_two_fifths (by norm_num)
      (pauliProductHamiltonian xz2W xz2J) xz2Pauli_hermitian (by norm_num)⟩

theorem nine_rule_parameters :
    (∀ j, 0 < PublishedSechRule.nine.data.weight j) ∧
    (∑ j, PublishedSechRule.nine.data.weight j) = 1 ∧
    (40 / 37 : ℚ) * PublishedSechRule.nine.data.budget ≤ 1 / 7 :=
  ⟨PublishedSechRule.nine.weight_pos, PublishedSechRule.nine.mass_real,
    PublishedSechRule.nine.budget_parameters.2.2.2⟩

private theorem zero_hamiltonian_flow {D : ℕ} (H : Operator D) (hH : H.IsHermitian)
    (hzero : H = 0) (t : ℝ) (X : Operator D) :
    physicalRealTimeEvolution H hH t X = X := by
  subst H
  rw [physicalRealTimeEvolution_eq_matrixExp_conj]
  simp

/-- At H = 0 every signed physical time of every published rule gives the plain DLL form. -/
theorem zero_hamiltonian_dll_rule_eq_plain {D : ℕ} [NeZero D] {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (hzero : H = 0) (β : ℝ)
    (A : P → Operator D) (X : Operator D) (r : PublishedSechRule) :
    physicalDllNodeEnergy H hH β A r.data.weight (r.data.physicalTime β) X =
      physicalDllPlainEnergy H hH β A X := by
  unfold physicalDllNodeEnergy
  simp_rw [physicalDllTimePlainEnergy_eq_evolved, zero_hamiltonian_flow H hH hzero]
  rw [← Finset.sum_mul, r.mass_real, one_mul]

/-- On the concrete two-site zero-coupling model the finite DLL rule equals
the exact damped parent in every quadratic form, with no remainder premise. -/
theorem xz2_zero_rule_exact (r : PublishedSechRule) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    physicalDllNodeEnergy (pauliProductHamiltonian xz2W (fun _ => (0 : ℝ)))
        xz2ZeroJ_hermitian (1 / 20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)
        r.data.weight (r.data.physicalTime (1 / 20)) X =
      physicalDllDampedEnergy (pauliProductHamiltonian xz2W (fun _ => (0 : ℝ)))
        xz2ZeroJ_hermitian (1 / 20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X :=
  (zero_hamiltonian_dll_rule_eq_plain _ xz2ZeroJ_hermitian xz2ZeroJ_hamiltonian_eq_zero
    (1 / 20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X r).trans (model_xz2_zeroStrength_dll_energy_eq X).symm

/-- Actual node and damped minimum-positive gaps coincide for the full nine-node
rule in the zero-coupling model. The relative gap theorem is applied at zero
error, discharged by the exact physical identity above. -/
theorem xz2_zero_nine_exact_gap :
    physicalLocalPauliDllNodePositiveGap 2 (pauliProductHamiltonian xz2W (fun _ => (0 : ℝ)))
      xz2ZeroJ_hermitian (1 / 20) PublishedSechRule.nine.data.weight
        (PublishedSechRule.nine.data.physicalTime (1 / 20)) =
    physicalLocalPauliDllDampedPositiveGap 2 (pauliProductHamiltonian xz2W (fun _ => (0 : ℝ)))
      xz2ZeroJ_hermitian (1 / 20) := by
  have h := physicalLocalPauliDllNodePositiveGap_compare_damped_of_relativeError
    (n := 2) (by norm_num) _ xz2ZeroJ_hermitian (β := 1 / 20) (by norm_num)
    PublishedSechRule.nine.data.weight (PublishedSechRule.nine.data.physicalTime (1 / 20))
    (fun i => (PublishedSechRule.nine.weight_pos i).le)
    (η := 0) (by norm_num) (by norm_num)
    (fun X => by rw [xz2_zero_rule_exact .nine X]; simp)
  simp only [sub_zero, add_zero, one_mul] at h
  exact le_antisymm h.2 h.1

#print axioms xz2_oneTenth_boundary
#print axioms xz2_nearby_temperature
#print axioms xz2_dll_energy
#print axioms xz2_ckg_energy
#print axioms xz2_dll_gap
#print axioms xz2_ckg_gap
#print axioms xz2_overlap_outside
#print axioms nine_rule_parameters
#print axioms zero_hamiltonian_dll_rule_eq_plain
#print axioms xz2_zero_rule_exact
#print axioms xz2_zero_nine_exact_gap

end QuantumAlgorithmResearchTests.GibbsTenthRuleRegression
