import QuantumAlgorithmResearch.GibbsParentHamiltonian.SingleAtomTolerance
import QuantumAlgorithmResearchTests.GibbsEvenComparisonModelRegression
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Concrete consumers keep the normalized source, the Gaussian DLL proposal, the
scale, the node type, and the target gap fixed. No external quadrature premise. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open QuantumAlgorithmResearchTests.GibbsEvenComparisonModelRegression
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsSingleDllAtomRegression

-- At the window boundary the literal Unit node reaches quarter accuracy on all inputs.
example (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    |physicalDllNodeEnergy (pauliProductHamiltonian xz2W xz2J) xz2Pauli_hermitian (1/40)
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) (fun _ : Unit => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) (fun _ => 0) X -
      physicalCkgDampedEnergy (pauliProductHamiltonian xz2W xz2J) xz2Pauli_hermitian
        (1/40) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X| ≤
      (1/4:ℝ) * physicalCkgDampedEnergy (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1/40) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X := by
  rw [physicalDllNodeEnergy_oneAtom_zero]
  exact physicalPauliProduct_singleDllAtom_relative_quarter
    (n := 2) (by norm_num) xz2W xz2J xz2Pauli_hermitian (β := 1/40)
    (by norm_num) 2 (by norm_num) 2 (by norm_num) xz2_support_card_le xz2_strength_le
    (by norm_num) X

-- Halving beta in the same noncommuting model certifies 1/16 for the actual spectrum.
example :
    (15/16:ℝ) * physicalLocalPauliCkgDampedPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1/80) ≤
      physicalLocalPauliDllNodePositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1/80) (fun _ : Unit => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) (fun _ => 0) ∧
    physicalLocalPauliDllNodePositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1/80) (fun _ : Unit => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) (fun _ => 0) ≤
      (17/16:ℝ) * physicalLocalPauliCkgDampedPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1/80) := by
  have h := physicalPauliProduct_singleDllAtom_gap_xsq
    (n := 2) (by norm_num) xz2W xz2J xz2Pauli_hermitian (β := 1/80)
    (by norm_num) 2 (by norm_num) 2 (by norm_num) xz2_support_card_le xz2_strength_le
    (by norm_num)
  norm_num at h ⊢
  exact h

-- The strongest endpoint is one-sided on the actual spectrum. The two-qubit
-- witness elsewhere demonstrates why the corresponding form order is false.
example :
    (320/387:ℝ) * physicalLocalPauliCkgDampedPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1/40) ≤
      physicalLocalPauliDllNodePositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1/40) (fun _ : Unit => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) (fun _ => 0) ∧
    physicalLocalPauliDllNodePositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1/40) (fun _ : Unit => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) (fun _ => 0) ≤
      physicalLocalPauliCkgDampedPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1/40) :=
  physicalPauliProduct_singleDllAtom_gap_bracket (n := 2) (by norm_num) xz2W xz2J
    xz2Pauli_hermitian (β := 1/40) (by norm_num) 2 (by norm_num) 2 (by norm_num)
    xz2_support_card_le xz2_strength_le (by norm_num)

#print axioms physicalPauliProduct_singleDllAtom_kernel_oneTenth
#print axioms physicalPauliProduct_singleDllAtom_gap_bracket
#print axioms physicalPauliProduct_singleDllAtom_relative_quarter
#print axioms physicalPauliProduct_singleDllAtom_relative_xsq
#print axioms physicalPauliProduct_singleDllAtom_gap_xsq
end QuantumAlgorithmResearchTests.GibbsSingleDllAtomRegression
