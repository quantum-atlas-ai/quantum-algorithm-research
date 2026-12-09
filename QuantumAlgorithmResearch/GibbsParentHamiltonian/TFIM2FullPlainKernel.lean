module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpaceKernelOrder
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpaceSechSchur
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2FullDifferenceKernel
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly

@[expose] public section

/-! # The complete physical plain parent has exactly the Gibbs kernel

The damped parent is positive by its actual normalized Schur representation.
Thus a zero vector of the plain parent is a zero vector of the positive
comparison matrix, whose exact complete kernel was established previously.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

/-- Exact kernel of the actual complete plain CKG parent for the positive
two-site TFIM family, on arbitrary complex matrix-unit coordinates. -/
theorem tfim2FullPlainMatrix_kernel (J h β : ℝ)
    (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β) (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4 → ℂ) :
    tfim2FullPlainMatrix J h β *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c • tfim2FullGibbsVector J h β := by
  constructor
  · intro hz
    have hd := fullDifference_kernel_of_plain_kernel
      (tfim2FullPlainMatrix J h β) (tfim2FullDampedMatrix J h β) (3 / 2 : ℂ)
      (tfim2FullDampedMatrix_posSemidef J h hβ)
      (tfim2FullDifferenceMatrix_posSemidef J h β hJ hh hβ) z hz
    exact (tfim2FullDifferenceMatrix_kernel J h β hJ hh hβ z).mp hd
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, (tfim2FullMatrices_gibbs J h β).2.1, smul_zero]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
