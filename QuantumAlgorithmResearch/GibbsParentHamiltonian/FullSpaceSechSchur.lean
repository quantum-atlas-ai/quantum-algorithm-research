module

public import Qatlib.Foundations.SpectralForms.CauchyKernel.FullSpaceCauchy
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpaceComparison
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpacePositivity
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceSechSchur

@[expose] public section

/-! # The actual sech damping is a positive unital Schur map

The normalized sech kernel is a positive diagonal rescaling of a finite
Cauchy kernel. This proves positivity for repeated frequency labels and
all complex vectors. The exact source frequency-damping identity then
identifies the actual full damped parent with this positive map.

This is a finite Schur-kernel argument. It does not assert a formalized
Fourier integral or identify an auxiliary integral as physical time.
-/

open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.PureStateMath

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

variable {κ : Type*} [Fintype κ]

variable {D : ℕ} {ι : Type*} [Fintype ι]

/-- The actual complete TFIM damped matrix is the same positive Schur image. -/
theorem tfim2FullDampedMatrix_eq_sechSchur (J h β : ℝ) :
    tfim2FullDampedMatrix J h β =
      Qatlib.Concepts.GibbsSource.SourceForms.fullSechSchur β (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h)) (tfim2FullPlainMatrix J h β) := by
  ext p q
  rw [tfim2FullDampedMatrix_entry, tfim2Full_damping]
  rfl

/-- Positivity of the actual full complex sixteen-dimensional damped parent.
It is obtained from the actual source identity, never assumed. -/
theorem tfim2FullDampedMatrix_posSemidef (J h : ℝ) {β : ℝ} (hβ : 0 < β) :
    (tfim2FullDampedMatrix J h β).PosSemidef := by
  rw [tfim2FullDampedMatrix_eq_sechSchur]
  exact Qatlib.Concepts.GibbsSource.SourceForms.fullSechSchur_posSemidef β (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h))
    (tfim2FullPlainMatrix_posSemidef J h hβ)

end QuantumAlgorithmResearch.GibbsParentHamiltonian
