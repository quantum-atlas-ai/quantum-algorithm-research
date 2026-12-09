module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2FullParent
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceComparison
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGibbs

@[expose] public section

/-! # Frequency damping and the actual complete comparison matrix

The support of each physical factor determines the frequency of every
nonzero Gram entry. This gives an exact entrywise damping identity on the
complete operator space, including repeated transition frequencies. The
generic identity uses column frequency minus row frequency; the TFIM sech
consumer uses evenness to write the opposite convention.

The difference matrix below is the actual `(3/2) H0 - Hg`. Its entry formula,
Gibbs null vector and sector support do not themselves assert positivity.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

variable {D : ℕ} {ι : Type*} [Fintype ι]

/-- The actual full damped TFIM matrix is a sech multiplier of the actual
plain matrix, entry by entry on all sixteen coordinates. -/
theorem tfim2FullDampedMatrix_entry (J h β : ℝ) (p q : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) :
    tfim2FullDampedMatrix J h β p q =
      ((2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) p
        - Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) q) : ℝ) : ℂ)
        * tfim2FullPlainMatrix J h β p q := by
  change Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix (tfim2FullLam J h) β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω)
    (tfim2FullProposal J h) p q = _
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_kernel_entry]
  have hneg : Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) q - Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) p =
      -(Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) p - Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) q) := by ring
  rw [hneg, Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_neg]
  rfl

/-- The exact comparison kernel in the same physical Gram assembly. -/
noncomputable def tfim2FullDifferenceKernel (β ω : ℝ) : ℝ :=
  3 / 2 - 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω

/-- The actual complete comparison matrix, without a positivity assumption. -/
noncomputable def tfim2FullDifferenceMatrix (J h β : ℝ) :
    Matrix (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) ℂ :=
  (3 / 2 : ℂ) • tfim2FullPlainMatrix J h β - tfim2FullDampedMatrix J h β

theorem tfim2FullDifferenceMatrix_eq_fullMatrix (J h β : ℝ) :
    tfim2FullDifferenceMatrix J h β =
      tfim2FullMatrix J h β (tfim2FullDifferenceKernel β) := by
  have hk : (fun ω : ℝ => (3 / 2 : ℝ) * (1 : ℝ) - 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) =
      tfim2FullDifferenceKernel β := by
    funext ω
    simp only [tfim2FullDifferenceKernel, mul_one]
  have hlin := Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_kernel_linear (tfim2FullLam J h) β (3 / 2)
    (fun _ => 1) (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) (tfim2FullProposal J h)
  rw [hk] at hlin
  simpa only [tfim2FullDifferenceMatrix, tfim2FullPlainMatrix, tfim2FullDampedMatrix,
    tfim2FullMatrix, Complex.ofReal_div, Complex.ofReal_ofNat] using hlin.symm

/-- Exact comparison entries. A positive scalar multiplier here is not,
by itself, a proof of Loewner positivity of the complete difference matrix. -/
theorem tfim2FullDifferenceMatrix_entry (J h β : ℝ) (p q : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) :
    tfim2FullDifferenceMatrix J h β p q =
      (((3 / 2 : ℝ) - 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) p
        - Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) q) : ℝ) : ℂ)
        * tfim2FullPlainMatrix J h β p q := by
  simp only [tfim2FullDifferenceMatrix, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, tfim2FullDampedMatrix_entry]
  push_cast
  ring

theorem tfim2FullDifferenceMatrix_off_sector (J h β : ℝ) (p q : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4)
    (hne : tfim2FullSector p ≠ tfim2FullSector q) :
    tfim2FullDifferenceMatrix J h β p q = 0 := by
  rw [tfim2FullDifferenceMatrix_eq_fullMatrix]
  exact tfim2FullMatrix_off_sector J h β (tfim2FullDifferenceKernel β) p q hne

/-- The nonzero full Gibbs vector also belongs to the actual difference
matrix's kernel. This still makes no claim that the kernel is unique. -/
theorem tfim2FullDifferenceMatrix_gibbs (J h β : ℝ) :
    tfim2FullGibbsVector J h β ≠ 0 ∧
      (tfim2FullDifferenceMatrix J h β).mulVec (tfim2FullGibbsVector J h β) = 0 := by
  refine ⟨tfim2FullGibbsVector_ne_zero J h β, ?_⟩
  rw [tfim2FullDifferenceMatrix_eq_fullMatrix]
  exact Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_gibbsVector_eq_zero (tfim2FullLam J h) β
    (tfim2FullDifferenceKernel β) (tfim2FullProposal J h)

end QuantumAlgorithmResearch.GibbsParentHamiltonian
