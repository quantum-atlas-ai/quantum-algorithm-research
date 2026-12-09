module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpaceSechSchur
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceSechGapTransport

@[expose] public section

/-! # Sech damping preserves the full Gibbs-complement lower bound

The positive unital Schur map fixes the Gibbs rank-one matrix because every
nonzero Gibbs coordinate has zero operator frequency. Therefore it fixes
the normalized Gibbs-complement matrix and preserves every plain-parent
lower bound by that matrix. This does not assert the operator inequality
`Hg >= H0`.
-/

open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.PureStateMath

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

variable {D : ℕ} {ι : Type*} [Fintype ι]

theorem tfim2FullGibbsVector_frequency_zero (J h β : ℝ) (p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4)
    (hp : tfim2FullGibbsVector J h β p ≠ 0) : Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h) p = 0 :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector_frequency_zero (tfim2FullLam J h) β p hp

/-- The actual complete damped TFIM parent inherits every actual plain
Gibbs-complement lower bound, on all sixteen complex coordinates. -/
theorem tfim2FullDampedMatrix_lowerBound (J h β δ : ℝ)
    (hbound : (tfim2FullPlainMatrix J h β -
      (δ : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsComplement (tfim2FullGibbsVector J h β)).PosSemidef) :
    (tfim2FullDampedMatrix J h β -
      (δ : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsComplement (tfim2FullGibbsVector J h β)).PosSemidef := by
  rw [tfim2FullDampedMatrix_eq_sechSchur]
  exact Qatlib.Concepts.GibbsSource.SourceForms.fullSechSchur_lowerBound β (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h))
    (tfim2FullGibbsVector J h β) (tfim2FullGibbsVector_frequency_zero J h β) _ δ hbound

end QuantumAlgorithmResearch.GibbsParentHamiltonian
