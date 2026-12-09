module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2FullGap
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapNormalization
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGibbs
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceRayleighGap

@[expose] public section

/-! # Exact TFIM gaps in the normalized physical source-form interface

The exact full matrix gaps bound the actual six-proposal source forms with
the library's normalized Gibbs square root. The complete transition sums,
source thermal weights, physical half, and Gibbs normalization are inherited
from the established physical assembly, with no rescaling of either parent.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

theorem tfim2FullRayleigh_eq_parentRayleigh (J h β : ℝ) (kern : ℝ → ℝ)
    (X : Operator 4) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (tfim2FullMatrix J h β kern) (Qatlib.Concepts.GibbsSource.SourceForms.fullVec X) =
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (tfim2FullParent J h β kern X)).re := by
  unfold Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh
  rw [tfim2FullMatrix_mulVec, Qatlib.Concepts.GibbsSource.SourceForms.fullVec_starDot]

/-- Optimal plain gap in the existing source-form predicate, with the
normalized source Gibbs square root as the variance direction. -/
theorem tfim2FullPlainGap_sourceForm (J h β : ℝ) (hβ : 0 < β) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast
      (fun X => ∑ P : Fin 6,
        (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag (tfim2FullLam J h) β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h))
          (Qatlib.Concepts.GibbsSource.SourceForms.fullTransition (tfim2FullProposal J h P)) X).re)
      (CFC.sqrt (gibbsDiag (tfim2FullLam J h) β)) (tfim2FullPlainGap J h β) := by
  intro X
  have hb := Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap_variance (tfim2FullPlainMatrix_posSemidef J h hβ).isHermitian
    (tfim2FullGibbsVector J h β) (tfim2FullGibbsVector_ne_zero J h β)
    (tfim2FullMatrices_gibbs J h β).2.1 (Qatlib.Concepts.GibbsSource.SourceForms.fullVec X)
  change tfim2FullPlainGap J h β *
      Qatlib.Concepts.GibbsSource.SourceForms.fullVariance (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector (tfim2FullLam J h) β) (Qatlib.Concepts.GibbsSource.SourceForms.fullVec X) ≤
        Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (tfim2FullMatrix J h β (fun _ => 1)) (Qatlib.Concepts.GibbsSource.SourceForms.fullVec X) at hb
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVariance_eq_hsVar, tfim2FullRayleigh_eq_parentRayleigh,
    tfim2FullParent_plain_rayleigh] at hb
  exact hb

/-- Optimal damped gap in the same source-form and normalized variance
interface; the source form retains its built-in single phase kernel. -/
theorem tfim2FullDampedGap_sourceForm (J h β : ℝ) (hβ : 0 < β) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast
      (fun X => ∑ P : Fin 6,
        (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (gibbsDiag (tfim2FullLam J h) β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h))
          (Qatlib.Concepts.GibbsSource.SourceForms.fullTransition (tfim2FullProposal J h P)) X).re)
      (CFC.sqrt (gibbsDiag (tfim2FullLam J h) β)) (tfim2FullDampedGap J h β) := by
  intro X
  have hb := Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap_variance (tfim2FullDampedMatrix_posSemidef J h hβ).isHermitian
    (tfim2FullGibbsVector J h β) (tfim2FullGibbsVector_ne_zero J h β)
    (tfim2FullMatrices_gibbs J h β).2.2 (Qatlib.Concepts.GibbsSource.SourceForms.fullVec X)
  change tfim2FullDampedGap J h β *
      Qatlib.Concepts.GibbsSource.SourceForms.fullVariance (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector (tfim2FullLam J h) β) (Qatlib.Concepts.GibbsSource.SourceForms.fullVec X) ≤
        Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (tfim2FullMatrix J h β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω)) (Qatlib.Concepts.GibbsSource.SourceForms.fullVec X) at hb
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVariance_eq_hsVar, tfim2FullRayleigh_eq_parentRayleigh,
    tfim2FullParent_damped_rayleigh] at hb
  exact hb

end QuantumAlgorithmResearch.GibbsParentHamiltonian
