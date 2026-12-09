import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2FullSourceGap
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGibbs


/-! Strict complete-source consumers of exact kernels, attained spectral gaps,
normalization transport, and the two-sided physical comparison. -/

set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

namespace GibbsTFIM2FullGapRegression

example (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β)
    (z : Fin 4 × Fin 4 → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix (tfim2FullLam J h) β (fun _ => 1) (tfim2FullProposal J h) *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c • (fun p : Fin 4 × Fin 4 =>
        if p.1 = p.2 then (Real.exp (-(β * tfim2FullLam J h p.1) / 2) : ℂ) else 0) := by
  simpa only [tfim2FullGibbsVector, Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector, Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsMatrix, Qatlib.Concepts.GibbsSource.SourceForms.fullVec,
    Matrix.diagonal_apply] using! tfim2FullPlainMatrix_kernel J h β hJ hh hβ z

example (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β)
    (z : Fin 4 × Fin 4 → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix (tfim2FullLam J h) β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω)
      (tfim2FullProposal J h) *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c • (fun p : Fin 4 × Fin 4 =>
        if p.1 = p.2 then (Real.exp (-(β * tfim2FullLam J h p.1) / 2) : ℂ) else 0) := by
  simpa only [tfim2FullGibbsVector, Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector, Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsMatrix, Qatlib.Concepts.GibbsSource.SourceForms.fullVec,
    Matrix.diagonal_apply] using! tfim2FullDampedMatrix_kernel J h β hJ hh hβ z

/-- The asserted numbers are the actual infima over all sixteen complex
coordinates on the same unit Gibbs-orthogonal set. -/
example (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β) :
    let g := Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector (tfim2FullLam J h) β
    let S : Set (Fin 4 × Fin 4 → ℂ) :=
      {z | (star z ⬝ᵥ z).re = 1 ∧ star g ⬝ᵥ z = 0}
    let δ0 := sInf ((fun z => (star z ⬝ᵥ
      (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix (tfim2FullLam J h) β (fun _ => 1) (tfim2FullProposal J h) *ᵥ z)).re) '' S)
    let δg := sInf ((fun z => (star z ⬝ᵥ
      (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix (tfim2FullLam J h) β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω)
        (tfim2FullProposal J h) *ᵥ z)).re) '' S)
    0 < δ0 ∧ δ0 ≤ δg ∧ δg ≤ (3 / 2 : ℝ) * δ0 :=
  tfim2FullGap_comparison J h β hJ hh hβ

example (J h β : ℝ) (hβ : 0 < β) :
    ∃ z : Fin 4 × Fin 4 → ℂ,
      (star z ⬝ᵥ z).re = 1 ∧ star (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector (tfim2FullLam J h) β) ⬝ᵥ z = 0 ∧
        Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix (tfim2FullLam J h) β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω)
          (tfim2FullProposal J h) *ᵥ z = (tfim2FullDampedGap J h β : ℂ) • z := by
  obtain ⟨z, hz, he⟩ := tfim2FullDampedGap_eigenvector J h β hβ
  exact ⟨z, hz.1, hz.2, he⟩

example (J h β : ℝ) (hβ : 0 < β) (z : Fin 4 × Fin 4 → ℂ)
    (hz : z ≠ 0) (r : ℝ) (hr : r ≠ 0)
    (he : Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix (tfim2FullLam J h) β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω)
      (tfim2FullProposal J h) *ᵥ z = (r : ℂ) • z) :
    tfim2FullDampedGap J h β ≤ r :=
  tfim2FullDampedGap_le_eigenvalue J h β hβ z hz r hr he

example (J h β : ℝ) :
    tfim2FullDampedGap J h β =
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap (tfim2FullDampedMatrix J h β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullVec (CFC.sqrt (gibbsDiag (tfim2FullLam J h) β))) :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsRayleighGap_eq_normalized _ (tfim2FullLam J h) β

/-- The physical source forms use normalized Gibbs variance, not a new
surrogate gap or a separately assumed matrix lower bound. -/
example (J h β : ℝ) (hβ : 0 < β) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (fun X => ∑ P : Fin 6,
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag (tfim2FullLam J h) β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h)) (Qatlib.Concepts.GibbsSource.SourceForms.fullTransition (tfim2FullProposal J h P)) X).re)
      (CFC.sqrt (gibbsDiag (tfim2FullLam J h) β)) (tfim2FullPlainGap J h β) :=
  tfim2FullPlainGap_sourceForm J h β hβ

example (J h β : ℝ) (hβ : 0 < β) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (fun X => ∑ P : Fin 6,
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (gibbsDiag (tfim2FullLam J h) β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam J h)) (Qatlib.Concepts.GibbsSource.SourceForms.fullTransition (tfim2FullProposal J h P)) X).re)
      (CFC.sqrt (gibbsDiag (tfim2FullLam J h) β)) (tfim2FullDampedGap J h β) :=
  tfim2FullDampedGap_sourceForm J h β hβ

/-- The ratio uses the same exact strictly positive gaps. -/
example (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β) :
    1 ≤ tfim2FullDampedGap J h β / tfim2FullPlainGap J h β ∧
      tfim2FullDampedGap J h β / tfim2FullPlainGap J h β ≤ (3 / 2 : ℝ) :=
  tfim2FullGap_ratio J h β hJ hh hβ

/-- A true repeated-Bohr-frequency parameter is included in the exact gap theorem. -/
example (β : ℝ) (hβ : 0 < β) :
    0 < tfim2FullPlainGap 1 (Real.sqrt 2) β ∧
      tfim2FullPlainGap 1 (Real.sqrt 2) β ≤ tfim2FullDampedGap 1 (Real.sqrt 2) β ∧
      tfim2FullDampedGap 1 (Real.sqrt 2) β ≤ (3 / 2 : ℝ) * tfim2FullPlainGap 1 (Real.sqrt 2) β :=
  tfim2FullGap_comparison 1 (Real.sqrt 2) β (by norm_num)
    (Real.sqrt_pos.mpr (by norm_num)) hβ

#print axioms tfim2FullDampedMatrix_kernel
#print axioms tfim2FullGap_comparison
#print axioms tfim2FullDampedGap_eigenvector
#print axioms tfim2FullDampedGap_sourceForm

end GibbsTFIM2FullGapRegression
