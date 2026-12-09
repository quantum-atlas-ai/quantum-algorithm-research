import QuantumAlgorithmResearch.GibbsParentHamiltonian.PositiveTimeCkgNodeSpectrum
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap


/-!
# Actual parent-operator consumers of finite positive CKG time nodes

All examples use the original normalized local Pauli family and the same
arbitrary nonzero node times as the energy regression. The actual full node
parent operator, its exact Gibbs kernel, and its attained minimum positive
eigenvalue are exercised; the probability rule keeps the original plain
positive gap as a lower bound. Draft until the parent build produces the
production module artifact.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgSpectrumRegression

variable {n : ℕ}

example (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (t u : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      (fun _ : Fin 2 => (1/2 : ℝ)) (fun i => if i = 0 then t else u) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) :=
  physicalLocalPauliCkgNodeParentOp_eq_zero_iff hn H hH hβ _ _
    (fun _ => by norm_num) ⟨0, by norm_num⟩ X

example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (t u : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (physicalCkgNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      (fun _ : Fin 2 => (1/2 : ℝ)) (fun i => if i = 0 then t else u) X)).re =
      physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        (fun _ : Fin 2 => (1/2 : ℝ)) (fun i => if i = 0 then t else u) X :=
  (physicalCkgNodeEnergy_eq_parentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) _ _ X).symm

example (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (t u : ℝ) :
    0 < physicalLocalPauliCkgNodePositiveGap n H hH β
      (fun _ : Fin 2 => (1/2 : ℝ)) (fun i => if i = 0 then t else u) :=
  physicalLocalPauliCkgNodePositiveGap_pos hn H hH hβ _ _
    (fun _ => by norm_num) ⟨0, by norm_num⟩

example (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (t u : ℝ) :
    physicalLocalPauliCkgPlainPositiveGap n H hH β ≤
      physicalLocalPauliCkgNodePositiveGap n H hH β
        (fun _ : Fin 2 => (1/2 : ℝ)) (fun i => if i = 0 then t else u) :=
  physicalLocalPauliCkgNodePositiveGap_ge_plain hn H hH hβ _ _
    (fun _ => by norm_num) ⟨0, by norm_num⟩ (by simp)

example (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (t u : ℝ) :
    ∃ i : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues
        (physicalCkgNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
          (fun _ : Fin 2 => (1/2 : ℝ)) (fun i => if i = 0 then t else u))
        (physicalCkgNodeParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
          (fun _ : Fin 2 => (1/2 : ℝ)) (fun i => if i = 0 then t else u)) i ∧
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues
        (physicalCkgNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
          (fun _ : Fin 2 => (1/2 : ℝ)) (fun i => if i = 0 then t else u))
        (physicalCkgNodeParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
          (fun _ : Fin 2 => (1/2 : ℝ)) (fun i => if i = 0 then t else u)) i =
        physicalLocalPauliCkgNodePositiveGap n H hH β
          (fun _ : Fin 2 => (1/2 : ℝ)) (fun i => if i = 0 then t else u) :=
  physicalLocalPauliCkgNodePositiveGap_attained hn H hH hβ _ _
    (fun _ => by norm_num) ⟨0, by norm_num⟩

example (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (t u : ℝ) :
    LinearMap.ker (physicalCkgNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      (fun _ : Fin 2 => (1/2 : ℝ)) (fun i => if i = 0 then t else u)) =
      Submodule.span ℂ {CFC.sqrt (hermGibbs H hH β)} :=
  physicalLocalPauliCkgNodeParentOp_ker hn H hH hβ _ _
    (fun _ => by norm_num) ⟨0, by norm_num⟩

-- A zero-mass rule makes the whole node parent the zero map; the
-- positive-mass hypothesis is real and cannot be dropped.
example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β t : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      (fun _ : Unit => (0 : ℝ)) (fun _ => t) X = 0 := by
  simp [physicalCkgNodeParentOp]

#print axioms physicalCkgNodeEnergy_eq_parentOp
#print axioms physicalCkgNodeParentOp_selfAdjoint
#print axioms physicalCkgNodeParentOp_nonneg
#print axioms physicalCkgNodeParentOp_gibbsRoot
#print axioms physicalLocalPauliCkgNodeParentOp_eq_zero_iff
#print axioms physicalLocalPauliCkgNodeParentOp_ker
#print axioms physicalLocalPauliCkgNodeParentOp_ne_zero
#print axioms physicalLocalPauliCkgNode_positiveSpectrum_nonempty
#print axioms physicalLocalPauliCkgNodePositiveGap_pos
#print axioms physicalLocalPauliCkgNodePositiveGap_attained
#print axioms physicalLocalPauliCkgNodePositiveGap_formGap
#print axioms physicalLocalPauliCkgNode_eigenvalues_ge_formGap
#print axioms physicalCkgNodeParent_eigenvector_orthogonal
#print axioms physicalLocalPauliCkgNodePositiveGap_ge_plain

end QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgSpectrumRegression
