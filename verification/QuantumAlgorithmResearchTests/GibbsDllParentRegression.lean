import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalDllGap
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap


/-!
# Literal consumers of the complete physical DLL parents

The tests retain the complete physical proposals, exact half-mass source
normalization, genuine parent matrices, temperature boundaries, and explicit
commuting-conjugate condition. The comparison has no external form-gap input.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsDllParentRegression

example {D : ℕ} {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (X : Operator D) :
    physicalDllPlainEnergy H hH β A X =
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X ((∑ p, Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp
        (fun a b : Fin D × Fin D =>
          dllGaussianFilter β (hermPhysicalBohrFrequencies H hH a) *
            dllGaussianFilter β (hermPhysicalBohrFrequencies H hH b))
        (hermGibbs H hH β) (hermPhysicalBohrFamily H hH (A p))) X)).re :=
  physicalDllPlainEnergy_eq_parentOp H hH β A X

example {D : ℕ} {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (X : Operator D) :
    physicalDllDampedEnergy H hH β A X =
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X ((∑ p, (2 : ℂ) • Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp
        (fun a b : Fin D × Fin D =>
          (dllGaussianFilter β (hermPhysicalBohrFrequencies H hH a) *
            dllGaussianFilter β (hermPhysicalBohrFrequencies H hH b)) *
          Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (hermPhysicalBohrFrequencies H hH a -
            hermPhysicalBohrFrequencies H hH b))
        (hermGibbs H hH β) (hermPhysicalBohrFamily H hH (A p))) X)).re :=
  physicalDllDampedEnergy_eq_parentOp H hH β A X

example {D : ℕ} {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) :
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix (physicalDllPlainParentOp H hH β A)).PosSemidef :=
  physicalDllPlainParentMatrix_posSemidef H hH β A

example {D : ℕ} {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A : P → Operator D) :
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix (physicalDllDampedParentOp H hH β A)).PosSemidef :=
  physicalDllDampedParentMatrix_posSemidef H hH hβ A

example {D : ℕ} {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) (c : ℂ) :
    physicalDllPlainParentOp H hH β A (c • CFC.sqrt (hermGibbs H hH β)) = 0 ∧
      physicalDllDampedParentOp H hH β A (c • CFC.sqrt (hermGibbs H hH β)) = 0 :=
  ⟨physicalDllPlainParentOp_smul_gibbsRoot H hH β A c,
    physicalDllDampedParentOp_smul_gibbsRoot H hH β A c⟩

example {D : ℕ} {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A : P → Operator D) (X : Operator D)
    (hz : physicalDllDampedEnergy H hH β A X = 0) :
    physicalDllPlainEnergy H hH β A X = 0 :=
  physicalDllPlainEnergy_eq_zero_of_damped_eq_zero H hH hβ A X hz

example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    LinearMap.ker (physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) =
      Submodule.span ℂ {CFC.sqrt (hermGibbs H hH β)} :=
  physicalLocalPauliDllPlainParentOp_ker_of_commuting hn H hH β hcomm

example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    LinearMap.ker (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) =
      Submodule.span ℂ {CFC.sqrt (hermGibbs H hH β)} :=
  physicalLocalPauliDllDampedParentOp_ker_of_commuting hn H hH hβ hcomm

example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    LinearMap.ker (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) =
      LinearMap.ker (physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) :=
  physicalLocalPauliDllDampedParentOp_ker_eq_plain_of_commuting hn H hH hβ hcomm

example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    0 < physicalLocalPauliDllPlainPositiveGap n H hH β :=
  physicalLocalPauliDllPlainPositiveGap_pos_of_commuting hn H hH β hcomm

example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    0 < physicalLocalPauliDllDampedPositiveGap n H hH β :=
  physicalLocalPauliDllDampedPositiveGap_pos_of_commuting hn H hH hβ hcomm

example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    ∃ i : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i ∧
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i =
          physicalLocalPauliDllDampedPositiveGap n H hH β :=
  physicalLocalPauliDllDampedPositiveGap_attained_of_commuting hn H hH hβ hcomm

example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) (physicalLocalPauliDllDampedPositiveGap n H hH β) :=
  physicalLocalPauliDllDampedPositiveGap_formGap_of_commuting hn H hH hβ hcomm

example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (c : ℝ) (hc : 0 < c)
    (hcmp : ∀ X, physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    physicalLocalPauliDllDampedPositiveGap n H hH β / c ≤
      physicalLocalPauliDllPlainPositiveGap n H hH β :=
  physicalLocalPauliDllPositiveGap_comparison_of_commuting hn H hH hβ hcomm c hc hcmp

example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) (hH : H.IsHermitian) (β : ℝ) :
    physicalLocalPauliDllPlainPositiveGap 0 H hH β = 0 ∧
      physicalLocalPauliDllDampedPositiveGap 0 H hH β = 0 :=
  ⟨physicalLocalPauliDllPlainPositiveGap_zero_sites H hH β,
    physicalLocalPauliDllDampedPositiveGap_zero_sites H hH β⟩

#print axioms physicalDllDampedEnergy_eq_parentOp
#print axioms physicalDllDampedParentMatrix_posSemidef
#print axioms physicalDllPlainEnergy_eq_zero_of_damped_eq_zero
#print axioms physicalLocalPauliDllDampedParentOp_ker_of_commuting
#print axioms physicalLocalPauliDllDampedPositiveGap_pos_of_commuting
#print axioms physicalLocalPauliDllPositiveGap_comparison_of_commuting

end QuantumAlgorithmResearchTests.GibbsDllParentRegression
