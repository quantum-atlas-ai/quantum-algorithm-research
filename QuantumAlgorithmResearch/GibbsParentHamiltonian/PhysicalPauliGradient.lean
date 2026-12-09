module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.WeightedSourceBridge
public import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.LocalPauliSource

@[expose] public section

/-!
# The complete physical DLL source and its normalized Gibbs gradient

The physical source uses the automatic spectrum of the original Hermitian H,
the same Frozen hermGibbs state, every local X/Y/Z proposal, and every Bohr
component. Its plain energy is exactly G_Q squared divided by 6n. This module
fixes the model and normalization, without proving the comparison estimate.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

theorem hermEnergyCoordinates_smul (H : Operator D) (hH : H.IsHermitian)
    (z : ℂ) (A : Operator D) :
    Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (z • A) = z • Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A := by
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates, Matrix.mul_smul, Matrix.smul_mul]

theorem hermPhysicalCoordinates_smul (H : Operator D) (hH : H.IsHermitian)
    (z : ℂ) (A : Operator D) :
    Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH (z • A) = z • Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH A := by
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates, Matrix.mul_smul, Matrix.smul_mul]

theorem fullMatrixUnitFamily_smul (z : ℂ) (A : Operator D) (a : Fin D × Fin D) :
    fullMatrixUnitFamily (z • A) a = z • fullMatrixUnitFamily A a := by
  change (z * A a.1 a.2) • matUnit a.1 a.2 (1 : ℂ) =
    z • (A a.1 a.2 • matUnit a.1 a.2 (1 : ℂ))
  rw [smul_smul]

theorem hermPhysicalBohrFamily_smul (H : Operator D) (hH : H.IsHermitian)
    (z : ℂ) (A : Operator D) (a : Fin D × Fin D) :
    hermPhysicalBohrFamily H hH (z • A) a = z • hermPhysicalBohrFamily H hH A a := by
  simp only [hermPhysicalBohrFamily, hermEnergyCoordinates_smul,
    fullMatrixUnitFamily_smul, hermPhysicalCoordinates_smul]

theorem filteredBohrSum_smul {ι : Type*} [Fintype ι]
    (q : ℝ → ℝ) (ν : ι → ℝ) (A : ι → Operator D) (z : ℂ) :
    filteredBohrSum q ν (fun a => z • A a) = z • filteredBohrSum q ν A := by
  unfold filteredBohrSum
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [smul_smul, mul_comm]

/-- The Gaussian-filtered actual proposal in original matrix coordinates. -/
noncomputable def physicalFilteredProposal (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : Operator D) : Operator D :=
  filteredBohrSum (dllGaussianFilter β) (hermPhysicalBohrFrequencies H hH)
    (hermPhysicalBohrFamily H hH A)

theorem physicalFilteredProposal_smul (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (z : ℂ) (A : Operator D) :
    physicalFilteredProposal H hH β (z • A) =
      z • physicalFilteredProposal H hH β A := by
  unfold physicalFilteredProposal
  have hA : hermPhysicalBohrFamily H hH (z • A) =
      fun a => z • hermPhysicalBohrFamily H hH A a := by
    funext a
    exact hermPhysicalBohrFamily_smul H hH z A a
  rw [hA, filteredBohrSum_smul]

theorem kmsInner_smul_self_source (ρ A : Operator D) (z : ℂ) :
    kmsInner ρ (z • A) (z • A) = star z * z * kmsInner ρ A A := by
  rw [← hsInner_thermalSandwich ρ (z • A) (z • A)]
  have h : thermalSandwich ρ (z • A) = z • thermalSandwich ρ A := by
    simp only [thermalSandwich, Matrix.mul_smul, Matrix.smul_mul]
  rw [h, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right, hsInner_thermalSandwich]
  ring

/-- Squared complete filtered gradient of the unnormalized local Pauli matrices. -/
noncomputable def physicalPauliFilteredGradient (n : ℕ)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) : ℝ :=
  ∑ p : Fin n × Fin 3, (kmsInner (hermGibbs H hH β)
    (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
      Y * physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
      Y * physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))).re

/-- The factor `1/(6n)` includes the original proposal scale and time mass. -/
theorem physicalDllPlainEnergy_eq_filteredGradient {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        (thermalSandwich (hermGibbs H hH β) Y) =
      (1 / (6 * (n : ℝ))) * physicalPauliFilteredGradient n H hH β Y := by
  unfold physicalDllPlainEnergy physicalPauliFilteredGradient
  simp_rw [dllGaussianPlainForm_thermalSandwich (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  change ((1 / 2 : ℂ) * kmsInner (hermGibbs H hH β)
    (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) * Y -
      Y * physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p))
    (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) * Y -
      Y * physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p))).re = _
  rw [Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli, physicalFilteredProposal_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
  rw [kmsInner_smul_self_source, Qatlib.Concepts.GibbsSource.SourceForms.star_localPauliScale, Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale_mul_self hn]
  have hc : (1 / 2 : ℂ) * (((3 * (n : ℝ))⁻¹ : ℝ) : ℂ) =
      ((1 / (6 * (n : ℝ)) : ℝ) : ℂ) := by
    push_cast
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  rw [← mul_assoc, hc, Qatlib.Concepts.GibbsSource.FormAlgebra.ofReal_mul_re]

/-- The weighted-coordinate formulation covers the original full physical input space. -/
theorem localPauliCkg_comparison_of_weightedDll_comparison (n : ℕ)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β c : ℝ)
    (hcmp : ∀ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
          (thermalSandwich (hermGibbs H hH β) Y) ≤
        c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
          (thermalSandwich (hermGibbs H hH β) Y))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply localPauliCkg_comparison_of_dll n H hH β c _ X
  exact comparison_of_thermalSandwich_comparison (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β)
    _ _ c hcmp

end QuantumAlgorithmResearch.GibbsParentHamiltonian
