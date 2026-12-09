module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianPhysicalCovariance
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# Physical sources in the spectral basis of a Hermitian Hamiltonian

The component coefficients are the entries of the actual proposal in the
Hamiltonian's automatically chosen spectral basis. Every matrix unit is kept,
including zero coefficients and repeated frequencies. The source forms below
are evaluated with `hermGibbs` on the original operator space, and are proved
equal to the diagonal-source forms after a bijective unitary basis change.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

set_option backward.isDefEq.respectTransparency false

variable {D : ℕ}

/-- Simultaneous unitary conjugation preserves the Hilbert--Schmidt product. -/
theorem hsInner_unitary_conj (U X Y : Operator D) (hU : Uᴴ * U = 1) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (U * X * Uᴴ) (U * Y * Uᴴ) = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X Y := by
  unfold Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  have heq : U * (Xᴴ * Uᴴ) * (U * Y * Uᴴ) =
      U * (Xᴴ * (Uᴴ * U) * Y) * Uᴴ := by
    repeat' rw [← Matrix.mul_assoc]
  rw [heq, hU, Matrix.mul_one]
  rw [Matrix.trace_mul_comm (U * (Xᴴ * Y)) Uᴴ]
  rw [← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- Both quarter-Gibbs transforms use the same conjugated density matrix. -/
theorem sharp_unitary_conj (U ρ A : Operator D) (hU : Uᴴ * U = 1)
    (hρ : 0 ≤ ρ) (hR : IsUnit (fourthRoot ρ)) :
    sharp (U * ρ * Uᴴ) (U * A * Uᴴ) = U * sharp ρ A * Uᴴ := by
  rw [sharp, fourthRoot_conj U ρ hU hρ, conj_inv U _ hU hR,
    conj_mul_conj, hU, Matrix.mul_one, conj_mul_conj, hU, Matrix.mul_one]
  rfl

theorem flat_unitary_conj (U ρ A : Operator D) (hU : Uᴴ * U = 1)
    (hρ : 0 ≤ ρ) (hR : IsUnit (fourthRoot ρ)) :
    flat (U * ρ * Uᴴ) (U * A * Uᴴ) = U * flat ρ A * Uᴴ := by
  rw [flat, fourthRoot_conj U ρ hU hρ, conj_inv U _ hU hR,
    conj_mul_conj, hU, Matrix.mul_one, conj_mul_conj, hU, Matrix.mul_one]
  rfl

/-- Covariance of the actual Frozen parent factor, not a replacement factor. -/
theorem parentFactor_unitary_conj (U ρ A X : Operator D) (hU : Uᴴ * U = 1)
    (hρ : 0 ≤ ρ) (hR : IsUnit (fourthRoot ρ)) :
    parentFactor (U * ρ * Uᴴ) (U * A * Uᴴ) (U * X * Uᴴ) =
      U * parentFactor ρ A X * Uᴴ := by
  rw [parentFactor_apply, sharp_unitary_conj U ρ A hU hρ hR,
    flat_unitary_conj U ρ A hU hρ hR, conj_mul_conj, hU, Matrix.mul_one,
    conj_mul_conj, hU, Matrix.mul_one, parentFactor_apply]
  rw [Matrix.mul_sub, Matrix.sub_mul]

/-- All `D²` entries of a proposal, with no spectral truncation. -/
noncomputable def fullMatrixUnitFamily (A : Operator D) :
    (Fin D × Fin D) → Operator D :=
  matrixUnitBohrFamily Prod.fst Prod.snd (fun a => A a.1 a.2)

theorem sum_fullMatrixUnitFamily (A : Operator D) :
    ∑ a, fullMatrixUnitFamily A a = A := by
  classical
  ext i j
  simp only [fullMatrixUnitFamily, matrixUnitBohrFamily, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, matUnit_apply, Fintype.sum_prod_type]
  simp [ite_and]

/-- Actual proposal components pulled back from its full energy-basis matrix. -/
noncomputable def hermPhysicalBohrFamily (H : Operator D) (hH : H.IsHermitian)
    (A : Operator D) : (Fin D × Fin D) → Operator D :=
  fun a => Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH
    (fullMatrixUnitFamily (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A) a)

noncomputable def hermPhysicalBohrFrequencies (H : Operator D) (hH : H.IsHermitian) :
    (Fin D × Fin D) → ℝ :=
  matrixUnitBohrFrequencies hH.eigenvalues Prod.fst Prod.snd

theorem sum_hermPhysicalBohrFamily (H : Operator D) (hH : H.IsHermitian)
    (A : Operator D) : ∑ a, hermPhysicalBohrFamily H hH A a = A := by
  classical
  unfold hermPhysicalBohrFamily Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates
  rw [← Finset.sum_mul, ← Matrix.mul_sum, sum_fullMatrixUnitFamily]
  exact Qatlib.Concepts.GibbsSource.SourceForms.hermPhysical_energy_inverse H hH A

theorem smul_matUnit_one (i j : Fin D) (c : ℂ) :
    c • matUnit i j (1 : ℂ) = matUnit i j c := by
  ext k l
  simp only [Matrix.smul_apply, smul_eq_mul, matUnit_apply]
  split_ifs <;> simp

/-- Identification with the existing Frozen spectral block definition. -/
theorem hermPhysicalBohrFamily_eq_spectralBlock (H : Operator D)
    (hH : H.IsHermitian) (A : Operator D) (a : Fin D × Fin D) :
    hermPhysicalBohrFamily H hH A a =
      hermSpectralBlock H hH a.1 a.2 (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A a.1 a.2) := by
  simp only [hermPhysicalBohrFamily, fullMatrixUnitFamily, matrixUnitBohrFamily,
    Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates, smul_matUnit_one, hermSpectralBlock]

theorem hermSpectral_representation (H : Operator D) (hH : H.IsHermitian) :
    H = hermUnitary H hH * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
      (hermUnitary H hH)ᴴ := by
  simpa only [Operator, Unitary.conjStarAlgAut_apply, hermUnitary, Function.comp_def,
    Matrix.star_eq_conjTranspose]
    using! hH.spectral_theorem

theorem spectralMatUnit_commutator (H U : Operator D) (lam : Fin D → ℝ)
    (hU : Uᴴ * U = 1)
    (hH : H = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ)
    (i j : Fin D) (c : ℂ) :
    H * (U * matUnit i j c * Uᴴ) - (U * matUnit i j c * Uᴴ) * H =
      ((lam i - lam j : ℝ) : ℂ) • (U * matUnit i j c * Uᴴ) := by
  rw [hH, conj_mul_conj, hU, Matrix.mul_one,
    conj_mul_conj, hU, Matrix.mul_one, diagonal_mul_matUnit, matUnit_mul_diagonal]
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← sub_smul, Complex.ofReal_sub]

/-- Every retained component is a genuine Bohr eigenoperator of the same H. -/
theorem hermPhysicalBohrFamily_commutator (H : Operator D) (hH : H.IsHermitian)
    (A : Operator D) (a : Fin D × Fin D) :
    H * hermPhysicalBohrFamily H hH A a - hermPhysicalBohrFamily H hH A a * H =
      (hermPhysicalBohrFrequencies H hH a : ℂ) • hermPhysicalBohrFamily H hH A a := by
  rw [hermPhysicalBohrFamily_eq_spectralBlock]
  exact spectralMatUnit_commutator H (hermUnitary H hH) hH.eigenvalues
    (hermUnitary_star_mul H hH) (hermSpectral_representation H hH) a.1 a.2
    (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A a.1 a.2)

section SourceBasisChange

variable {ι : Type*} [Fintype ι]

theorem wplainForm_unitary_conj (U ρ : Operator D) (W : ι → ι → ℝ)
    (A : ι → Operator D) (X : Operator D) (hU : Uᴴ * U = 1)
    (hρ : 0 ≤ ρ) (hR : IsUnit (fourthRoot ρ)) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm W (U * ρ * Uᴴ) (fun a => U * A a * Uᴴ) (U * X * Uᴴ) =
      Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm W ρ A X := by
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm, parentFactor_unitary_conj U ρ _ X hU hρ hR,
    hsInner_unitary_conj U _ _ hU]

theorem wdampedForm_unitary_conj (U ρ : Operator D) (W : ι → ι → ℝ)
    (β : ℝ) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D)
    (hU : Uᴴ * U = 1) (hρ : 0 ≤ ρ) (hR : IsUnit (fourthRoot ρ)) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm W β (U * ρ * Uᴴ) ν (fun a => U * A a * Uᴴ) (U * X * Uᴴ) =
      Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm W β ρ ν A X := by
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm, parentFactor_unitary_conj U ρ _ X hU hρ hR,
    hsInner_unitary_conj U _ _ hU]

end SourceBasisChange

section SpectralSourceForms

variable [NeZero D]

theorem wplainForm_hermPhysicalBohrFamily (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (W : (Fin D × Fin D) → (Fin D × Fin D) → ℝ)
    (A X : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm W (hermGibbs H hH β) (hermPhysicalBohrFamily H hH A) X =
      Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm W (gibbsDiag hH.eigenvalues β)
        (fullMatrixUnitFamily (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A))
        (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X) := by
  conv_lhs => rw [← Qatlib.Concepts.GibbsSource.SourceForms.hermPhysical_energy_inverse H hH X]
  exact wplainForm_unitary_conj (hermUnitary H hH) (gibbsDiag hH.eigenvalues β)
    W (fullMatrixUnitFamily (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A))
    (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X) (hermUnitary_star_mul H hH)
    (gibbsDiag_nonneg hH.eigenvalues β)
    (fourthRoot_gibbsDiag_isUnit hH.eigenvalues β (0 : Fin D))

theorem wdampedForm_hermPhysicalBohrFamily (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (W : (Fin D × Fin D) → (Fin D × Fin D) → ℝ)
    (A X : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm W β (hermGibbs H hH β) (hermPhysicalBohrFrequencies H hH)
        (hermPhysicalBohrFamily H hH A) X =
      Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm W β (gibbsDiag hH.eigenvalues β) (hermPhysicalBohrFrequencies H hH)
        (fullMatrixUnitFamily (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A))
        (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X) := by
  conv_lhs => rw [← Qatlib.Concepts.GibbsSource.SourceForms.hermPhysical_energy_inverse H hH X]
  exact wdampedForm_unitary_conj (hermUnitary H hH) (gibbsDiag hH.eigenvalues β)
    W β (hermPhysicalBohrFrequencies H hH)
    (fullMatrixUnitFamily (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A))
    (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X) (hermUnitary_star_mul H hH)
    (gibbsDiag_nonneg hH.eigenvalues β)
    (fourthRoot_gibbsDiag_isUnit hH.eigenvalues β (0 : Fin D))

theorem dllGaussianPlainForm_hermPhysicalBohrFamily (H : Operator D)
    (hH : H.IsHermitian) (β : ℝ) (A X : Operator D) :
    dllGaussianPlainForm β (hermGibbs H hH β) (hermPhysicalBohrFrequencies H hH)
        (hermPhysicalBohrFamily H hH A) X =
      dllGaussianPlainForm β (gibbsDiag hH.eigenvalues β)
        (hermPhysicalBohrFrequencies H hH)
        (fullMatrixUnitFamily (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A))
        (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X) :=
  wplainForm_hermPhysicalBohrFamily H hH β _ A X

theorem dllGaussianDampedForm_hermPhysicalBohrFamily (H : Operator D)
    (hH : H.IsHermitian) (β : ℝ) (A X : Operator D) :
    dllGaussianDampedForm β (hermGibbs H hH β) (hermPhysicalBohrFrequencies H hH)
        (hermPhysicalBohrFamily H hH A) X =
      dllGaussianDampedForm β (gibbsDiag hH.eigenvalues β)
        (hermPhysicalBohrFrequencies H hH)
        (fullMatrixUnitFamily (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A))
        (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X) :=
  wdampedForm_hermPhysicalBohrFamily H hH β _ A X

theorem ckgSourcePlainForm_hermPhysicalBohrFamily (H : Operator D)
    (hH : H.IsHermitian) (β : ℝ) (A X : Operator D) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (hermGibbs H hH β) (hermPhysicalBohrFrequencies H hH)
        (hermPhysicalBohrFamily H hH A) X =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag hH.eigenvalues β)
        (hermPhysicalBohrFrequencies H hH)
        (fullMatrixUnitFamily (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A))
        (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X) :=
  wplainForm_hermPhysicalBohrFamily H hH β _ A X

theorem ckgSourceDampedForm_hermPhysicalBohrFamily (H : Operator D)
    (hH : H.IsHermitian) (β : ℝ) (A X : Operator D) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (hermGibbs H hH β) (hermPhysicalBohrFrequencies H hH)
        (hermPhysicalBohrFamily H hH A) X =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (gibbsDiag hH.eigenvalues β)
        (hermPhysicalBohrFrequencies H hH)
        (fullMatrixUnitFamily (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A))
        (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X) :=
  wdampedForm_hermPhysicalBohrFamily H hH β _ A X

end SpectralSourceForms

section PhysicalProposalSums

variable {P : Type*} [Fintype P]

/-- The original-coordinate DLL `t = 0` source, including the existing mass `1/2`. -/
noncomputable def physicalDllPlainEnergy (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (X : Operator D) : ℝ :=
  ∑ p, (dllGaussianPlainForm β (hermGibbs H hH β) (hermPhysicalBohrFrequencies H hH)
    (hermPhysicalBohrFamily H hH (A p)) X).re

/-- The original-coordinate DLL source with the existing sech Fourier kernel. -/
noncomputable def physicalDllDampedEnergy (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (X : Operator D) : ℝ :=
  ∑ p, (dllGaussianDampedForm β (hermGibbs H hH β) (hermPhysicalBohrFrequencies H hH)
    (hermPhysicalBohrFamily H hH (A p)) X).re

noncomputable def physicalCkgPlainEnergy (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (X : Operator D) : ℝ :=
  ∑ p, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (hermGibbs H hH β) (hermPhysicalBohrFrequencies H hH)
    (hermPhysicalBohrFamily H hH (A p)) X).re

noncomputable def physicalCkgDampedEnergy (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (X : Operator D) : ℝ :=
  ∑ p, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (hermGibbs H hH β) (hermPhysicalBohrFrequencies H hH)
    (hermPhysicalBohrFamily H hH (A p)) X).re

set_option maxHeartbeats 1000000 in
/-- A complete physical DLL comparison transfers to CKG for any Hermitian H.
The assumption is on the original complete matrix space and on the sum of all
proposals. It is not a separate per-proposal hypothesis. -/
theorem physicalCkg_comparison_of_physicalDll_comparison [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β c : ℝ) (A : P → Operator D)
    (hcmp : ∀ Y : Operator D,
      physicalDllDampedEnergy H hH β A Y ≤ c * physicalDllPlainEnergy H hH β A Y)
    (X : Operator D) :
    physicalCkgDampedEnergy H hH β A X ≤ c * physicalCkgPlainEnergy H hH β A X := by
  classical
  have hdiag : ∀ Y : Operator D,
      (∑ p, (dllGaussianDampedForm β (gibbsDiag hH.eigenvalues β)
        (matrixUnitBohrFrequencies hH.eigenvalues Prod.fst Prod.snd)
        (matrixUnitBohrFamily Prod.fst Prod.snd
          (fun a => Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (A p) a.1 a.2)) Y).re) ≤
      c * ∑ p, (dllGaussianPlainForm β (gibbsDiag hH.eigenvalues β)
        (matrixUnitBohrFrequencies hH.eigenvalues Prod.fst Prod.snd)
        (matrixUnitBohrFamily Prod.fst Prod.snd
          (fun a => Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (A p) a.1 a.2)) Y).re := by
    intro Y
    have h := hcmp (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH Y)
    dsimp only [physicalDllDampedEnergy, physicalDllPlainEnergy] at h
    simp_rw [dllGaussianDampedForm_hermPhysicalBohrFamily,
      dllGaussianPlainForm_hermPhysicalBohrFamily, Qatlib.Concepts.GibbsSource.SourceForms.hermEnergy_physical_inverse] at h
    exact h
  have h := ckgSource_comparison_of_dllGaussian_complete_proposal_comparison
    (P := P) (J := fun _ => Fin D × Fin D) hH.eigenvalues β c
    (fun _ => Prod.fst) (fun _ => Prod.snd)
    (fun p a => Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (A p) a.1 a.2)
    hdiag (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X)
  unfold physicalCkgDampedEnergy physicalCkgPlainEnergy
  simp_rw [ckgSourceDampedForm_hermPhysicalBohrFamily,
    ckgSourcePlainForm_hermPhysicalBohrFamily]
  exact h

end PhysicalProposalSums

end QuantumAlgorithmResearch.GibbsParentHamiltonian
