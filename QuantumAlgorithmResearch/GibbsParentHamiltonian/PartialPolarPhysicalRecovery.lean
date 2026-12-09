import QuantumAlgorithmResearch.GibbsParentHamiltonian.PartialMonomialGaussianRecovery
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingFilteredFamily
import QuantumAlgorithmResearch.GibbsParentHamiltonian.FixedHamiltonianFilteredKernel
import Qatlib.Concepts.GibbsSource.SourceForms.FullPhysicalSource
import Qatlib.Concepts.GibbsSource.SourceForms.FullUnitaryTransport


/-!
# Partial polar recovery in the original physical proposal frame

All coordinate changes are exact. The final frame theorem keeps every
original proposal and the same physical Gibbs norm. It discharges the
abstract recovery premise from explicit unitary partial columns, their
actual energy differences and a uniform frequency radius.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]

noncomputable def partialColumnRecoveryConstant (β R : ℝ) : ℝ :=
  (Real.exp (-(β^2 * R^2)/8))⁻¹ +
    2 * Real.exp (1/4) * (Real.exp (-(β^2 * R^2)/8))⁻¹ ^ 3

theorem partialColumnRecoveryConstant_nonneg (β R : ℝ) :
    0 ≤ partialColumnRecoveryConstant β R := by
  unfold partialColumnRecoveryConstant
  positivity

private theorem partialColumn_kmsNorm_unitary (S ρ X : Operator D)
    (hS : Sᴴ * S = 1) (hρ : 0 ≤ ρ) :
    kmsNorm (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S ρ) (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S X) = kmsNorm ρ X := by
  rw [kmsNorm_eq_sourceHSNorm, kmsNorm_eq_sourceHSNorm]
  unfold Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj
  rw [thermalSandwich_unitary_conj S ρ X hS hρ]
  unfold sourceHSNorm
  rw [hsInner_unitary_conj S _ _ hS]

/-- Complete KMS gradients are isometrically transported by the same
unitary conjugation of the state, proposals and test matrix. -/
theorem partialColumn_kmsGradient_unitary (S ρ Y : Operator D)
    (hS : Sᴴ * S = 1) (hρ : 0 ≤ ρ) (A : P → Operator D) :
    ‖kmsCommutatorVector (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S ρ)
      (fun p => Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S (A p)) (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S Y)‖ =
      ‖kmsCommutatorVector ρ A Y‖ := by
  have hc (p : P) :
      Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S (A p) * Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S Y -
        Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S Y * Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S (A p) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S (A p * Y - Y * A p) := by
    rw [Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj_mul S _ _ hS, Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj_mul S _ _ hS]
    simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj, Matrix.mul_sub, Matrix.sub_mul]
  have hs : ‖kmsCommutatorVector (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S ρ)
      (fun p => Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S (A p)) (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S Y)‖ ^ 2 =
      ‖kmsCommutatorVector ρ A Y‖ ^ 2 := by
    rw [kmsCommutatorVector_norm_sq, kmsCommutatorVector_norm_sq]
    simp_rw [hc, partialColumn_kmsNorm_unitary S ρ _ hS hρ]
  nlinarith only [hs,
    norm_nonneg (kmsCommutatorVector (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S ρ)
      (fun p => Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S (A p)) (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S Y)),
    norm_nonneg (kmsCommutatorVector ρ A Y)]

/-- Complex isometric mixing preserves the entire KMS gradient norm,
including non-Hermitian mixed rows. -/
theorem partialColumn_kmsGradient_complexMix [DecidableEq Q]
    (ρ Y : Operator D) (M : P → Q → ℂ) (hm : ComplexClosureFrame M)
    (A : Q → Operator D) :
    ‖kmsCommutatorVector ρ (complexClosureMix M A) Y‖ =
      ‖kmsCommutatorVector ρ A Y‖ := by
  let Z := fun q => thermalSandwich ρ (A q * Y - Y * A q)
  have hc (p : P) :
      thermalSandwich ρ (complexClosureMix M A p * Y - Y * complexClosureMix M A p) =
        complexClosureMix M Z p := by
    simp only [complexClosureMix, Z, Finset.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib,
      Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, thermalSandwich]
  have hi := congrArg Complex.re (hsInner_complexClosureMix M hm Z Z)
  simp only [Complex.re_sum] at hi
  have hs : ‖kmsCommutatorVector ρ (complexClosureMix M A) Y‖ ^ 2 =
      ‖kmsCommutatorVector ρ A Y‖ ^ 2 := by
    rw [kmsCommutatorVector_norm_sq, kmsCommutatorVector_norm_sq]
    simp only [kmsNorm_sq_eq_kmsInner_re_source, ← hsInner_thermalSandwich, hc]
    exact hi
  nlinarith only [hs, norm_nonneg (kmsCommutatorVector ρ (complexClosureMix M A) Y),
    norm_nonneg (kmsCommutatorVector ρ A Y)]

private noncomputable def partialColumn_filterLinear (H : Operator D) (hH : H.IsHermitian) (β : ℝ) :
    Operator D →ₗ[ℂ] Operator D where
  toFun := physicalFilteredProposal H hH β
  map_add' := physicalFilteredProposal_add_linear H hH β
  map_smul' := physicalFilteredProposal_smul H hH β

omit [Fintype P] in
private theorem partialColumn_filter_complexMix (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (M : P → Q → ℂ) (A : Q → Operator D) (p : P) :
    physicalFilteredProposal H hH β (complexClosureMix M A p) =
      complexClosureMix M (fun q => physicalFilteredProposal H hH β (A q)) p := by
  exact map_sum (partialColumn_filterLinear H hH β) (fun q => M p q • A q) Finset.univ |>.trans
    (by simp only [LinearMap.map_smul, partialColumn_filterLinear, LinearMap.coe_mk,
      AddHom.coe_mk, complexClosureMix])

/-- The actual filtered proposals of H in any supplied diagonalizing
basis inherit the explicit Gaussian recovery coefficient. -/
theorem partialColumn_physical_family_recovery [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (S : Operator D) (lam : Fin D → ℝ)
    (hS : Sᴴ * S = 1) (hdiag : H = Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalHamiltonian S lam)
    (U : P → Operator D) (active : P → Fin D → Bool) (ν : P → Fin D → ℝ)
    (β R : ℝ) (hU : ∀ p, (U p)ᴴ * U p = 1)
    (he : ∀ p, PartialColumnEnergy lam (ν p) (U p) (active p))
    (hr : ∀ p j, active p j = true → |ν p j| ≤ R)
    (e : P ≃ P)
    (hadj : ∀ p, (partialColumnPhase (U p) (active p))ᴴ =
      partialColumnPhase (U (e p)) (active (e p)))
    (A : P → Operator D)
    (hA : ∀ p, Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal S (A p) = partialColumnPhase (U p) (active p))
    (Y : Operator D) :
    ‖kmsCommutatorVector (hermGibbs H hH β) A Y‖ ≤
      partialColumnRecoveryConstant β R *
        ‖kmsCommutatorVector (hermGibbs H hH β)
          (fun p => physicalFilteredProposal H hH β (A p)) Y‖ := by
  let V := fun p => partialColumnPhase (U p) (active p)
  let B := fun p => bohrMultiplier lam (fun v => (dllGaussianFilter β v : ℂ)) (V p)
  let Z := Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal S Y
  have hy : Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S Z = Y := Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj_inverse S Y hS
  have ha : A = fun p => Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S (V p) := by
    funext p
    change A p = Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S (partialColumnPhase (U p) (active p))
    rw [← hA p]
    exact (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj_inverse S (A p) hS).symm
  have hb : (fun p => physicalFilteredProposal H hH β (A p)) =
      fun p => Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S (B p) := by
    funext p
    have h := chosenSpectral_physicalFilteredProposal H hH S lam hS hdiag β (A p)
    rw [hA p] at h
    have h' := congrArg (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S) h
    rw [show Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S (Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal S
      (physicalFilteredProposal H hH β (A p))) = physicalFilteredProposal H hH β (A p)
        from Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj_inverse S _ hS] at h'
    exact h'
  rw [hb, ha, hermGibbs_eq_fullPhysicalGibbs_of_diagonalization H hH S lam hS hdiag β, ← hy]
  change ‖kmsCommutatorVector (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S (gibbsDiag lam β))
      (fun p => Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S (V p)) (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S Z)‖ ≤
    partialColumnRecoveryConstant β R *
      ‖kmsCommutatorVector (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S (gibbsDiag lam β))
        (fun p => Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S (B p)) (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S Z)‖
  rw [partialColumn_kmsGradient_unitary S _ Z hS (gibbsDiag_nonneg lam β) V,
    partialColumn_kmsGradient_unitary S _ Z hS (gibbsDiag_nonneg lam β) B]
  exact partialColumn_gaussian_family_recovery lam U active ν β R hU he hr e hadj Z

/-- A common row amplitude and a complex label isometry cancel exactly.
The conclusion uses the original physical family A on both sides. -/
theorem partialColumn_physical_frame_recovery [NeZero D] [DecidableEq Q]
    (H : Operator D) (hH : H.IsHermitian) (S : Operator D) (lam : Fin D → ℝ)
    (hS : Sᴴ * S = 1) (hdiag : H = Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalHamiltonian S lam)
    (U : P → Operator D) (active : P → Fin D → Bool) (ν : P → Fin D → ℝ)
    (β R : ℝ) (hU : ∀ p, (U p)ᴴ * U p = 1)
    (he : ∀ p, PartialColumnEnergy lam (ν p) (U p) (active p))
    (hr : ∀ p j, active p j = true → |ν p j| ≤ R)
    (e : P ≃ P)
    (hadj : ∀ p, (partialColumnPhase (U p) (active p))ᴴ =
      partialColumnPhase (U (e p)) (active (e p)))
    (A : Q → Operator D) (M : P → Q → ℂ) (hm : ComplexClosureFrame M)
    (z : ℂ) (hA : ∀ p, complexClosureMix M A p =
      z • Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S (partialColumnPhase (U p) (active p)))
    (Y : Operator D) :
    ‖kmsCommutatorVector (hermGibbs H hH β) A Y‖ ≤
      partialColumnRecoveryConstant β R *
        ‖kmsCommutatorVector (hermGibbs H hH β)
          (fun q => physicalFilteredProposal H hH β (A q)) Y‖ := by
  let ρ := hermGibbs H hH β
  let B := fun p => Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj S (partialColumnPhase (U p) (active p))
  let QB := fun p => physicalFilteredProposal H hH β (B p)
  let QA := fun q => physicalFilteredProposal H hH β (A q)
  have hb : ∀ p, Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal S (B p) = partialColumnPhase (U p) (active p) :=
    fun p => Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj_leftInverse S _ hS
  have hrec := partialColumn_physical_family_recovery H hH S lam hS hdiag
    U active ν β R hU he hr e hadj B hb Y
  have hmA : complexClosureMix M A = z • B := funext hA
  have hmQ : complexClosureMix M QA = z • QB := by
    funext p
    change complexClosureMix M (fun q => physicalFilteredProposal H hH β (A q)) p = _
    rw [← partialColumn_filter_complexMix H hH β M A p, hA p, physicalFilteredProposal_smul]
    rfl
  have hv := partialColumn_kmsGradient_complexMix ρ Y M hm A
  have hq := partialColumn_kmsGradient_complexMix ρ Y M hm QA
  rw [hmA, kmsCommutatorVector_smul_family, norm_smul] at hv
  rw [hmQ, kmsCommutatorVector_smul_family, norm_smul] at hq
  calc
    _ = ‖z‖ * ‖kmsCommutatorVector ρ B Y‖ := hv.symm
    _ ≤ ‖z‖ * (partialColumnRecoveryConstant β R * ‖kmsCommutatorVector ρ QB Y‖) :=
      mul_le_mul_of_nonneg_left hrec (norm_nonneg z)
    _ = partialColumnRecoveryConstant β R * ‖kmsCommutatorVector ρ QA Y‖ := by
      rw [← hq]; ring

#print axioms partialColumn_physical_frame_recovery

end QuantumAlgorithmResearch.GibbsParentHamiltonian
