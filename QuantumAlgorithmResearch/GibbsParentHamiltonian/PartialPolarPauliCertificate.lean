import QuantumAlgorithmResearch.GibbsParentHamiltonian.PartialPolarPhysicalRecovery
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.FullPhysicalSource
import Qatlib.Concepts.GibbsSource.SourceForms.FullUnitaryTransport
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceNonzero
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourcePositiveGap


/-!
# Original-Pauli consequences of an explicit partial-column certificate

The certificate consists only of a diagonalizing basis, a complex isometry
of the original 3n proposal labels, supported unitary columns, their actual
energy differences and a common frequency radius. No commutator, kernel,
gap or parent comparison is stored in it. The recovery, exact Gibbs kernel
and positivity of the actual DLL gap are proved below.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ} {P : Type*} [Fintype P]

/-- Concrete algebraic data for the complete original physical Pauli family.
The radius controls each active column separately, so the certificate does
not assume a bounded number of total Bohr frequencies. -/
structure PartialColumnPauliCertificate
    (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (R : ℝ)
    (P : Type*) [Fintype P] where
  basis : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)
  energies : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ
  unitary : basisᴴ * basis = 1
  diagonalizes : H = Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalHamiltonian basis energies
  columns : P → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)
  active : P → Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → Bool
  frequencies : P → Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ
  columns_unitary : ∀ p, (columns p)ᴴ * columns p = 1
  column_energy : ∀ p, PartialColumnEnergy energies (frequencies p) (columns p) (active p)
  radius : ∀ p j, active p j = true → |frequencies p j| ≤ R
  adjoint : P ≃ P
  adjoint_closed : ∀ p, (partialColumnPhase (columns p) (active p))ᴴ =
    partialColumnPhase (columns (adjoint p)) (active (adjoint p))
  mix : P → (Fin n × Fin 3) → ℂ
  isometry : ComplexClosureFrame mix
  amplitude : ℂ
  original_rows : ∀ p, complexClosureMix mix (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) p =
    amplitude • Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj basis (partialColumnPhase (columns p) (active p))

/-- Complete raw-Pauli gradient recovery, proved from concrete data and
valid for every finite real beta. -/
theorem PartialColumnPauliCertificate.gradient_recovery
    {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hH : H.IsHermitian) {R : ℝ}
    (C : PartialColumnPauliCertificate n H R P) (β : ℝ)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    ‖kmsCommutatorVector (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ≤
      partialColumnRecoveryConstant β R *
        ‖kmsCommutatorVector (hermGibbs H hH β)
          (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ :=
  partialColumn_physical_frame_recovery H hH C.basis C.energies C.unitary C.diagonalizes
    C.columns C.active C.frequencies β R C.columns_unitary C.column_energy C.radius
    C.adjoint C.adjoint_closed (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) C.mix C.isometry C.amplitude C.original_rows Y

/-- The actual normalized DLL energy has the original proposal and half-time
normalization 1/(6n), on every complex physical input in Gibbs coordinates. -/
theorem PartialColumnPauliCertificate.energy_coercivity
    (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hH : H.IsHermitian) {R : ℝ}
    (C : PartialColumnPauliCertificate n H R P) (β : ℝ)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 / (6 * (n : ℝ))) *
        ‖kmsCommutatorVector (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ^ 2 ≤
      partialColumnRecoveryConstant β R ^ 2 *
        physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
          (thermalSandwich (hermGibbs H hH β) Y) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (C.gradient_recovery hH β Y) 2
  rw [mul_pow] at h
  rw [physicalDllPlainEnergy_eq_filteredGradient hn,
    physicalPauliFilteredGradient_eq_kmsCommutatorVector_norm_sq]
  have hscale : 0 ≤ 1 / (6 * (n : ℝ)) := by positivity
  exact (mul_le_mul_of_nonneg_left h hscale).trans_eq (by ring)

/-- Recover the scalar commutant of the entire original Pauli family from
the actual one-time Gaussian-filtered commutant. -/
theorem PartialColumnPauliCertificate.filtered_commutant
    (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hH : H.IsHermitian) {R : ℝ}
    (C : PartialColumnPauliCertificate n H R P) (β : ℝ)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hc : ∀ p, physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y =
      Y * physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    ∃ c : ℂ, Y = c • 1 := by
  let ρ := hermGibbs H hH β
  have hq : ‖kmsCommutatorVector ρ
      (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ^ 2 = 0 := by
    rw [kmsCommutatorVector_norm_sq]
    simp only [hc, sub_self, kmsNorm, kmsInner, Matrix.conjTranspose_zero, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, Real.sqrt_zero, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero]
  have hq0 : ‖kmsCommutatorVector ρ
      (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ = 0 :=
    eq_zero_of_pow_eq_zero hq
  have hb := C.gradient_recovery hH β Y
  change ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ≤ _ at hb
  rw [hq0, mul_zero] at hb
  have hb0 := le_antisymm hb (norm_nonneg (kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y))
  have hs : (∑ p, kmsNorm ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2) = 0 := by
    rw [← kmsCommutatorVector_norm_sq, hb0]; norm_num
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun p (_ : p ∈ (Finset.univ : Finset (Fin n × Fin 3))) =>
      sq_nonneg (kmsNorm ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)))).mp hs
  have hbare (p : Fin n × Fin 3) : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y = Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p := by
    apply sub_eq_zero.mp
    apply (kmsNorm_eq_zero_iff (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β) _).mp
    exact eq_zero_of_pow_eq_zero (hterm p (Finset.mem_univ p))
  apply Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli_commutant_scalar hn Y
  intro p
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli, Matrix.mul_smul, Matrix.smul_mul, hbare p]

/-- The true complete normalized DLL parent has exactly one Gibbs zero
direction, with no assumed kernel or spectral-gap premise. -/
theorem PartialColumnPauliCertificate.zero_iff
    (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hH : H.IsHermitian) {R : ℝ}
    (C : PartialColumnPauliCertificate n H R P) (β : ℝ)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) :=
  physicalLocalPauliDllPlainEnergy_eq_zero_iff_of_filteredComm hn H hH β
    (C.filtered_commutant hn hH β) X

/-- Positivity of the actual smallest positive DLL gap, for each finite
Hamiltonian with the certificate and every real beta. This is not an
absolute lower bound uniform in the number of qubits. -/
theorem PartialColumnPauliCertificate.actual_positive_gap
    (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hH : H.IsHermitian) {R : ℝ}
    (C : PartialColumnPauliCertificate n H R P) (β : ℝ) :
    0 < physicalLocalPauliDllPlainPositiveGap n H hH β := by
  have hk (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
      (hx : physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0) :
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
    apply (C.zero_iff hn hH β X).mp
    rw [physicalDllPlainEnergy_eq_parentOp, hx]
    simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  have hs := physicalDllPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  have hp := physicalDllPlainParentOp_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  have hne := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceMap_ne_zero_of_kernel_scalar_line (one_lt_localPauliDimension hn) _ _ hk
  exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_pos _ _ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_of_nonneg_ne_zero _ hs hp hne)

#print axioms PartialColumnPauliCertificate.gradient_recovery
#print axioms PartialColumnPauliCertificate.zero_iff
#print axioms PartialColumnPauliCertificate.actual_positive_gap

end QuantumAlgorithmResearch.GibbsParentHamiltonian
