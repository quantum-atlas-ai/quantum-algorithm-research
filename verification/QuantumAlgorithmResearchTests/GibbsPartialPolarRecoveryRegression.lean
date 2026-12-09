import QuantumAlgorithmResearch.GibbsParentHamiltonian.PartialPolarPauliCertificate
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Strict consumers of the actual physical partial-polar recovery chain.
The statements below retain the literal coefficient, original Pauli sum,
normalization, exact Gibbs zero line and actual positive gap. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearchTests

variable {D n : ℕ} {P : Type*} [Fintype P]

/-- Empty support is legitimate; invertibility of the filtered row is not
an implicit condition of the construction. -/
example (U : Operator D) (ν : Fin D → ℝ) (β : ℝ) :
    partialColumnPhase U (fun _ => false) = 0 ∧
      (∀ j, partialColumnSingular (fun _ : Fin D => false) ν β j = 0) := by
  constructor
  · simp [partialColumnPhase]
  · intro j
    simp [partialColumnSingular]

/-- The inverse difference bound also compares a positive singular value
with the genuinely zero singular sector. -/
example (m b : ℝ) (hm : 0 < m) (hb : m ≤ b) :
    |(0 : ℝ)⁻¹ - b⁻¹| ≤ m⁻¹ ^ 3 * |(0 : ℝ)^2 - b^2| :=
  partialPolar_inverse_dividedDifference hm (Or.inl rfl) (Or.inr hb)

/-- The user-facing coefficient is literal: no abstract multiplier or
recovery bound is supplied by the consumer. -/
example {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hH : H.IsHermitian) {R : ℝ}
    (C : PartialColumnPauliCertificate n H R P) (β : ℝ)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    ‖kmsCommutatorVector (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ≤
      ((Real.exp (-(β^2*R^2)/8))⁻¹ +
        2 * Real.exp (1/4) * (Real.exp (-(β^2*R^2)/8))⁻¹ ^ 3) *
      ‖kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ := by
  exact C.gradient_recovery hH β Y

/-- At beta zero the certificate remains valid without dividing by beta. -/
example {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hH : H.IsHermitian) {R : ℝ}
    (C : PartialColumnPauliCertificate n H R P) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    ‖kmsCommutatorVector (hermGibbs H hH 0) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ≤
      (1 + 2 * Real.exp (1/4)) *
      ‖kmsCommutatorVector (hermGibbs H hH 0)
        (fun p => physicalFilteredProposal H hH 0 (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ := by
  simpa only [partialColumnRecoveryConstant, zero_pow (by decide : 2≠0), zero_mul,
    neg_zero, zero_div, Real.exp_zero, inv_one, one_pow, mul_one] using C.gradient_recovery hH 0 Y

/-- Original 3n proposal sum, actual Gibbs metric and exact 1/(6n) factor. -/
example (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hH : H.IsHermitian) {R : ℝ}
    (C : PartialColumnPauliCertificate n H R P) (β : ℝ)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 / (6 * (n : ℝ))) * (∑ p : Fin n × Fin 3,
      (kmsInner (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)).re) ≤
      partialColumnRecoveryConstant β R ^ 2 *
        physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
          (thermalSandwich (hermGibbs H hH β) Y) := by
  simpa only [kmsCommutatorVector_norm_sq, kmsNorm_sq_eq_kmsInner_re_source] using
    C.energy_coercivity hn hH β Y

/-- Both directions of the exact zero-energy characterization, on every
complex physical matrix and with the original normalized source. -/
example (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hH : H.IsHermitian) {R : ℝ}
    (C : PartialColumnPauliCertificate n H R P) (β : ℝ)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) :=
  C.zero_iff hn hH β X

/-- This is the actual smallest positive eigenvalue, without a gap premise. -/
example (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hH : H.IsHermitian) {R : ℝ}
    (C : PartialColumnPauliCertificate n H R P) (β : ℝ) :
    0 < physicalLocalPauliDllPlainPositiveGap n H hH β :=
  C.actual_positive_gap hn hH β

end QuantumAlgorithmResearchTests
