import QuantumAlgorithmResearch.GibbsParentHamiltonian.GeneralDllDampedSpectrum
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap


/-!
# Strict independent consumers of the general damped DLL kernel and spectrum

This regression is written as an independent strict consumer of
`GeneralDllDampedKernel` / `GeneralDllDampedSpectrum` (and the existing gap
object of `PhysicalDllGap`), not by their original proof author. It

* restates the full literal theorem types of every main endpoint with the
  original `3n` normalized local-Pauli proposals, the same Gibbs state, the
  complex operator space, arbitrary Hermitian `H`, `n > 0`, `β > 0`, and
  *no* commutativity, high-temperature, assumed-kernel or assumed-gap
  hypothesis;
* consumes the raw physical damped source by unfolding definitions only far
  enough to state the literal finite proposal sum, with the Gaussian filter
  and sech phase kernel written out explicitly;
* covers a generic finite source with colliding labels at a repeated Bohr
  frequency whose complete frequency group cancels (`A 1 = -A 0`) while the
  individual parent factors are nonzero, for every `X`;
* covers the completely degenerate Hamiltonian `H = 0`, an arbitrary complex
  non-Hermitian multiple of the Gibbs square root, a concrete Hermitian
  Hamiltonian with genuinely nonzero imaginary matrix entries on
  `localPauliDimension 1`, and the actual local-Pauli `Y`;
* checks the `n = 0` boundary: the `3n` source is empty, the parent operator
  is zero, and the existing actual gap object is `0` there (a positive gap
  at `n = 0` would be false).
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

section LiteralRestatements

/-- Literal type of the main energy endpoint: the zero-energy space of the
complete physical damped DLL source with the original normalized `3n`
local-Pauli proposals is exactly the Gibbs square-root line. -/
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) :=
  physicalLocalPauliDllDampedEnergy_eq_zero_iff hn H hH hβ X

/-- Literal type of the strict off-line positivity, again for every `X`. -/
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : ¬ ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β)) :
    0 < physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalLocalPauliDllDampedEnergy_pos_off_gibbs hn H hH hβ X hX

/-- Literal type of the parent-operator kernel endpoint. -/
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) :=
  physicalLocalPauliDllDampedParentOp_eq_zero_iff hn H hH hβ X

/-- Literal type of the kernel-submodule form of the same endpoint. -/
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    LinearMap.ker (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) =
      Submodule.span ℂ {CFC.sqrt (hermGibbs H hH β)} :=
  physicalLocalPauliDllDampedParentOp_ker hn H hH hβ

/-- Literal type of the generic finite-source equivalence with repeated Bohr
frequencies retained, for an arbitrary label type and an arbitrary state. -/
example {D : ℕ} {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β) (ρ : Operator D)
    (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    (dllGaussianDampedForm β ρ ν A X).re = 0 ↔
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν A X).re = 0 :=
  dllGaussianDampedForm_re_eq_zero_iff_ckgSourcePlainForm_re_eq_zero hβ ρ ν A X

/-- Literal type of the physical per-proposal energy equivalence for an
arbitrary proposal family over an arbitrary Hermitian `H`. -/
example {D : ℕ} {P : Type*} [Fintype P] (H : Operator D) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (A : P → Operator D) (X : Operator D) :
    physicalDllDampedEnergy H hH β A X = 0 ↔
      physicalCkgPlainEnergy H hH β A X = 0 :=
  physicalDllDampedEnergy_eq_zero_iff_physicalCkgPlainEnergy_eq_zero H hH hβ A X

/-- Literal type of the strict positivity of the existing actual gap object. -/
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    0 < physicalLocalPauliDllDampedPositiveGap n H hH β :=
  physicalLocalPauliDllDampedPositiveGap_pos hn H hH hβ

/-- Literal type of gap attainment by a strictly positive eigenvalue. -/
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    ∃ i : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i ∧
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i =
        physicalLocalPauliDllDampedPositiveGap n H hH β :=
  physicalLocalPauliDllDampedPositiveGap_attained hn H hH hβ

/-- Literal type of the complete `FormGapAtLeast` coercivity at the actual gap. -/
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) (physicalLocalPauliDllDampedPositiveGap n H hH β) :=
  physicalLocalPauliDllDampedPositiveGap_formGap hn H hH hβ

/-- Literal type of the eigenvalue-level form-gap bound (no sign hypotheses on
`β` or `r` in the source statement). -/
example {n : ℕ} (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β r : ℝ)
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) r)
    (i : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hi : 0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i) :
    r ≤ Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i :=
  physicalLocalPauliDllDamped_eigenvalues_ge_formGap H hH β r hgap i hi

/-- Literal type of the lift of an arbitrary form-gap bound to the actual
minimum positive spectrum. -/
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) (r : ℝ)
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) r) :
    r ≤ physicalLocalPauliDllDampedPositiveGap n H hH β :=
  physicalLocalPauliDllDampedPositiveGap_ge_formGap hn H hH hβ r hgap

/-- Literal type of the HS-unit Gibbs-orthogonal eigenoperator attaining the
actual damped gap. -/
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    ∃ X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X = 1 ∧
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0 ∧
      physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
        (physicalLocalPauliDllDampedPositiveGap n H hH β : ℂ) • X :=
  physicalLocalPauliDllDamped_gap_hsUnit_eigenoperator hn H hH hβ

end LiteralRestatements

section RawSource

/-- The raw Gaussian filter of the physical source, written out literally. -/
theorem gddr_dllGaussianFilter_literal (β ν : ℝ) :
    dllGaussianFilter β ν = Real.exp (-(β ^ 2 * ν ^ 2) / 8) := rfl

set_option maxHeartbeats 1000000 in
/-- The physical damped DLL energy of the complete original `3n` source,
unfolded by definitions only: a literal finite sum over the `3n` proposal
labels, each proposal itself the normalized local Pauli matrix, with the full
`D²` Bohr-component double sum, the Gaussian filter weights and the sech
phase kernel `1 / (2 cosh (β ν / 4))` all explicit. -/
theorem gddr_physicalDllDampedEnergy_raw_sum {n : ℕ}
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
      ∑ p : Fin n × Fin 3, Complex.re
        (∑ a : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
          ∑ b : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
          Complex.ofReal
            (Real.exp (-(β ^ 2 * hermPhysicalBohrFrequencies H hH a ^ 2) / 8) *
             Real.exp (-(β ^ 2 * hermPhysicalBohrFrequencies H hH b ^ 2) / 8) *
             (1 / (2 * Real.cosh (β * (hermPhysicalBohrFrequencies H hH a -
               hermPhysicalBohrFrequencies H hH b) / 4)))) *
            Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (hermGibbs H hH β)
              (hermPhysicalBohrFamily H hH (Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale n • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) a) X)
              (parentFactor (hermGibbs H hH β)
              (hermPhysicalBohrFamily H hH (Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale n • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) b) X)) := by
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold dllGaussianDampedForm Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm dllGaussianFilter Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli
  dsimp only

end RawSource

section CollidingLabels

/-- The colliding-label source: two labels at one common Bohr frequency whose
components are negatives of each other. -/
noncomputable def gddrColliding : Fin 2 → Operator 2 :=
  fun a => if a = 0 then matUnit 0 1 (1 : ℂ) else -(matUnit 0 1 (1 : ℂ))

/-- The complete frequency group cancels, so the CKG plain source form
vanishes for *every* `X`, by the existing grouped characterization: the
correct grouped sum is zero, and this must not be read as each separate
parent factor being zero. -/
theorem gddr_collidingLabels_ckgPlain_zero {β : ℝ} (hβ : 0 < β) (X : Operator 2) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (1 : Operator 2) (fun _ : Fin 2 => (0 : ℝ)) gddrColliding X).re = 0 := by
  apply (ckgSourcePlainForm_eq_zero_iff_frequencyGroups hβ (1 : Operator 2)
    (fun _ : Fin 2 => (0 : ℝ)) gddrColliding X).mpr
  intro v
  have hgrp : ckgFrequencyGroup (fun _ : Fin 2 => (0 : ℝ)) gddrColliding v = 0 := by
    unfold ckgFrequencyGroup
    rw [Fin.sum_univ_two]
    split_ifs <;> simp [gddrColliding]
  rw [hgrp, Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_zero]

/-- Via the unrestricted kernel, the damped DLL form of the same colliding
source also vanishes for every `X`. -/
theorem gddr_collidingLabels_damped_zero {β : ℝ} (hβ : 0 < β) (X : Operator 2) :
    (dllGaussianDampedForm β (1 : Operator 2) (fun _ : Fin 2 => (0 : ℝ)) gddrColliding X).re = 0 :=
  dllGaussianDampedForm_re_eq_zero_of_ckgSourcePlainForm hβ (1 : Operator 2)
    (fun _ : Fin 2 => (0 : ℝ)) gddrColliding X (gddr_collidingLabels_ckgPlain_zero hβ X)

/-- The individual parent factors of the colliding labels are *not* zero at a
concrete `X`: the vanishing above is genuine cancellation inside the
frequency group, not componentwise vanishing. -/
theorem gddr_parentFactor_matUnit_ne_zero :
    parentFactor (1 : Operator 2) (matUnit 0 1 (1 : ℂ)) (matUnit 1 0 (1 : ℂ)) ≠ 0 := by
  intro h
  have e : (parentFactor (1 : Operator 2) (matUnit 0 1 (1 : ℂ))
      (matUnit 1 0 (1 : ℂ))) 0 0 = 0 := by rw [h]; rfl
  rw [parentFactor_apply] at e
  unfold sharp flat fourthRoot at e
  rw [CFC.sqrt_one, CFC.sqrt_one] at e
  simp only [Matrix.mul_one, Matrix.one_mul, inv_one] at e
  simp only [Matrix.mul_apply, matUnit_apply, Matrix.sub_apply] at e
  simp at e

theorem gddr_collidingLabels_components_nonzero :
    parentFactor (1 : Operator 2) (gddrColliding 0) (matUnit 1 0 (1 : ℂ)) ≠ 0 ∧
      parentFactor (1 : Operator 2) (gddrColliding 1) (matUnit 1 0 (1 : ℂ)) ≠ 0 := by
  have h0 : gddrColliding 0 = matUnit 0 1 (1 : ℂ) := by simp [gddrColliding]
  have h1 : gddrColliding 1 = -(matUnit 0 1 (1 : ℂ)) := by simp [gddrColliding]
  refine ⟨h0 ▸ gddr_parentFactor_matUnit_ne_zero, ?_⟩
  rw [h1, Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_neg]
  intro h
  exact gddr_parentFactor_matUnit_ne_zero (neg_eq_zero.mp h)

/-- Combined witness: at one concrete `X` both energies vanish while a
component parent factor is nonzero. -/
example {β : ℝ} (hβ : 0 < β) :
    (dllGaussianDampedForm β (1 : Operator 2) (fun _ : Fin 2 => (0 : ℝ)) gddrColliding
        (matUnit 1 0 (1 : ℂ))).re = 0 ∧
      parentFactor (1 : Operator 2) (gddrColliding 0) (matUnit 1 0 (1 : ℂ)) ≠ 0 :=
  ⟨gddr_collidingLabels_damped_zero hβ _, gddr_collidingLabels_components_nonzero.1⟩

end CollidingLabels

section ConcreteHamiltonians

/-- The actual local-Pauli `Y` at site zero of one qubit is a concrete
Hermitian Hamiltonian, by the existing API. -/
theorem gddr_localPauliY_gap_pos {β : ℝ} (hβ : 0 < β) :
    0 < physicalLocalPauliDllDampedPositiveGap 1 (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY 1 0)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_isHermitian 1 0) β :=
  physicalLocalPauliDllDampedPositiveGap_pos (by norm_num) _ _ hβ

/-- The unrestricted kernel endpoint at the actual local-Pauli `Y`. -/
example {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    physicalDllDampedParentOp (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY 1 0) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_isHermitian 1 0) β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY 1 0) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_isHermitian 1 0) β) :=
  physicalLocalPauliDllDampedParentOp_eq_zero_iff (by norm_num) _ _ hβ X

/-- An explicit concrete Hermitian `2 × 2` Hamiltonian on one qubit with
genuinely nonzero imaginary matrix entries (the Pauli-`Y` pattern, written
out literally in the computational basis of `localPauliDimension 1`). -/
noncomputable def gddrImaginaryH : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1) :=
  Matrix.of fun i j =>
    if i.val = 1 ∧ j.val = 0 then (Complex.I : ℂ)
    else if i.val = 0 ∧ j.val = 1 then (-(Complex.I : ℂ)) else 0

theorem gddrImaginaryH_isHermitian : gddrImaginaryH.IsHermitian := by
  have h2 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1 = 2 := by
    simp [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim_eq_two_pow]
  refine Matrix.IsHermitian.ext ?_
  intro i j
  simp only [gddrImaginaryH, Matrix.of_apply]
  have hi : i.val < 2 := h2 ▸ i.isLt
  have hj : j.val < 2 := h2 ▸ j.isLt
  interval_cases i.val <;> interval_cases j.val <;> simp

/-- A genuinely non-real entry: the `(0,1)` entry is purely imaginary. -/
theorem gddrImaginaryH_nonreal_entry : (gddrImaginaryH 0 1).im ≠ 0 := by
  simp [gddrImaginaryH, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim_eq_two_pow]

/-- The full damped endpoint family at the concrete imaginary Hermitian
Hamiltonian: strictly positive attained gap and the Gibbs square-root line. -/
theorem gddrImaginaryH_gap_pos {β : ℝ} (hβ : 0 < β) :
    0 < physicalLocalPauliDllDampedPositiveGap 1 gddrImaginaryH
      gddrImaginaryH_isHermitian β :=
  physicalLocalPauliDllDampedPositiveGap_pos (by norm_num) _ _ hβ

theorem gddrImaginaryH_hsUnit_eigenoperator {β : ℝ} (hβ : 0 < β) :
    ∃ X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1),
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X = 1 ∧
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs gddrImaginaryH gddrImaginaryH_isHermitian β)) X = 0 ∧
      physicalDllDampedParentOp gddrImaginaryH gddrImaginaryH_isHermitian β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X =
        (physicalLocalPauliDllDampedPositiveGap 1 gddrImaginaryH
          gddrImaginaryH_isHermitian β : ℂ) • X :=
  physicalLocalPauliDllDamped_gap_hsUnit_eigenoperator (by norm_num) _ _ hβ

end ConcreteHamiltonians

section DegenerateAndBoundary

/-- A completely degenerate Hamiltonian `H = 0` still has the full kernel
endpoint: zero energy exactly on the Gibbs square-root line of the maximally
mixed Gibbs state. -/
example {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    physicalDllDampedEnergy (0 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))
        Matrix.isHermitian_zero β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt
        (hermGibbs (0 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) Matrix.isHermitian_zero β) :=
  physicalLocalPauliDllDampedEnergy_eq_zero_iff (by norm_num) _ _ hβ X

/-- The degenerate `H = 0` parent has a strictly positive attained gap. -/
theorem gddr_degenerateZeroH_gap_pos {β : ℝ} (hβ : 0 < β) :
    0 < physicalLocalPauliDllDampedPositiveGap 1
      (0 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) Matrix.isHermitian_zero β :=
  physicalLocalPauliDllDampedPositiveGap_pos (by norm_num) _ _ hβ

/-- An arbitrary non-Hermitian complex multiple of the Gibbs square root —
here `(1 + i) • σ^{1/2}` — has zero damped energy. -/
theorem gddr_complexMultiple_energy_zero {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        ((1 + Complex.I) • CFC.sqrt (hermGibbs H hH β)) = 0 :=
  (physicalLocalPauliDllDampedEnergy_eq_zero_iff hn H hH hβ _).mpr ⟨1 + Complex.I, rfl⟩

/-- The `n = 0` boundary: the `3n` source is empty, so the physical damped
energy vanishes identically for every `X`. -/
theorem gddr_emptySource_energy_zero (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0))
    (hH : H.IsHermitian) (β : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) :
    physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 0) X = 0 := by
  refine Finset.sum_eq_zero ?_
  intro p _
  exact Fin.elim0 p.1

/-- The `n = 0` boundary parent operator is the zero map. -/
theorem gddr_emptySource_parentOp_zero (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0))
    (hH : H.IsHermitian) (β : ℝ) :
    physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 0) = 0 := by
  simp [physicalDllDampedParentOp]

/-- The existing actual gap object is `0` at `n = 0`, and a positive gap
there would be false: the honest boundary is the empty-source gap zero, not
an illegal positive gap. -/
theorem gddr_zeroSites_gap_eq_zero (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0))
    (hH : H.IsHermitian) (β : ℝ) :
    physicalLocalPauliDllDampedPositiveGap 0 H hH β = 0 ∧
      ¬ 0 < physicalLocalPauliDllDampedPositiveGap 0 H hH β :=
  ⟨physicalLocalPauliDllDampedPositiveGap_zero_sites H hH β, by
    intro h
    rw [physicalLocalPauliDllDampedPositiveGap_zero_sites H hH β] at h
    exact lt_irrefl 0 h⟩

end DegenerateAndBoundary

#print axioms physicalLocalPauliDllDampedEnergy_eq_zero_iff
#print axioms physicalLocalPauliDllDampedEnergy_pos_off_gibbs
#print axioms physicalLocalPauliDllDampedParentOp_eq_zero_iff
#print axioms physicalLocalPauliDllDampedParentOp_ker
#print axioms dllGaussianDampedForm_re_eq_zero_iff_ckgSourcePlainForm_re_eq_zero
#print axioms dllGaussianDampedForm_re_eq_zero_of_ckgSourcePlainForm
#print axioms physicalDllDampedEnergy_eq_zero_iff_physicalCkgPlainEnergy_eq_zero
#print axioms physicalLocalPauliDllDampedPositiveGap_pos
#print axioms physicalLocalPauliDllDampedPositiveGap_attained
#print axioms physicalLocalPauliDllDampedPositiveGap_formGap
#print axioms physicalLocalPauliDllDamped_eigenvalues_ge_formGap
#print axioms physicalLocalPauliDllDampedPositiveGap_ge_formGap
#print axioms physicalLocalPauliDllDamped_gap_hsUnit_eigenoperator
#print axioms physicalLocalPauliDllDampedPositiveGap_zero_sites
#print axioms sourceEigenoperator_hsInner_self
#print axioms gddr_dllGaussianFilter_literal
#print axioms gddr_physicalDllDampedEnergy_raw_sum
#print axioms gddr_collidingLabels_ckgPlain_zero
#print axioms gddr_collidingLabels_damped_zero
#print axioms gddr_collidingLabels_components_nonzero
#print axioms gddr_localPauliY_gap_pos
#print axioms gddrImaginaryH_isHermitian
#print axioms gddrImaginaryH_nonreal_entry
#print axioms gddrImaginaryH_gap_pos
#print axioms gddrImaginaryH_hsUnit_eigenoperator
#print axioms gddr_degenerateZeroH_gap_pos
#print axioms gddr_complexMultiple_energy_zero
#print axioms gddr_emptySource_energy_zero
#print axioms gddr_emptySource_parentOp_zero
#print axioms gddr_zeroSites_gap_eq_zero
