import QuantumAlgorithmResearch.GibbsParentHamiltonian.DllDampedKernelGeneral
import QuantumAlgorithmResearch.GibbsParentHamiltonian.DllDampedGapGeneral
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap


/-! Strict independent consumers for the delivered commuting-free damped DLL
kernel module (file `DllDampedKernelGeneral.lean`).

Every statement below restates the delivered theorem with its full literal
type before consuming it: the exact zero-energy line, the actual parent
operator kernel, and the pointwise off-line positivity of the *actual*
damped DLL energy for arbitrary Hermitian Hamiltonians, arbitrary positive
site number `n`, arbitrary positive inverse temperature and arbitrary
complex `X`, with no commutation premise of any kind. The genuinely
noncommuting one-site Hamiltonian `H = X + Z` proves the old
conjugate-commuting premise fails there (`¬ Commute H (P * H * P)` with the
commutator computed to a nonzero multiple of `X * Z`), and the new
unconditional damped conclusions are nevertheless consumed for that same
`H` at every `β > 0`. A repeated equal-frequency family `A₀ = A, A₁ = -A`,
`ν ≡ 0` exhibits genuine group cancellation: the whole damped and plain
source forms vanish for arbitrary `A`, `X`, `ρ` while an individual parent
factor is proved nonzero at a concrete instance. Negative controls show the
kernel claim cannot hold for arbitrary finite proposal families: the empty
family, the all-zero family and the `n = 0` family all give identically zero
damped energy for every `X`. No quantitative gap is claimed; the general
`DllDampedGapGeneral` endpoints are not consumed here. -/

open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsDllDampedGeneralRegression

variable {D : ℕ} {ι : Type*} [Fintype ι]

/-! ## 1. The literal arbitrary-Hamiltonian damped kernel theorems -/

/-- Check 1a: the full literal zero-energy equivalence of the actual damped
DLL energy for arbitrary Hermitian `H`, `n > 0`, `β > 0` and arbitrary
complex `Y`. No commutation premise occurs in the statement. -/
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y = 0 ↔
      ∃ c : ℂ, Y = c • CFC.sqrt (hermGibbs H hH β) :=
  physicalLocalPauliDllDampedEnergy_eq_zero_iff hn H hH hβ Y

/-- Check 1b: the literal actual parent-operator kernel, again without any
commutation premise. -/
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y = 0 ↔
      ∃ c : ℂ, Y = c • CFC.sqrt (hermGibbs H hH β) :=
  physicalLocalPauliDllDampedParentOp_eq_zero_iff hn H hH hβ Y

/-- Check 1c: the literal kernel-submodule statement for the actual damped
parent operator. -/
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    LinearMap.ker (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) =
      Submodule.span ℂ {CFC.sqrt (hermGibbs H hH β)} :=
  physicalLocalPauliDllDampedParentOp_ker hn H hH hβ

/-- Check 1d: the literal pointwise off-line positivity. It is a pointwise
assertion for arbitrary complex `Y` off the Gibbs line, not a uniform
spectral gap, and needs no commutation premise. -/
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hY : ¬ ∃ c : ℂ, Y = c • CFC.sqrt (hermGibbs H hH β)) :
    0 < physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y :=
  physicalLocalPauliDllDampedEnergy_pos_off_gibbs hn H hH hβ Y hY

/-- Check 1e: zero actual damped DLL energy forces the complete CKG plain
energy to vanish term by term, for an arbitrary finite family of proposals
and arbitrary Hermitian `H`, with no commutativity hypothesis. -/
example (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A : ι → Operator D) (Y : Operator D)
    (hzero : physicalDllDampedEnergy H hH β A Y = 0) :
    physicalCkgPlainEnergy H hH β A Y = 0 :=
  physicalCkgPlainEnergy_eq_zero_of_dllDamped_eq_zero H hH hβ A Y hzero

/-- Check 1f: the general finite-source zero equivalence between the damped
DLL form and the complete CKG plain form, for arbitrary (possibly repeated)
frequencies `ν`, arbitrary components `A`, arbitrary state `ρ` and arbitrary
`X`. No frequency injectivity assumption occurs. -/
example {β : ℝ} (hβ : 0 < β) (ρ : Operator D) (ν : ι → ℝ)
    (A : ι → Operator D) (X : Operator D) :
    (dllGaussianDampedForm β ρ ν A X).re = 0 ↔
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν A X).re = 0 :=
  dllGaussianDampedForm_re_eq_zero_iff_ckgSourcePlainForm_re_eq_zero hβ ρ ν A X

/-! ## 2. The one-site genuinely noncommuting Hamiltonian `H = X + Z` -/

private noncomputable def pX : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1) := Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0)

private noncomputable def pZ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1) := Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)

private theorem pX_mul : pX * pX = 1 := Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 (0, 0)

private theorem pZ_mul : pZ * pZ = 1 := Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 (0, 2)

private theorem pZ_pX : pZ * pX = -(pX * pZ) := by
  simpa [pX, pZ] using Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_mul_X 1 0

/-- A square-zero-degenerate involution is impossible: `M * M = 1` and
`M = 0` force `det 1 = det 0`, i.e. `1 = 0` in the base ring. -/
private theorem involution_ne_zero [Nonempty (Fin D)] {M : Operator D}
    (hM : M * M = 1) (h0 : M = 0) : False := by
  obtain ⟨i⟩ := ‹Nonempty (Fin D)›
  have h1 : (1 : Operator D) = 0 := by rw [← hM, h0, zero_mul]
  have h2 := congrArg (fun M : Operator D => M i i) h1
  simp at h2

private theorem pX_ne_zero : pX ≠ 0 := fun h => involution_ne_zero pX_mul h

private theorem pZ_ne_zero : pZ ≠ 0 := fun h => involution_ne_zero pZ_mul h

private theorem pX_pZ_ne_zero : pX * pZ ≠ 0 := by
  intro h
  have hX : pX = 0 := by
    have h1 : pX * pZ * pZ = 0 := by rw [h, zero_mul]
    rwa [Matrix.mul_assoc, pZ_mul, Matrix.mul_one] at h1
  exact pX_ne_zero hX

theorem xz_hermitian : (pX + pZ).IsHermitian :=
  (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 0)).add (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 2))

/-- The conjugate `P * H * P` of `H = X + Z` by the local Pauli `P = X` is
exactly `X - Z`. -/
theorem xz_conjugate : pX * (pX + pZ) * pX = pX - pZ := by
  have e1 : (pX + pZ) * pX = 1 + pZ * pX := by
    rw [Matrix.add_mul, pX_mul]
  have e2 : pX * (pZ * pX) = -pZ := by
    rw [pZ_pX, Matrix.mul_neg, ← Matrix.mul_assoc, pX_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc, e1, Matrix.mul_add, Matrix.mul_one, e2, sub_eq_add_neg]

/-- The commutator of `H = X + Z` with its local conjugate `P * H * P` is
exactly `-(4 : ℂ) • (X * Z)`, a nonzero multiple of `X * Z`. -/
theorem xz_conj_comm :
    (pX + pZ) * (pX * (pX + pZ) * pX) - pX * (pX + pZ) * pX * (pX + pZ)
      = -(4 : ℂ) • (pX * pZ) := by
  have h1 : (pX + pZ) * (pX - pZ) = -(2 : ℂ) • (pX * pZ) := by
    rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, pX_mul, pZ_mul, pZ_pX]
    module
  have h2 : (pX - pZ) * (pX + pZ) = (2 : ℂ) • (pX * pZ) := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, pX_mul, pZ_mul, pZ_pX]
    module
  rw [xz_conjugate, h1, h2]
  module

/-- Check 2a: the old conjugate-commuting premise genuinely fails at the
local Pauli `P = X`: `¬ Commute H (P * H * P)` with the commutator computed
above. -/
theorem xz_not_conjugateCommute :
    ¬ Commute (pX + pZ) (pX * (pX + pZ) * pX) := by
  intro hc
  have hd := xz_conj_comm
  rw [hc, sub_self] at hd
  have h4 : pX * pZ = 0 :=
    (smul_eq_zero.mp hd.symm).resolve_left (by norm_num)
  exact pX_pZ_ne_zero h4

/-- Check 2b: the full old-style local premise `∀ p, Commute H (Pₚ * H * Pₚ)`
fails for `H = X + Z`, so the previous commuting theorems are inapplicable
here. -/
theorem xz_not_oldLocalPremise :
    ¬ ∀ p : Fin 1 × Fin 3,
      Commute (pX + pZ) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * (pX + pZ) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p) :=
  fun h => xz_not_conjugateCommute (h (0, 0))

/-- Check 2c: the new unconditional damped zero-energy equivalence consumed
for the genuinely noncommuting `H = X + Z` at *every* `β > 0`, with no
conditional `hcomm`. -/
example {β : ℝ} (hβ : 0 < β) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    physicalDllDampedEnergy (pX + pZ) xz_hermitian β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) Y = 0 ↔
      ∃ c : ℂ, Y = c • CFC.sqrt (hermGibbs (pX + pZ) xz_hermitian β) :=
  physicalLocalPauliDllDampedEnergy_eq_zero_iff (by norm_num) _ xz_hermitian hβ Y

/-- Check 2d: the Gibbs square root itself has exactly zero actual damped
energy for the genuinely noncommuting `H = X + Z`, unconditionally. -/
example {β : ℝ} (hβ : 0 < β) :
    physicalDllDampedEnergy (pX + pZ) xz_hermitian β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1)
        (CFC.sqrt (hermGibbs (pX + pZ) xz_hermitian β)) = 0 :=
  (physicalLocalPauliDllDampedEnergy_eq_zero_iff (by norm_num) _ xz_hermitian hβ _).mpr
    ⟨1, (one_smul ℂ _).symm⟩

/-- Check 2e: the actual damped parent kernel for the genuinely
noncommuting `H = X + Z` is exactly the Gibbs square-root line. -/
example {β : ℝ} (hβ : 0 < β) :
    LinearMap.ker
        (physicalDllDampedParentOp (pX + pZ) xz_hermitian β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1)) =
      Submodule.span ℂ {CFC.sqrt (hermGibbs (pX + pZ) xz_hermitian β)} :=
  physicalLocalPauliDllDampedParentOp_ker (by norm_num) _ xz_hermitian hβ

/-! ## 3. Repeated equal-frequency group cancellation -/

private def zeroFreq : Fin 2 → ℝ := fun _ => 0

/-- `A₀ = A`, `A₁ = -A`: the two components are nonzero opposites. -/
private def cancellingFamily (A : Operator D) : Fin 2 → Operator D :=
  fun b => if b = 0 then A else -A

private theorem zeroFreq_val (v : ckgFrequencyType zeroFreq) : (v : ℝ) = 0 := by
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp v.2
  simpa [zeroFreq] using ha.symm

private theorem parentFactor_zero_op (ρ X : Operator D) : parentFactor ρ 0 X = 0 := by
  simp [parentFactor_apply, sharp, flat]

/-- The single equal-frequency group of the cancelling family is exactly
zero, although each individual component is not. -/
private theorem cancelling_group (A : Operator D) (v : ckgFrequencyType zeroFreq) :
    ckgFrequencyGroup zeroFreq (cancellingFamily A) v = 0 := by
  have h0 : (v : ℝ) = 0 := zeroFreq_val v
  unfold ckgFrequencyGroup
  simp only [h0, zeroFreq, ite_true]
  rw [Fin.sum_univ_two]
  simp [cancellingFamily]

/-- Check 3a: the complete CKG plain source form vanishes in real part for
the repeated equal-frequency cancelling family, for arbitrary `A`, `ρ`, `X`
and `β > 0`, through the equal-frequency grouping. -/
theorem repeated_ckgPlain_re_zero {β : ℝ} (hβ : 0 < β) (ρ A X : Operator D) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ zeroFreq (cancellingFamily A) X).re = 0 :=
  (ckgSourcePlainForm_eq_zero_iff_frequencyGroups hβ ρ zeroFreq
    (cancellingFamily A) X).mpr
    (fun v => by rw [cancelling_group A v, parentFactor_zero_op])

/-- Check 3b: the actual damped DLL form vanishes in real part for the same
cancelling family, via the new general finite-source equivalence. -/
theorem repeated_damped_re_zero {β : ℝ} (hβ : 0 < β) (ρ A X : Operator D) :
    (dllGaussianDampedForm β ρ zeroFreq (cancellingFamily A) X).re = 0 :=
  (dllGaussianDampedForm_re_eq_zero_iff_ckgSourcePlainForm_re_eq_zero hβ ρ zeroFreq
    (cancellingFamily A) X).mpr (repeated_ckgPlain_re_zero hβ ρ A X)

/-- Check 3c: every phased plain form vanishes identically (as a complex
number) for the same cancelling family, at every real time. -/
theorem repeated_plainPhased_eq_zero {β : ℝ} (hβ : 0 < β) (ρ A X : Operator D)
    (t : ℝ) :
    dllGaussianPlainForm β ρ zeroFreq
        (bohrPhasedFamily zeroFreq t (cancellingFamily A)) X = 0 :=
  dllGaussianPlainForm_bohrPhased_eq_zero_of_ckgSourcePlainForm_re_eq_zero hβ ρ zeroFreq
    (cancellingFamily A) X (repeated_ckgPlain_re_zero hβ ρ A X) t

/-! ### An individual parent factor of the cancelling family is nonzero -/

private theorem one_fourthRoot : fourthRoot (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) = 1 := by
  simp [fourthRoot]

private theorem parentFactor_one (B Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    parentFactor (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) B Y = B * Y - Y * B := by
  rw [parentFactor_apply, sharp, flat, one_fourthRoot, inv_one, Matrix.mul_one,
    Matrix.one_mul]

private theorem pY_eq_smul :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1) = Complex.I • (pX * pZ) := by
  simp only [localPauliMatrix_y, localPauliMatrix_x, localPauliMatrix_z,
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY, pX, pZ]

private theorem pX_pZ_pX : (pX * pZ) * pX = -pZ := by
  rw [Matrix.mul_assoc, pZ_pX, Matrix.mul_neg, ← Matrix.mul_assoc, pX_mul,
    Matrix.one_mul]

private theorem pX_pX_pZ : pX * (pX * pZ) = pZ := by
  rw [← Matrix.mul_assoc, pX_mul, Matrix.one_mul]

/-- Check 3d: at the identity state the `Y`-component of the cancelling
family has a *nonzero* parent factor at `X`, so the vanishing of the source
forms above is genuine group cancellation and not per-component
vanishing. -/
theorem individual_parentFactor_ne_zero :
    parentFactor (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))
        (cancellingFamily (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1)) 0) pX ≠ 0 := by
  intro h
  rw [cancellingFamily, ite_eq_left rfl, parentFactor_one, pY_eq_smul,
    smul_mul_assoc, mul_smul_comm, pX_pZ_pX, pX_pX_pZ, smul_neg] at h
  have h5 : -(Complex.I • pZ) = Complex.I • pZ := sub_eq_zero.mp h
  have hx : Complex.I • pZ + Complex.I • pZ = 0 := by rw [← h5]; exact h
  have h8 : (2 : ℂ) • (Complex.I • pZ) = 0 := by rw [two_smul]; exact hx
  exact pZ_ne_zero
    ((smul_eq_zero.mp ((smul_eq_zero.mp h8).resolve_left two_ne_zero)).resolve_left
      (by norm_num))

/-! ## 4. Negative controls: incomplete proposal families -/

/-- The damped form of an all-zero component family vanishes identically,
for arbitrary `ρ`, `ν`, `X` and every `β`. -/
private theorem dllGaussianDampedForm_zero_family (β : ℝ) (ρ : Operator D)
    (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) (hA : ∀ a, A a = 0) :
    dllGaussianDampedForm β ρ ν A X = 0 := by
  unfold dllGaussianDampedForm Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm
  simp only [hA, parentFactor_zero_op, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_zero_left, mul_zero,
    Finset.sum_const_zero]

private theorem hermPhysicalBohrFamily_zero (H : Operator D) (hH : H.IsHermitian)
    (a : Fin D × Fin D) : hermPhysicalBohrFamily H hH 0 a = 0 := by
  simp [hermPhysicalBohrFamily, Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates, Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates,
    fullMatrixUnitFamily, matrixUnitBohrFamily]

/-- Check 4a: the all-zero proposal family gives zero actual damped DLL
energy for *every* `X`, `H` and `β`, so an arbitrary-finite-family kernel
claim would be false; the delivered theorem's premise is the specific
complete family `normalizedLocalPauli n`, not an arbitrary family. -/
example (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (X : Operator D) :
    physicalDllDampedEnergy H hH β (fun _ : Unit => (0 : Operator D)) X = 0 := by
  unfold physicalDllDampedEnergy
  apply Finset.sum_eq_zero
  intro p _
  have h0 := dllGaussianDampedForm_zero_family β (hermGibbs H hH β)
    (hermPhysicalBohrFrequencies H hH) (hermPhysicalBohrFamily H hH 0) X
    (hermPhysicalBohrFamily_zero H hH)
  rw [h0]
  rfl

/-- Check 4b: the empty proposal family also gives zero actual damped DLL
energy for every `X`, `H` and `β`. -/
example (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (X : Operator D) :
    physicalDllDampedEnergy H hH β (fun _ : Empty => (0 : Operator D)) X = 0 := by
  simp [physicalDllDampedEnergy]

/-- Check 4c: at `n = 0` the complete local-Pauli family itself is empty, so
the damped energy is identically zero for every `X` and no pointwise
positivity claim is possible there; the delivered theorem requires
`0 < n`. -/
example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) (hH : H.IsHermitian) (β : ℝ)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) :
    physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 0) X = 0 := by
  simp [physicalDllDampedEnergy]

/-! ## 5. Unconditional damped positive gap and comparison consumers -/

/-- Check 5a: the literal unconditional damped minimum positive spectrum
strict positivity, for arbitrary Hermitian `H`, `n > 0`, `β > 0`, with no
commutation, high-temperature, locality or assumed gap premise. -/
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    0 < physicalLocalPauliDllDampedPositiveGap n H hH β :=
  physicalLocalPauliDllDampedPositiveGap_pos hn H hH hβ

/-- Check 5b: the literal attainment statement for the same unconditional
damped gap. -/
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    ∃ i : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i ∧
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i =
        physicalLocalPauliDllDampedPositiveGap n H hH β :=
  physicalLocalPauliDllDampedPositiveGap_attained hn H hH hβ

/-- Check 5c: the literal internal form-gap statement of the unconditional
damped gap. -/
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) (physicalLocalPauliDllDampedPositiveGap n H hH β) :=
  physicalLocalPauliDllDampedPositiveGap_formGap hn H hH hβ

/-- Check 5d: the genuinely noncommuting `H = X + Z` also has a strictly
positive unconditional damped minimum positive gap at every `β > 0`. -/
example {β : ℝ} (hβ : 0 < β) :
    0 < physicalLocalPauliDllDampedPositiveGap 1 (pX + pZ) xz_hermitian β :=
  physicalLocalPauliDllDampedPositiveGap_pos (by norm_num) _ xz_hermitian hβ

/-- Check 5e: the literal comparison-conditional plain kernel consumer. The
full all-input energy comparison `hcmp` is kept explicitly; no model-level
comparison is invented here. -/
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) {c : ℝ}
    (hcmp : ∀ X, physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    LinearMap.ker (physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) =
      Submodule.span ℂ {CFC.sqrt (hermGibbs H hH β)} :=
  physicalLocalPauliDllPlainParentOp_ker_of_comparison hn H hH hβ hcmp

/-- Check 5f: the literal generic positive-coefficient derivation: any full
all-input upper comparison automatically has `0 < c`. -/
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) {c : ℝ}
    (hcmp : ∀ X, physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) : 0 < c :=
  physicalLocalPauliDll_comparison_coefficient_pos hn H hH hβ hcmp

/-- Check 5g: the literal strongest full DLL gap-transfer wrapper, with no
external sign, commutation or form-gap premise beyond the complete energy
comparison. -/
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) {c : ℝ}
    (hcmp : ∀ X, physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    physicalLocalPauliDllDampedPositiveGap n H hH β ≤
      c * physicalLocalPauliDllPlainPositiveGap n H hH β :=
  physicalLocalPauliDllPositiveGap_comparison_general hn H hH hβ hcmp

/-- Check 5h: the `a = 0` lower edge. The zero lower comparison is genuine
(it is exactly damped nonnegativity, not a fabricated model comparison), and
the conclusion is the vacuous-but-true `0 ≤ damped gap`. -/
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) {c : ℝ}
    (hupper : ∀ X, physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    (0 : ℝ) * physicalLocalPauliDllPlainPositiveGap n H hH β ≤
      physicalLocalPauliDllDampedPositiveGap n H hH β :=
  physicalLocalPauliDllPositiveGap_lower_of_two_comparisons hn H hH hβ hupper
    (fun X => by
      rw [show (0 : ℝ) * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
          = 0 from zero_mul _]
      exact physicalDllDampedEnergy_nonneg H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)

/-- Check 5i: the negative `a = -1` lower edge. The lower comparison with
`a = -1` is again genuine (plain energy nonnegativity), and the conclusion
is the vacuous-but-true `-plainGap ≤ dampedGap`. -/
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) {c : ℝ}
    (hupper : ∀ X, physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    (-1 : ℝ) * physicalLocalPauliDllPlainPositiveGap n H hH β ≤
      physicalLocalPauliDllDampedPositiveGap n H hH β :=
  physicalLocalPauliDllPositiveGap_lower_of_two_comparisons hn H hH hβ hupper
    (fun X => by
      have h0 : (-1 : ℝ) * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
          = -(physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) := by ring
      rw [h0]
      exact (neg_nonpos.mpr
        (physicalDllPlainEnergy_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)).trans
        (physicalDllDampedEnergy_nonneg H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X))

#print axioms physicalLocalPauliDllDampedEnergy_eq_zero_iff
#print axioms physicalLocalPauliDllDampedParentOp_eq_zero_iff
#print axioms physicalLocalPauliDllDampedParentOp_ker
#print axioms physicalLocalPauliDllDampedEnergy_pos_off_gibbs
#print axioms physicalCkgPlainEnergy_eq_zero_of_dllDamped_eq_zero
#print axioms dllGaussianDampedForm_re_eq_zero_iff_ckgSourcePlainForm_re_eq_zero
#print axioms xz_hermitian
#print axioms xz_conjugate
#print axioms xz_conj_comm
#print axioms xz_not_conjugateCommute
#print axioms xz_not_oldLocalPremise
#print axioms repeated_damped_re_zero
#print axioms repeated_plainPhased_eq_zero
#print axioms individual_parentFactor_ne_zero
#print axioms physicalLocalPauliDllDampedPositiveGap_pos
#print axioms physicalLocalPauliDllDampedPositiveGap_attained
#print axioms physicalLocalPauliDllDampedPositiveGap_formGap
#print axioms physicalLocalPauliDllPlainParentOp_ker_of_comparison
#print axioms physicalLocalPauliDll_comparison_coefficient_pos
#print axioms physicalLocalPauliDllPositiveGap_comparison_general
#print axioms physicalLocalPauliDllPositiveGap_lower_of_two_comparisons

end QuantumAlgorithmResearchTests.GibbsDllDampedGeneralRegression
