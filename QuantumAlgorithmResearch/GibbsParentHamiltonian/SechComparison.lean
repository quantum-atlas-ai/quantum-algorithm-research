module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.IncidentTimeComparison
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechMoment
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.CommutingDllKernel
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgGapComparison
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalDllGap
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli

@[expose] public section

/-!
# From a quadratic time estimate to the complete DLL parent comparison

The actual sech density, full original source, and original half-mass
normalization are used throughout. The generic integration lemma keeps its moment parameter explicit. The
physical sech moment is then proved and substituted. The final theorems
retain conjugation commutation, incident norm, and full-gradient incidence
assumptions.
-/

open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ} {P : Type*} [Fintype P]

theorem sechTime_quadratic_integrable {β : ℝ} (hβ : 0 < β)
    (hmoment : Integrable (fun t : ℝ => (2 * sechTimeDensity β t) * t ^ 2))
    (a b E : ℝ) :
    Integrable (fun t : ℝ => (2 * sechTimeDensity β t) * (a + b * t ^ 2) * E) := by
  have h := (((sechTimeDensity_integrable hβ).const_mul 2).mul_const a).add
    (hmoment.mul_const b)
  convert h.mul_const E using 1
  ext t
  simp only [Pi.add_apply]
  ring

theorem integral_sechTime_quadratic {β : ℝ} (hβ : 0 < β)
    (hmoment : Integrable (fun t : ℝ => (2 * sechTimeDensity β t) * t ^ 2))
    (a b E : ℝ) :
    (∫ t : ℝ, (2 * sechTimeDensity β t) * (a + b * t ^ 2) * E) =
      (a + b * ∫ t : ℝ, (2 * sechTimeDensity β t) * t ^ 2) * E := by
  have heq : (fun t : ℝ => (2 * sechTimeDensity β t) * (a + b * t ^ 2) * E) =
      fun t : ℝ => ((2 * sechTimeDensity β t) * a +
        ((2 * sechTimeDensity β t) * t ^ 2) * b) * E := by
    funext t
    ring
  rw [heq, integral_mul_const,
    integral_add (((sechTimeDensity_integrable hβ).const_mul 2).mul_const a)
      (hmoment.mul_const b),
    integral_mul_const, integral_mul_const, integral_two_mul_sechTimeDensity hβ]
  ring

/-- Full physical DLL integration; the common source normalization is untouched. -/
theorem physicalDllDampedEnergy_le_of_timeQuadratic
    {β : ℝ} (hβ : 0 < β)
    (H : Operator D) (hH : H.IsHermitian) (A : P → Operator D)
    (a b M : ℝ) (hb : 0 ≤ b)
    (hmoment : Integrable (fun t : ℝ => (2 * sechTimeDensity β t) * t ^ 2))
    (hmoment_le : (∫ t : ℝ, (2 * sechTimeDensity β t) * t ^ 2) ≤ M)
    (htime : ∀ t : ℝ, ∀ X : Operator D,
      physicalDllTimePlainEnergy H hH β t A X ≤
        (a + b * t ^ 2) * physicalDllPlainEnergy H hH β A X)
    (X : Operator D) :
    physicalDllDampedEnergy H hH β A X ≤
      (a + b * M) * physicalDllPlainEnergy H hH β A X := by
  rw [physicalDllDampedEnergy_eq_sechAverage hβ]
  calc
    _ ≤ ∫ t : ℝ, (2 * sechTimeDensity β t) *
        (a + b * t ^ 2) * physicalDllPlainEnergy H hH β A X := by
      apply integral_mono (physicalDllTimePlainEnergy_sech_integrable hβ H hH A X)
        (sechTime_quadratic_integrable hβ hmoment a b _)
      intro t
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (htime t X)
        (mul_nonneg (by norm_num) (sechTimeDensity_pos hβ t).le)
    _ = (a + b * ∫ t : ℝ, (2 * sechTimeDensity β t) * t ^ 2) *
        physicalDllPlainEnergy H hH β A X :=
      integral_sechTime_quadratic hβ hmoment a b _
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add (le_refl a) (mul_le_mul_of_nonneg_left hmoment_le hb))
      (physicalDllPlainEnergy_nonneg H hH β A X)

/-- Full integration retains commutation, incident norm, gradient incidence and a scalar moment. -/
theorem physicalLocalPauliDll_comparison_of_incidence_moment
    {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (K L M : ℝ) (hL : 0 ≤ L)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (hK : ∀ p : Fin n × Fin 3, ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (hinc : ∀ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
          Y * incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      L * ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2)
    (hmoment : Integrable (fun t : ℝ => (2 * sechTimeDensity β t) * t ^ 2))
    (hmoment_le : (∫ t : ℝ, (2 * sechTimeDensity β t) * t ^ 2) ≤ M)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (2 + (8 * Real.exp (|β| * K / 2) ^ 2 * L *
        incidentGaussianRecoveryConstant β K ^ 2) * M) *
      physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply physicalDllDampedEnergy_le_of_timeQuadratic hβ H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    2 (8 * Real.exp (|β| * K / 2) ^ 2 * L *
      incidentGaussianRecoveryConstant β K ^ 2) M (by positivity)
    hmoment hmoment_le _ X
  intro t Z
  have h := physicalDllTimePlainEnergy_le_of_incidence hn H hH β K L hL hcomm hK hinc t Z
  have heq (a b c t : ℝ) : 2 + 8 * a ^ 2 * t ^ 2 * b * c ^ 2 =
      2 + (8 * a ^ 2 * b * c ^ 2) * t ^ 2 := by ring
  simpa only [heq] using h

/-- Gaussian source transfer preserves the complete proposal family and constant. -/
theorem physicalLocalPauliCkg_comparison_of_incidence_moment
    {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (K L M : ℝ) (hL : 0 ≤ L)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (hK : ∀ p : Fin n × Fin 3, ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (hinc : ∀ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
          Y * incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      L * ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2)
    (hmoment : Integrable (fun t : ℝ => (2 * sechTimeDensity β t) * t ^ 2))
    (hmoment_le : (∫ t : ℝ, (2 * sechTimeDensity β t) * t ^ 2) ≤ M)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (2 + (8 * Real.exp (|β| * K / 2) ^ 2 * L *
        incidentGaussianRecoveryConstant β K ^ 2) * M) *
      physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply localPauliCkg_comparison_of_dll n H hH β _ _ X
  intro Y
  exact physicalLocalPauliDll_comparison_of_incidence_moment hn hβ H hH K L M
    hL hcomm hK hinc hmoment hmoment_le Y

/-- The actual attained positive CKG eigenvalue, with no independent form-gap premise. -/
theorem physicalLocalPauliCkgPositiveGap_comparison_of_incidence_moment
    {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (K L M : ℝ) (hL : 0 ≤ L)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (hK : ∀ p : Fin n × Fin 3, ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (hinc : ∀ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
          Y * incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      L * ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2)
    (hmoment : Integrable (fun t : ℝ => (2 * sechTimeDensity β t) * t ^ 2))
    (hmoment_le : (∫ t : ℝ, (2 * sechTimeDensity β t) * t ^ 2) ≤ M)
    : physicalLocalPauliCkgDampedPositiveGap n H hH β /
      (2 + (8 * Real.exp (|β| * K / 2) ^ 2 * L *
        incidentGaussianRecoveryConstant β K ^ 2) * M) ≤
      physicalLocalPauliCkgPlainPositiveGap n H hH β := by
  have hM : 0 ≤ M := (integral_nonneg fun t =>
    mul_nonneg (mul_nonneg (by norm_num) (sechTimeDensity_pos hβ t).le)
      (sq_nonneg t)).trans hmoment_le
  apply physicalLocalPauliCkgPositiveGap_comparison hn H hH hβ _ (by positivity)
  intro X
  exact physicalLocalPauliCkg_comparison_of_incidence_moment hn hβ H hH K L M
    hL hcomm hK hinc hmoment hmoment_le X

/-- A time integration constant; it is size independent when beta, K and L are uniformly bounded. -/
noncomputable def sechIncidentComparisonConstant (β K L : ℝ) : ℝ :=
  2 + (8 * Real.exp (|β| * K / 2) ^ 2 * L *
    incidentGaussianRecoveryConstant β K ^ 2) * (4 * β ^ 2 / Real.pi ^ 2)

theorem sechIncidentComparisonConstant_pos (β K L : ℝ) (hL : 0 ≤ L) :
    0 < sechIncidentComparisonConstant β K L := by
  unfold sechIncidentComparisonConstant
  positivity

/-- The scalar moment is discharged for the original complete DLL source. -/
theorem physicalLocalPauliDll_comparison_of_incidence
    {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (K L : ℝ) (hL : 0 ≤ L)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (hK : ∀ p : Fin n × Fin 3, ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (hinc : ∀ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
          Y * incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      L * ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      sechIncidentComparisonConstant β K L *
        physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalLocalPauliDll_comparison_of_incidence_moment hn hβ H hH K L
    (4 * β ^ 2 / Real.pi ^ 2) hL hcomm hK hinc
    (sechTime_secondMoment_integrable hβ) (integral_sechTime_secondMoment_le hβ) X

/-- Complete CKG source comparison from the same incident bound and actual Gibbs state. -/
theorem physicalLocalPauliCkg_comparison_of_incidence
    {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (K L : ℝ) (hL : 0 ≤ L)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (hK : ∀ p : Fin n × Fin 3, ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (hinc : ∀ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
          Y * incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      L * ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      sechIncidentComparisonConstant β K L *
        physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalLocalPauliCkg_comparison_of_incidence_moment hn hβ H hH K L
    (4 * β ^ 2 / Real.pi ^ 2) hL hcomm hK hinc
    (sechTime_secondMoment_integrable hβ) (integral_sechTime_secondMoment_le hβ) X

/-- The real minimum positive CKG spectrum uses the explicit moment constant. -/
theorem physicalLocalPauliCkgPositiveGap_comparison_of_incidence
    {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (K L : ℝ) (hL : 0 ≤ L)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (hK : ∀ p : Fin n × Fin 3, ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (hinc : ∀ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
          Y * incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      L * ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2)
    : physicalLocalPauliCkgDampedPositiveGap n H hH β /
        sechIncidentComparisonConstant β K L ≤
      physicalLocalPauliCkgPlainPositiveGap n H hH β :=
  physicalLocalPauliCkgPositiveGap_comparison_of_incidence_moment hn hβ H hH K L
    (4 * β ^ 2 / Real.pi ^ 2) hL hcomm hK hinc
    (sechTime_secondMoment_integrable hβ) (integral_sechTime_secondMoment_le hβ)

/-- The same explicit comparison transfers the actual minimum positive DLL spectrum. -/
theorem physicalLocalPauliDllPositiveGap_comparison_of_incidence
    {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (K L : ℝ) (hL : 0 ≤ L)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (hK : ∀ p : Fin n × Fin 3, ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (hinc : ∀ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
          Y * incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      L * ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2)
    : physicalLocalPauliDllDampedPositiveGap n H hH β /
        sechIncidentComparisonConstant β K L ≤
      physicalLocalPauliDllPlainPositiveGap n H hH β := by
  apply physicalLocalPauliDllPositiveGap_comparison_of_commuting hn H hH hβ hcomm
    (sechIncidentComparisonConstant β K L) (sechIncidentComparisonConstant_pos β K L hL)
  intro X
  exact physicalLocalPauliDll_comparison_of_incidence hn hβ H hH K L hL hcomm hK hinc X

end QuantumAlgorithmResearch.GibbsParentHamiltonian
