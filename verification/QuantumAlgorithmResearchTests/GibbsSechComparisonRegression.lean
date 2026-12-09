import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechComparison
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Literal consumers of the actual sech moment and complete physical source comparison. -/

open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

set_option autoImplicit false

example {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    t ^ 2 * (1 / (β * Real.cosh (2 * Real.pi * t / β))) ≤
      (4 * β ^ 2 / Real.pi ^ 2) *
        (1 / ((2 * β) * Real.cosh (2 * Real.pi * t / (2 * β)))) :=
  sq_mul_sechTimeDensity_le hβ t

example {β : ℝ} (hβ : 0 < β) :
    Integrable (fun t : ℝ => (2 * sechTimeDensity β t) * t ^ 2) :=
  sechTime_secondMoment_integrable hβ

example {β : ℝ} (hβ : 0 < β) :
    (∫ t : ℝ, (2 * sechTimeDensity β t) * t ^ 2) ≤
      4 * β ^ 2 / Real.pi ^ 2 :=
  integral_sechTime_secondMoment_le hβ

example {β : ℝ} (hβ : 0 < β) (a b E : ℝ) :
    (∫ t : ℝ, (2 * sechTimeDensity β t) * (a + b * t ^ 2) * E) =
      (a + b * ∫ t : ℝ, (2 * sechTimeDensity β t) * t ^ 2) * E :=
  integral_sechTime_quadratic hβ (sechTime_secondMoment_integrable hβ) a b E

example (β K L : ℝ) (hL : 0 ≤ L) :
    0 < 2 + (8 * Real.exp (|β| * K / 2) ^ 2 * L *
      incidentGaussianRecoveryConstant β K ^ 2) * (4 * β ^ 2 / Real.pi ^ 2) :=
  sechIncidentComparisonConstant_pos β K L hL

example (K L : ℝ) : sechIncidentComparisonConstant 0 K L = 2 := by
  simp [sechIncidentComparisonConstant]

example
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
      (2 + (8 * Real.exp (|β| * K / 2) ^ 2 * L *
        incidentGaussianRecoveryConstant β K ^ 2) * (4 * β ^ 2 / Real.pi ^ 2)) * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalLocalPauliDll_comparison_of_incidence hn hβ H hH K L hL hcomm hK hinc X

example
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
      (2 + (8 * Real.exp (|β| * K / 2) ^ 2 * L *
        incidentGaussianRecoveryConstant β K ^ 2) * (4 * β ^ 2 / Real.pi ^ 2)) * physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalLocalPauliCkg_comparison_of_incidence hn hβ H hH K L hL hcomm hK hinc X

example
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
      (2 + (8 * Real.exp (|β| * K / 2) ^ 2 * L *
        incidentGaussianRecoveryConstant β K ^ 2) * (4 * β ^ 2 / Real.pi ^ 2)) ≤ physicalLocalPauliCkgPlainPositiveGap n H hH β :=
  physicalLocalPauliCkgPositiveGap_comparison_of_incidence hn hβ H hH K L hL hcomm hK hinc

#print axioms sq_mul_sechTimeDensity_le
#print axioms integral_sechTime_secondMoment_le
#print axioms physicalLocalPauliDll_comparison_of_incidence
#print axioms physicalLocalPauliCkg_comparison_of_incidence
#print axioms physicalLocalPauliCkgPositiveGap_comparison_of_incidence

example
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
      (2 + (8 * Real.exp (|β| * K / 2) ^ 2 * L *
        incidentGaussianRecoveryConstant β K ^ 2) * (4 * β ^ 2 / Real.pi ^ 2)) ≤
      physicalLocalPauliDllPlainPositiveGap n H hH β :=
  physicalLocalPauliDllPositiveGap_comparison_of_incidence hn hβ H hH K L hL hcomm hK hinc

#print axioms physicalLocalPauliDllPositiveGap_comparison_of_incidence
