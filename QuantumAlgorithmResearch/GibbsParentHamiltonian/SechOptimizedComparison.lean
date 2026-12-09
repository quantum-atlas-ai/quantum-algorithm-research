import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechComparison
import QuantumAlgorithmResearch.GibbsParentHamiltonian.IncidentTimeYoung
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechExactMoment
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-!
# Optimized complete-source comparison using the exact physical time moment

The positive Young parameter is optimized after integrating the same physical
sech measure. The zero-incidence case is included by an elementary limiting
inequality, without dividing by a possibly zero scale. The original complete
proposal family, Gibbs state, normalization and actual spectral gaps remain.
-/

open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- The scale selected when optimizing the time comparison. -/
noncomputable def sechComparisonScale (β K L : ℝ) : ℝ :=
  |β| / 2 * Real.exp (|β| * K / 2) * Real.sqrt L *
    incidentGaussianRecoveryConstant β K

theorem sechComparisonScale_nonneg (β K L : ℝ) : 0 ≤ sechComparisonScale β K L := by
  unfold sechComparisonScale incidentGaussianRecoveryConstant
  positivity

theorem sechComparisonScale_sq (β K L : ℝ) (hL : 0 ≤ L) :
    sechComparisonScale β K L ^ 2 =
      (β ^ 2 / 4) * Real.exp (|β| * K / 2) ^ 2 * L *
        incidentGaussianRecoveryConstant β K ^ 2 := by
  simp only [sechComparisonScale, mul_pow, div_pow, sq_abs, Real.sq_sqrt hL]
  ring

noncomputable def sechOptimizedComparisonConstant (β K L : ℝ) : ℝ :=
  (1 + sechComparisonScale β K L) ^ 2

theorem sechOptimizedComparisonConstant_pos (β K L : ℝ) :
    0 < sechOptimizedComparisonConstant β K L := by
  unfold sechOptimizedComparisonConstant
  have h := sechComparisonScale_nonneg β K L
  positivity

@[simp] theorem sechOptimizedComparisonConstant_zero_incidence (β K : ℝ) :
    sechOptimizedComparisonConstant β K 0 = 1 := by
  simp [sechOptimizedComparisonConstant, sechComparisonScale]

theorem sechOptimizedComparisonConstant_mono (β K : ℝ) {L L' : ℝ} (hLL : L ≤ L') :
    sechOptimizedComparisonConstant β K L ≤ sechOptimizedComparisonConstant β K L' := by
  have hrec : 0 ≤ incidentGaussianRecoveryConstant β K := by
    unfold incidentGaussianRecoveryConstant
    positivity
  have hs : sechComparisonScale β K L ≤ sechComparisonScale β K L' := by
    unfold sechComparisonScale
    gcongr
  unfold sechOptimizedComparisonConstant
  have h := sechComparisonScale_nonneg β K L
  gcongr

/-- This optimized bound is no larger than the earlier conservative sech bound. -/
theorem sechOptimizedComparisonConstant_le_legacy (β K L : ℝ) (hL : 0 ≤ L) :
    sechOptimizedComparisonConstant β K L ≤ sechIncidentComparisonConstant β K L := by
  have hmoment : β ^ 2 / 16 ≤ 4 * β ^ 2 / Real.pi ^ 2 := by
    have hb := integral_sechTime_secondMoment_le (β := 1) (by norm_num)
    rw [integral_sechTime_secondMoment_eq (β := 1) (by norm_num)] at hb
    simp only [one_pow, mul_one] at hb
    calc
      _ = β ^ 2 * ((1 : ℝ) / 16) := by ring
      _ ≤ β ^ 2 * (4 / Real.pi ^ 2) := mul_le_mul_of_nonneg_left hb (sq_nonneg β)
      _ = _ := by ring
  calc
    _ ≤ 2 + 2 * sechComparisonScale β K L ^ 2 := by
      unfold sechOptimizedComparisonConstant
      nlinarith [sq_nonneg (sechComparisonScale β K L - 1)]
    _ = 2 + (8 * Real.exp (|β| * K / 2) ^ 2 * L *
        incidentGaussianRecoveryConstant β K ^ 2) * (β ^ 2 / 16) := by
      rw [sechComparisonScale_sq β K L hL]
      ring
    _ ≤ _ := by
      unfold sechIncidentComparisonConstant
      exact add_le_add (le_refl (2 : ℝ))
        (mul_le_mul_of_nonneg_left hmoment
          (by positivity : (0 : ℝ) ≤ 8 * Real.exp (|β| * K / 2) ^ 2 * L *
            incidentGaussianRecoveryConstant β K ^ 2))

private theorem le_optimized_young (a E s : ℝ) (hE : 0 ≤ E) (hs : 0 ≤ s)
    (h : ∀ η : ℝ, 0 < η → a ≤ (1 + η + (1 + 1 / η) * s ^ 2) * E) :
    a ≤ (1 + s) ^ 2 * E := by
  by_cases hs0 : s = 0
  · have ha : a ≤ E := by
      by_contra hnot
      have hae : E < a := lt_of_not_ge hnot
      let η := (a - E) / (2 * (E + 1))
      have hden : 0 < 2 * (E + 1) := by linarith
      have hη : 0 < η := div_pos (sub_pos.mpr hae) hden
      have heq : η * (2 * (E + 1)) = a - E :=
        div_mul_cancel₀ (a - E) (ne_of_gt hden)
      have hb := h η hη
      simp [hs0] at hb
      nlinarith [mul_nonneg hη.le hE]
    simpa [hs0] using ha
  · have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have hb := h s hsp
    have heq : 1 + s + (1 + 1 / s) * s ^ 2 = (1 + s) ^ 2 := by
      field_simp
      ring
    simpa only [heq] using hb

theorem physicalLocalPauliDll_comparison_optimized_of_incidence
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
      sechOptimizedComparisonConstant β K L *
        physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply le_optimized_young _ _ (sechComparisonScale β K L)
    (physicalDllPlainEnergy_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
    (sechComparisonScale_nonneg β K L)
  intro η hη
  have h := physicalDllDampedEnergy_le_of_timeQuadratic hβ H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    (1 + η) (4 * (1 + 1 / η) * Real.exp (|β| * K / 2) ^ 2 * L *
      incidentGaussianRecoveryConstant β K ^ 2) (β ^ 2 / 16) (by positivity)
    (sechTime_secondMoment_integrable hβ) (le_of_eq (integral_sechTime_secondMoment_eq hβ))
    (by
      intro t Z
      convert physicalDllTimePlainEnergy_le_young_of_incidence hn H hH β K L η hL hη
        hcomm hK hinc t Z using 1 ; ring) X
  rw [sechComparisonScale_sq β K L hL]
  convert h using 1 ; ring

theorem physicalLocalPauliCkg_comparison_optimized_of_incidence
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
      sechOptimizedComparisonConstant β K L *
        physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply localPauliCkg_comparison_of_dll n H hH β _ _ X
  intro Y
  exact physicalLocalPauliDll_comparison_optimized_of_incidence hn hβ H hH K L hL hcomm hK hinc Y

theorem physicalLocalPauliDllPositiveGap_comparison_optimized_of_incidence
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
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2) :
    physicalLocalPauliDllDampedPositiveGap n H hH β / sechOptimizedComparisonConstant β K L ≤
      physicalLocalPauliDllPlainPositiveGap n H hH β := by
  apply physicalLocalPauliDllPositiveGap_comparison_of_commuting hn H hH hβ hcomm
    (sechOptimizedComparisonConstant β K L) (sechOptimizedComparisonConstant_pos β K L)
  intro X
  exact physicalLocalPauliDll_comparison_optimized_of_incidence hn hβ H hH K L hL hcomm hK hinc X

theorem physicalLocalPauliCkgPositiveGap_comparison_optimized_of_incidence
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
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2) :
    physicalLocalPauliCkgDampedPositiveGap n H hH β / sechOptimizedComparisonConstant β K L ≤
      physicalLocalPauliCkgPlainPositiveGap n H hH β := by
  apply physicalLocalPauliCkgPositiveGap_comparison hn H hH hβ
    (sechOptimizedComparisonConstant β K L) (sechOptimizedComparisonConstant_pos β K L)
  intro X
  exact physicalLocalPauliCkg_comparison_optimized_of_incidence hn hβ H hH K L hL hcomm hK hinc X

end QuantumAlgorithmResearch.GibbsParentHamiltonian
