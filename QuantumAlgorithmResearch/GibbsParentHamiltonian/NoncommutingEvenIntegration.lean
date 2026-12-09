import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechEvenDeviation
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechCenteredIncrementMoment
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingEvenWindowScalars

/-!
# Integrating a symmetric source remainder without losing its quadratic order

The scalar envelope is integrated against the actual normalized physical
sech density. The generic physical theorem below is explicitly conditional
on a full-input even-time bound; model-specific proofs must discharge that
premise. This module never infers a comparison from positivity alone.
-/
open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable def noncommutingEvenTimeError (β κ t : ℝ) : ℝ :=
  noncommutingEvenGaussianRatio β κ ^ 2 * (Real.exp (κ * |t|) - 1) ^ 2 +
    2 * Real.sqrt 2 * noncommutingEvenGaussianRatio β κ *
      (Real.exp (κ * |t|) - 1 - κ * |t|)

theorem noncommutingEvenTimeError_nonneg (β κ t : ℝ)
    (heta : etaCentered β κ < 1) : 0 ≤ noncommutingEvenTimeError β κ t := by
  have hb := (noncommutingEvenGaussianRatio_pos β κ heta).le
  have hr : 0 ≤ Real.exp (κ * |t|) - 1 - κ * |t| := by
    linarith [Real.add_one_le_exp (κ * |t|)]
  unfold noncommutingEvenTimeError
  positivity

@[simp] theorem noncommutingEvenTimeError_zero_time (β κ : ℝ) :
    noncommutingEvenTimeError β κ 0 = 0 := by simp [noncommutingEvenTimeError]

@[simp] theorem noncommutingEvenTimeError_zero_rate (β t : ℝ) :
    noncommutingEvenTimeError β 0 t = 0 := by simp [noncommutingEvenTimeError]

/-- Absolute values are integrated only after the odd part has cancelled. -/
theorem sechTime_evenError_integrable {β κ : ℝ} (hβ : 0 < β)
    (hκ : 0 ≤ κ) (hstrip : β * κ < Real.pi) :
    Integrable (fun t : ℝ => 2 * sechTimeDensity β t * noncommutingEvenTimeError β κ t) := by
  have h1 := (sechTime_expIncrementSq_integrable hβ hκ hstrip).const_mul
    (noncommutingEvenGaussianRatio β κ ^ 2)
  have h2 := (sechTime_centeredExp_integrable hβ hκ
    (by linarith [Real.pi_pos] : β * κ < 2 * Real.pi)).const_mul
    (2 * Real.sqrt 2 * noncommutingEvenGaussianRatio β κ)
  refine (h1.add h2).congr (Filter.Eventually.of_forall fun t => ?_)
  dsimp only [Pi.add_apply, noncommutingEvenTimeError]
  ring

/-- The full integrated error has a genuinely quadratic rate prefactor. -/
theorem integral_sechTime_evenError_le {β κ : ℝ} (hβ : 0 < β)
    (hκ : 0 ≤ κ) (heta : etaCentered β κ < 1) (hstrip : β * κ < Real.pi) :
    (∫ t : ℝ, 2 * sechTimeDensity β t * noncommutingEvenTimeError β κ t) ≤
      noncommutingEvenSourceError β κ := by
  have hb := (noncommutingEvenGaussianRatio_pos β κ heta).le
  have h1 := integral_sechTime_expIncrementSq_le hβ hκ hstrip
  have h2 := integral_sechTime_centeredExp_le hβ hκ
    (by linarith [Real.pi_pos] : β * κ < 2 * Real.pi)
  have heq : (fun t : ℝ => 2 * sechTimeDensity β t * noncommutingEvenTimeError β κ t) =
      fun t => noncommutingEvenGaussianRatio β κ ^ 2 *
          (2 * sechTimeDensity β t * (Real.exp (κ * |t|) - 1) ^ 2) +
        (2 * Real.sqrt 2 * noncommutingEvenGaussianRatio β κ) *
          (2 * sechTimeDensity β t * (Real.exp (κ * |t|) - 1 - κ * |t|)) := by
    funext t
    dsimp only [noncommutingEvenTimeError]
    ring
  rw [heq, integral_add
    ((sechTime_expIncrementSq_integrable hβ hκ hstrip).const_mul _)
    ((sechTime_centeredExp_integrable hβ hκ
      (by linarith [Real.pi_pos] : β * κ < 2 * Real.pi)).const_mul _),
    integral_const_mul, integral_const_mul]
  have hcoef0 : 0 ≤ 2 * Real.sqrt 2 * noncommutingEvenGaussianRatio β κ := by positivity
  have h := add_le_add
    (mul_le_mul_of_nonneg_left h1 (sq_nonneg (noncommutingEvenGaussianRatio β κ)))
    (mul_le_mul_of_nonneg_left h2 hcoef0)
  refine h.trans_eq ?_
  unfold noncommutingEvenSourceError
  rw [abs_of_pos hβ]
  have hp : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hd : Real.pi - β * κ ≠ 0 := ne_of_gt (sub_pos.mpr hstrip)
  have hd2 : 2 * Real.pi - β * κ ≠ 0 := ne_of_gt (by linarith [Real.pi_pos])
  field_simp
  ring

variable {D : ℕ} {P : Type*} [Fintype P]

/-- General source integration interface. The actual noncommuting local
model is required to prove `htime`; no desired spectral inequality is assumed. -/
theorem physicalDllDampedEnergy_abs_sub_le_of_evenTimeError
    {β κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ)
    (heta : etaCentered β κ < 1) (hstrip : β * κ < Real.pi)
    (H : Operator D) (hH : H.IsHermitian) (A : P → Operator D)
    (htime : ∀ t : ℝ, ∀ X : Operator D,
      |(physicalDllTimePlainEnergy H hH β t A X +
          physicalDllTimePlainEnergy H hH β (-t) A X) / 2 -
        physicalDllPlainEnergy H hH β A X| ≤
      noncommutingEvenTimeError β κ t * physicalDllPlainEnergy H hH β A X)
    (X : Operator D) :
    |physicalDllDampedEnergy H hH β A X - physicalDllPlainEnergy H hH β A X| ≤
      noncommutingEvenSourceError β κ * physicalDllPlainEnergy H hH β A X := by
  let E0 := physicalDllPlainEnergy H hH β A X
  let F := fun t : ℝ => (physicalDllTimePlainEnergy H hH β t A X +
    physicalDllTimePlainEnergy H hH β (-t) A X) / 2
  let g := fun t : ℝ => 2 * sechTimeDensity β t
  have hg : Integrable g := (sechTimeDensity_integrable hβ).const_mul 2
  have hg0 (t : ℝ) : 0 ≤ g t := by
    dsimp only [g]; exact mul_nonneg (by norm_num) (sechTimeDensity_pos hβ t).le
  have hmass : (∫ t : ℝ, g t) = 1 := integral_two_mul_sechTimeDensity hβ
  have hF : Integrable (fun t : ℝ => g t * F t) :=
    sechTime_evenAverage_integrable β (fun t => physicalDllTimePlainEnergy H hH β t A X)
      (physicalDllTimePlainEnergy_sech_integrable hβ H hH A X)
  have hbase : Integrable (fun t : ℝ => g t * E0) := hg.mul_const E0
  have hdiff : Integrable (fun t : ℝ => g t * (F t - E0)) := by
    refine (hF.sub hbase).congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [Pi.sub_apply]
    ring
  have heq : physicalDllDampedEnergy H hH β A X - E0 =
      ∫ t : ℝ, g t * (F t - E0) := by
    have hsplit : (fun t : ℝ => g t * (F t - E0)) =
        fun t => g t * F t - g t * E0 := by funext t; ring
    rw [hsplit, integral_sub hF hbase, integral_mul_const, hmass, one_mul]
    rw [physicalDllDampedEnergy_eq_sechEvenAverage hβ]
  have hE0 : 0 ≤ E0 := physicalDllPlainEnergy_nonneg H hH β A X
  rw [heq]
  calc
    _ ≤ ∫ t : ℝ, |g t * (F t - E0)| := abs_integral_le_integral_abs
    _ ≤ ∫ t : ℝ, g t * noncommutingEvenTimeError β κ t * E0 := by
      apply integral_mono hdiff.abs ((sechTime_evenError_integrable hβ hκ hstrip).mul_const E0)
      intro t
      change |g t * (F t - E0)| ≤ g t * noncommutingEvenTimeError β κ t * E0
      rw [abs_mul, abs_of_nonneg (hg0 t)]
      exact (mul_le_mul_of_nonneg_left (htime t X) (hg0 t)).trans_eq (by ring)
    _ = (∫ t : ℝ, g t * noncommutingEvenTimeError β κ t) * E0 := integral_mul_const _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (integral_sechTime_evenError_le hβ hκ heta hstrip) hE0

end QuantumAlgorithmResearch.GibbsParentHamiltonian
