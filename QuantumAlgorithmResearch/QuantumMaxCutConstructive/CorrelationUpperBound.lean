import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CorrelationIntegral
/-! An explicit integral bound for the nonnegative SDP correlation branch.
The probability-to-interval-integral identity is still a separate bridge. -/

open MeasureTheory

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.CorrelationUpperBound

open CorrelationIntegral

noncomputable section

theorem corrKernel_le (s u : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 3)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    corrKernel s u ≤ (9 / 8 : ℝ) * (1 - u ^ 2) := by
  have hsSq : s ^ 2 ≤ 1 / 9 := by
    have hp : 0 ≤ (1 / 3 - s) * (1 / 3 + s) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have huSq := square_le_one_of_mem_Icc u hu
  have hweight : 0 ≤ 1 - u ^ 2 := by linarith
  have hmul : 0 ≤ s ^ 2 * (1 - u ^ 2) := mul_nonneg (sq_nonneg s) hweight
  have hrad : 8 / 9 ≤ 1 - s ^ 2 * u ^ 2 := by nlinarith
  have hroot : (8 / 9 : ℝ) ≤ Real.sqrt (1 - s ^ 2 * u ^ 2) := by
    apply (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 8 / 9)
      (by linarith : 0 ≤ 1 - s ^ 2 * u ^ 2)).2
    nlinarith
  have hrootPos : 0 < Real.sqrt (1 - s ^ 2 * u ^ 2) := by linarith
  unfold corrKernel
  apply (div_le_iff₀ hrootPos).2
  have hp : 0 ≤ (1 - u ^ 2) * (Real.sqrt (1 - s ^ 2 * u ^ 2) - 8 / 9) :=
    mul_nonneg hweight (by linarith)
  nlinarith

theorem corrIntegral_le_self (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 3) :
    corrIntegral s ≤ s := by
  have hsLt : s < 1 := by linarith
  have hc : IntervalIntegrable (corrKernel s) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      corrKernel_continuousOn s hs0 hsLt
  have hp : Continuous (fun u : ℝ => (9 / 8 : ℝ) * (1 - u ^ 2)) := by fun_prop
  have h0 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun u : ℝ => u ^ 2) volume 0 1 := by
    exact (by fun_prop : Continuous (fun u : ℝ => u ^ 2)).intervalIntegrable 0 1
  have hpoly : (∫ u in (0 : ℝ)..1, (9 / 8 : ℝ) * (1 - u ^ 2)) = 3 / 4 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h0 h2]
    simp only [intervalIntegral.integral_const, integral_pow]
    norm_num
  have hInt : (∫ u in (0 : ℝ)..1, corrKernel s u) ≤ 3 / 4 := by
    rw [← hpoly]
    exact intervalIntegral.integral_mono_on (by norm_num) hc
      (hp.intervalIntegrable 0 1) (fun u hu => corrKernel_le s u hs0 hs1 hu)
  have hpre : 0 ≤ 4 * s / Real.pi := div_nonneg (by positivity) Real.pi_pos.le
  calc
    corrIntegral s ≤ (4 * s / Real.pi) * (3 / 4) :=
      mul_le_mul_of_nonneg_left hInt hpre
    _ = 3 * s / Real.pi := by ring
    _ ≤ s := (div_le_iff₀ Real.pi_pos).2 (by nlinarith [Real.pi_gt_three])

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.CorrelationUpperBound
