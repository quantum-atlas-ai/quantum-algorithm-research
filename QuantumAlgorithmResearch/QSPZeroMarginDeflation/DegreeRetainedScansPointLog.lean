import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeRetainedScansRecords
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicLogScanPipeline
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryPointwise
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTControlPipeline
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBoundaryPipeline
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private abbrev pointLogParameters (k s v : ℕ) : GaussianParameterValues :=
  let P := gaussianOptimizedPrecisions k s v
  ⟨s, k, v, P.first, P.log, P.half, P.last, P.last + k⟩

private def retainedPointLogFee (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) : ℕ × ℕ :=
  let setup := (generalFloorPreparedExpStageRun d p source).previous.previous.previous.previous
  let boundary := setup.previous.previous.previous.previous
  let log := setup.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous
  (log.stages.pointCharge + gaussianFFTControlStageCharge log.stages + boundary.boundaryCharge, log.logCharge)

private theorem retained_point_log_fee_fields (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    let log := (generalFloorPreparedParameterExpRun d p source).previous.previous
    retainedPointLogFee d p source =
      (log.stages.pointCharge + gaussianFFTControlStageCharge log.stages +
        (generalFloorPreparedBoundaryRun d p source).boundaryCharge, log.logCharge) := by
  dsimp only [retainedPointLogFee]
  simp only [degree_exp_prepared_setup, gaussian_prepared_setup_live_previous,
    gaussian_prepared_fft_primitive_previous, gaussian_prepared_fft_context_previous,
    gaussian_prepared_fft_lifetime_previous, gaussian_prepared_boundary_previous,
    gaussian_prepared_table_scan_previous, gaussian_prepared_controlled_split_previous,
    gaussian_prepared_assembly_previous, gaussian_prepared_reduction_previous,
    gaussian_prepared_pi_previous]

private theorem parameter_exp_reference (d k s v : ℕ)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    generalFloorPreparedParameterExpRun d (pointLogParameters k s v) source =
      generalFloorPreparedExtendedExpRun d k s v source := rfl

private theorem generic_point_charge (d k s v : ℕ) (input : GaussianDyadicArray d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let source := (gaussianBinarySourceArray d (gaussianOptimizedPrecisions k s v).first input).values
    (generalFloorPreparedControlRun d k s v source).pointCharge ≤
      (2 : ℕ) ^ 29 * 2 ^ k * (k + s + v + 16) ^ 3 := by
  have h := gaussian_binary_pointwise_point_charge d k s v input hfit hP
  have he := congrArg GaussianBinaryPointwiseKernel.pointCharge
    (gaussian_prepared_control_value d k s v
      (gaussianBinarySourceArray d (gaussianOptimizedPrecisions k s v).first input).values)
  change (generalFloorPreparedControlRun d k s v
    (gaussianBinarySourceArray d (gaussianOptimizedPrecisions k s v).first input).values).pointCharge =
      (generalFloorBinaryPointwiseRun d k s v input).stage.pointCharge at he
  exact he.le.trans h

private theorem generic_padding_charge (d k s v : ℕ)
    (source : Vector GaussianDyadicScalar (d + 1)) (hfit : d + 1 ≤ 2 ^ k) :
    (generalFloorPreparedBoundaryRun d (pointLogParameters k s v) source).boundaryCharge ≤
      1024 * 2 ^ k * (k + s + v + 16) := by
  let N := 2 ^ k
  let A := k + s + v + 16
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hds : (d + 1).size ≤ k + 1 := by
    simpa only [N, Nat.size_pow] using Nat.size_le_size hfit
  have hNs : N.size = k + 1 := by simp only [N, Nat.size_pow]
  have harg : (d + 1).size + N.size + 8 ≤ 4 * A := by dsimp only [A]; omega
  have hNN : N + 1 ≤ 2 * N := by omega
  have hp := (gaussian_boundary_pad_certificate d N source).2
  change (gaussianBoundaryPad d N source).charge ≤ 1024 * N * A
  calc
    _ ≤ 128 * (N + 1) * ((d + 1).size + N.size + 8) := hp
    _ ≤ 128 * (2 * N) * (4 * A) := by gcongr
    _ = _ := by ring

private theorem point_control_budget (N A : ℕ) (hA : 1 ≤ A) :
    (2 : ℕ) ^ 29 * N * A ^ 3 + (2 : ℕ) ^ 35 * N * A ^ 3 + 1024 * N * A ≤
      (2 : ℕ) ^ 40 * N * A ^ 3 := by
  have h13 : A ≤ A ^ 3 := by simpa only [pow_one] using pow_le_pow_right₀ hA (by decide : 1 ≤ 3)
  have hh := Nat.mul_le_mul_left (1024 * N) h13
  norm_num at hh ⊢
  nlinarith only [hh, Nat.zero_le (N * A ^ 3)]

private theorem generic_point_log_sum (d k s v : ℕ) (input : GaussianDyadicArray d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let p := pointLogParameters k s v
    let source := (gaussianBinarySourceArray d p.first input).values
    let log := (generalFloorPreparedParameterExpRun d p source).previous.previous
    log.stages.pointCharge + gaussianFFTControlStageCharge log.stages +
        (generalFloorPreparedBoundaryRun d p source).boundaryCharge ≤
          (2 : ℕ) ^ 40 * 2 ^ k * (k + s + v + 16) ^ 3 ∧
      log.logCharge ≤ (2 : ℕ) ^ 94 * 2 ^ k * (k + s + v + 16) ^ 5 := by
  have hp := generic_point_charge d k s v input hfit hP
  have hc := gaussian_fft_control_stage_bound d k s v input hfit hP
  have hb := generic_padding_charge d k s v
    (gaussianBinarySourceArray d (gaussianOptimizedPrecisions k s v).first input).values hfit
  have hl := gaussian_log_control_stage_charge d k s v input hfit hP
  have hpc := (Nat.add_le_add (Nat.add_le_add hp hc) hb).trans
    (point_control_budget (2 ^ k) (k + s + v + 16) (by omega))
  have hlog : (generalFloorPreparedLogControlRun d k s v
      (gaussianBinarySourceArray d (gaussianOptimizedPrecisions k s v).first input).values).logCharge ≤
        (2 : ℕ) ^ 94 * 2 ^ k * (k + s + v + 16) ^ 5 := by
    exact hl.trans (by norm_num)
  dsimp only
  simp only [parameter_exp_reference, gaussian_prepared_extended_exp_previous,
    gaussian_prepared_split_control_previous, gaussian_prepared_log_control_stages]
  exact ⟨hpc, hlog⟩

/-- R77/G449: complete frozen point/control/padding and log scan contract. -/
theorem degree_retained_point_log_charge :
    ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let w := degreeRetainedScanRun d t input
  w.pointControlCharge ≤ (2 : ℕ) ^ 40 * 2 ^ k * A ^ 3 ∧
  w.logCharge ≤ (2 : ℕ) ^ 94 * 2 ^ k * A ^ 5 := by
  intro d t input _hd hP
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  change (retainedPointLogFee d (gramCauchyDegreePlan d t).value
    (gaussianBinarySourceArray d (gramCauchyDegreePlan d t).value.first input).values).1 ≤
      (2 : ℕ) ^ 40 * 2 ^ k * A ^ 3 ∧
    (retainedPointLogFee d (gramCauchyDegreePlan d t).value
      (gaussianBinarySourceArray d (gramCauchyDegreePlan d t).value.first input).values).2 ≤
        (2 : ℕ) ^ 94 * 2 ^ k * A ^ 5
  rw [retained_point_log_fee_fields, (gram_cauchy_degree_plan_values d t).2.1]
  exact generic_point_log_sum d k s v input (degree_retained_scan_fit d t) hP

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
