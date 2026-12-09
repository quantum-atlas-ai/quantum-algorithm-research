import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpStage
set_option backward.isDefEq.respectTransparency false
/-! The original third-FFT work audit bounds the actual new exp children. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem exp_stage_pad (d k : ℕ) (w : GaussianOuterSetupValues k)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    (gaussianBoundaryPad d w.count source).values.cast w.count_eq =
      (gaussianBoundaryPad d (2 ^ k) source).values := by
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_cast, gaussian_boundary_pad_values, Vector.getElem_ofFn]

private theorem exp_stage_table (b k : ℕ) :
    (gaussianScanFFTStorage b k).previous.previous = gaussianFFTDirectStorage b k := by
  rw [gaussian_scan_fft_storage_previous, gaussian_pi_fft_storage_previous]

private theorem exp_stage_counted_table (b k : ℕ) :
    (gaussianCountedDirectTable b k).table = gaussianDirectTwiddles b k :=
  (gaussian_counted_direct_table_correct b k).1

private theorem exp_stage_reference (d t : ℕ) (input : GaussianDyadicArray d) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let P := gaussianOptimizedPrecisions k s v
    let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
    (generalFloorParameterExpStageRun d t input).expScalarPeak =
      (gaussianExpLiveSplitArray P.half (s + 2) P.last q.third.values).expScalarPeak := by
  dsimp only [generalFloorParameterExpStageRun]
  rw [gaussian_parameter_scan_value]
  dsimp only [generalFloorPreparedExpStageRun]
  simp only [exp_stage_pad, gaussian_outer_setup_lifetime_previous, gaussian_outer_setup_scan_value,
    gaussianOuterSetupReference]
  dsimp only [gaussianParameterReference, GaussianParameterValues.precisions, generalFloorOptimizedResourceRun]
  simp only [exp_stage_table, gaussian_boundary_pad_values, gaussian_binary_source_array_value,
    gaussian_log_array_live_previous, gaussian_scan_log_array_values, gaussian_defect_live_previous,
    gaussian_fft_primitive_previous, gaussian_fft_primitive_positive_previous,
    gaussian_fft_lifetime_previous, gaussian_fft_lifetime_positive_previous,
    Vector.getElem_ofFn, Vector.getElem_map, Vector.map_map, Function.comp_def,
    gaussianScanIntToNat, gaussian_fft_control_positive_value, gaussian_fft_control_value,
    (gaussian_fft_direct_storage_correct _ _).2, exp_stage_counted_table,
    gaussian_binary_positive_value, gaussian_binary_fft_value, gaussianBinaryDefectSetup,
    gaussian_binary_defect_core_value, gaussian_binary_half_value, Nat.cast_pow, Nat.cast_ofNat]

private theorem exp_stage_numeric_bound (A T : ℕ) (hA : 16 ≤ A) (hT : T ≤ 512 * A) :
    128 * T * (65536 * (128 * A) ^ 3 + 32) +
      1048576 * (65536 * (128 * A) ^ 3 + 32) ^ 2 ≤ (2 : ℕ) ^ 100 * A ^ 6 := by
  have h13 : A ≤ A ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ A by omega) (by decide : 1 ≤ 3)
  have h46 : A ^ 4 ≤ A ^ 6 := pow_le_pow_right₀ (by omega : 1 ≤ A) (by decide)
  have hW : 65536 * (128 * A) ^ 3 + 32 ≤ (2 : ℕ) ^ 38 * A ^ 3 := by
    norm_num
    nlinarith only [h13, hA]
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 128 hT) hW
  have hs := Nat.mul_le_mul_left 1048576 (Nat.pow_le_pow_left hW 2)
  norm_num at hm hs ⊢
  nlinarith only [hm, hs, h46, Nat.zero_le (A ^ 6)]

/-- G417: original input validity, not supplied internal words, gives the scalar maximum. -/
theorem gaussian_parameter_exp_stage_peak (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    (generalFloorParameterExpStageRun d t input).expScalarPeak ≤ (2 : ℕ) ^ 100 * (k + s + v + 16) ^ 6 := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  let W := 65536 * (128 * A) ^ 3
  let T := gaussianSplitExpLoopSteps (s + 2) P.last
  let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
  have hfit : d + 1 ≤ 2 ^ k := by
    have h := (gaussian_sqrt_grid_sufficient d s hd (by dsimp only [s]; omega)).2.1
    change 2 * d < 2 ^ k at h
    omega
  have hA : 16 ≤ A := by dsimp only [A]; omega
  have he := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * A ∧ P.log ≤ 32 * A ∧ P.half ≤ 32 * A ∧ P.last ≤ 32 * A at he
  have hs : s + 2 ≤ A := by dsimp only [A]; omega
  have hT : T ≤ 512 * A := by
    have h := gaussian_split_exp_loop_steps_bound (s + 2) P.last
    change T ≤ 2 * P.last + 16 * (s + 2) + 128 at h
    omega
  have hw (j : Fin (2 ^ k)) : GaussianSplitAllWorkBounded P.half q.third.values[j.val] (s + 2) P.last W := by
    dsimp only [q]
    rw [gaussian_optimized_resource_third_eq]
    exact gaussian_optimized_full_split_work d k s v (gaussianArrayInput input) hfit hP j
  have hp := gaussian_exp_split_array_lifetime_peak P.half (s + 2) P.last (2 ^ k) W q.third.values hw
  dsimp only
  rw [exp_stage_reference]
  exact hp.trans (exp_stage_numeric_bound A T hA hT)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
