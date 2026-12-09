import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDefectStage
set_option backward.isDefEq.respectTransparency false
/-! Original input discharges the actual non-FFT defect map's word bounds. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

private theorem defect_finite_envelope (raw words tables source pad first defects naturals logs
    second bins third samples p1 p2 p3 p4 primitive dp : ℕ) :
    let ctx := gaussianFFTContextPeak tables source pad first defects naturals logs
      second bins third samples p1 p2 p3 p4
    let base := raw + ctx + primitive + words
    let window := raw + (words + tables + source + pad + first + defects + dp)
    max base window ≤ base + dp := by
  dsimp only [gaussianFFTContextPeak]
  omega

theorem gaussian_parameter_defect_stage_upper (d t : ℕ) (input : GaussianDyadicArray d) :
    let r := generalFloorParameterDefectStageRun d t input
    r.selectedWordPeak ≤ r.previous.fftSetupWordPeak + r.defectPrimitivePeak := by
  dsimp only [generalFloorParameterDefectStageRun, generalFloorPreparedDefectStageRun]
  exact defect_finite_envelope _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem defect_map_peak {n : ℕ} (scale dc : ℤ)
    (xs : Vector GaussianDyadicScalar n) (j : Fin n) :
    (xs.map (gaussianDefectCoreLive scale dc))[j.val].peak =
      (gaussianDefectCoreLive scale dc xs[j.val]).peak := by
  simp only [Vector.getElem_map]

private theorem defect_stage_pad (d k : ℕ) (w : GaussianOuterSetupValues k)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    (gaussianBoundaryPad d w.count source).values.cast w.count_eq =
      (gaussianBoundaryPad d (2 ^ k) source).values := by
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_cast, gaussian_boundary_pad_values, Vector.getElem_ofFn]

private theorem defect_stage_table (b k : ℕ) :
    (gaussianScanFFTStorage b k).previous.previous = gaussianFFTDirectStorage b k := by
  rw [gaussian_scan_fft_storage_previous, gaussian_pi_fft_storage_previous]

private theorem defect_stage_counted_table (b k : ℕ) :
    (gaussianCountedDirectTable b k).table = gaussianDirectTwiddles b k :=
  (gaussian_counted_direct_table_correct b k).1

private theorem defect_stage_reference (d t : ℕ) (input : GaussianDyadicArray d) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let P := gaussianOptimizedPrecisions k s v
    let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
    (generalFloorParameterDefectStageRun d t input).defectPrimitivePeak =
      Finset.univ.sup (fun j : Fin (2 ^ k) =>
        (gaussianDefectCoreLive ((2 : ℤ) ^ s) ((2 : ℤ) ^ (2 * P.first + s) + (2 : ℤ) ^ (2 * P.first))
          q.first.values[j.val]).peak) := by
  dsimp only [generalFloorParameterDefectStageRun]
  rw [gaussian_parameter_scan_value]
  dsimp only [generalFloorPreparedDefectStageRun]
  simp only [defect_stage_pad, gaussian_outer_setup_scan_value, gaussianOuterSetupReference]
  dsimp only [gaussianParameterReference, GaussianParameterValues.precisions, generalFloorOptimizedResourceRun]
  simp only [Vector.getElem_ofFn, gaussianBinaryDefectSetup,
    defect_stage_table, gaussian_boundary_pad_values, gaussian_binary_source_array_value,
    gaussian_fft_primitive_positive_previous, gaussian_fft_lifetime_positive_previous,
    gaussian_fft_control_positive_value, gaussian_binary_positive_value,
    (gaussian_fft_direct_storage_correct _ _).2, defect_stage_counted_table,
    Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  funext j
  exact defect_map_peak _ _ _ j

private theorem defect_stage_original_work (d k s v : ℕ) (input : GaussianDyadicArray d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let P := gaussianOptimizedPrecisions k s v
    let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
    ∀ j : Fin (2 ^ k), ∀ z ∈ gaussianDefectWork P.first s q.first.values[j.val],
      z.natAbs.size ≤ 256 * (k + s + v + 16) := by
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  dsimp only
  intro j z hz
  change z ∈ gaussianDefectWork P.first s
    (generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)).first.values[j.val] at hz
  rw [gaussian_optimized_resource_first_eq, gaussian_short_shift_reencode_eq, gaussian_shift_reencode_eq] at hz
  dsimp only [generalFloorIntegerSamples] at hz
  rw [← gaussian_shared_positive_fft_eq] at hz
  apply (gaussian_family_defect_bits gaussianDirectTwiddles gaussian_direct_family_accurate
    d k s P.first (gaussianArrayInput input) hP j z hz).trans
  have hp := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * A ∧ P.log ≤ 32 * A ∧ P.half ≤ 32 * A ∧ P.last ≤ 32 * A at hp
  change 2 * P.first + s + 4 * k + 3 ≤ 256 * A
  dsimp only [A] at hp ⊢
  omega

/-- The actual defect map inherits a linear word audit, not the cubic exp budget. -/
theorem gaussian_parameter_defect_primitive_peak (d t : ℕ) (input : GaussianDyadicArray d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    (generalFloorParameterDefectStageRun d t input).defectPrimitivePeak ≤
      (2 : ℕ) ^ 31 * (k + s + v + 16) ^ 2 := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let W := 256 * A
  let P := gaussianOptimizedPrecisions k s v
  let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
  have hw := defect_stage_original_work d k s v input hP
  have harg : W + 4 ≤ 260 * A := by dsimp only [W, A]; omega
  have common : 8192 * (W + 4) ^ 2 ≤ (2 : ℕ) ^ 31 * A ^ 2 := by
    have hh := Nat.mul_le_mul_left 8192 (Nat.pow_le_pow_left harg 2)
    norm_num
    nlinarith only [hh, Nat.zero_le (A ^ 2)]
  dsimp only
  rw [defect_stage_reference]
  apply Finset.sup_le
  intro j _
  exact (gaussian_defect_live_peak P.first s W q.first.values[j.val] (hw j)).trans common

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
