import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicLogStage
set_option backward.isDefEq.respectTransparency false
/-! Original validity supplies the actual log calls' word and cutoff bounds. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

private theorem log_stage_pad (d k : ℕ) (w : GaussianOuterSetupValues k)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    (gaussianBoundaryPad d w.count source).values.cast w.count_eq =
      (gaussianBoundaryPad d (2 ^ k) source).values := by
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_cast, gaussian_boundary_pad_values, Vector.getElem_ofFn]

private theorem log_stage_table (b k : ℕ) :
    (gaussianScanFFTStorage b k).previous.previous = gaussianFFTDirectStorage b k := by
  rw [gaussian_scan_fft_storage_previous, gaussian_pi_fft_storage_previous]

private theorem log_stage_counted_table (b k : ℕ) :
    (gaussianCountedDirectTable b k).table = gaussianDirectTwiddles b k :=
  (gaussian_counted_direct_table_correct b k).1

private theorem log_stage_sup_eq {m : ℕ} (e b a s : ℕ) (xs : Vector GaussianDyadicScalar m) :
    Finset.univ.sup (fun j : Fin m => (gaussianIntegerLogLive e
      ((((xs.map (gaussianDefectCoreLive ((2 : ℤ) ^ s) ((2 : ℤ) ^ (2 * a + s) + (2 : ℤ) ^ (2 * a)))).map
        (fun z => z.previous)).map (fun z => gaussianScanIntToNat z.value)).map (fun z => z.value))[j.val] b).peak) =
    Finset.univ.sup (fun j : Fin m => (gaussianIntegerLogLive e (gaussianIntegerDefect a s xs[j.val]).toNat b).peak) := by
  simp only [Vector.getElem_map, gaussian_defect_live_previous, gaussian_binary_defect_core_value, gaussianScanIntToNat]

private theorem log_stage_terms (d k s v : ℕ) (input : GaussianDyadicArray d) (j : Fin (2 ^ k)) :
    let P := gaussianOptimizedPrecisions k s v
    let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
    q.logs[j.val].terms = gaussianLogTerms (2 * P.first + s)
      (gaussianIntegerDefect P.first s q.first.values[j.val]).toNat (P.log + 2) := by
  dsimp only [generalFloorOptimizedResourceRun]
  simp only [Vector.getElem_map, gaussianCountedIntegerLog]

private theorem log_stage_reference (d t : ℕ) (input : GaussianDyadicArray d) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let P := gaussianOptimizedPrecisions k s v
    let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
    (generalFloorParameterLogStageRun d t input).logScalarPeak =
      Finset.univ.sup (fun j : Fin (2 ^ k) =>
        (gaussianIntegerLogLive (2 * P.first + s)
          (gaussianIntegerDefect P.first s q.first.values[j.val]).toNat P.log).peak) := by
  dsimp only [generalFloorParameterLogStageRun]
  rw [gaussian_parameter_scan_value]
  dsimp only [generalFloorPreparedLogStageRun]
  rw [gaussian_log_array_live_peak_eq]
  simp only [log_stage_pad, gaussian_outer_setup_scan_value, gaussianOuterSetupReference]
  dsimp only [gaussianParameterReference, GaussianParameterValues.precisions, generalFloorOptimizedResourceRun]
  simp only [Vector.getElem_map, Vector.getElem_ofFn, gaussianBinaryDefectSetup,
    log_stage_table, gaussian_boundary_pad_values, gaussian_binary_source_array_value,
    gaussian_fft_primitive_positive_previous, gaussian_fft_lifetime_positive_previous,
    gaussian_fft_control_positive_value, gaussian_binary_positive_value,
    (gaussian_fft_direct_storage_correct _ _).2, log_stage_counted_table,
    gaussian_defect_live_previous, gaussian_binary_defect_core_value, gaussianScanIntToNat,
    Nat.cast_pow, Nat.cast_ofNat]

private theorem log_stage_budget (A n : ℕ) (hA : 16 ≤ A) (hn : n ≤ 512 * A) :
    16 * (n + 1) * (65536 * (128 * A) ^ 2 + 16) +
      32768 * (65536 * (128 * A) ^ 2 + 16) ^ 2 ≤ (2 : ℕ) ^ 80 * A ^ 4 := by
  have h1 : 1 ≤ A ^ 2 := one_le_pow₀ (by omega)
  have h3 : A ^ 3 ≤ A ^ 4 := pow_le_pow_right₀ (by omega) (by decide)
  have hn1 : n + 1 ≤ 513 * A := by omega
  have hw : 65536 * (128 * A) ^ 2 + 16 ≤ (2 : ℕ) ^ 31 * A ^ 2 := by
    norm_num
    nlinarith only [h1]
  calc
    _ ≤ 16 * (513 * A) * ((2 : ℕ) ^ 31 * A ^ 2) +
      32768 * ((2 : ℕ) ^ 31 * A ^ 2) ^ 2 := by gcongr
    _ ≤ _ := by
      norm_num
      nlinarith only [h3, Nat.zero_le (A ^ 4)]

/-- Original numerical validity controls all log work, without a caller-supplied trace. -/
theorem gaussian_parameter_log_scalar_peak (d t : ℕ) (input : GaussianDyadicArray d)
    (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    (generalFloorParameterLogStageRun d t input).logScalarPeak ≤ (2 : ℕ) ^ 80 * (k + s + v + 16) ^ 4 := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let P := gaussianOptimizedPrecisions k s v
  let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
  have hfit : d + 1 ≤ 2 ^ k := by
    have h := (gaussian_sqrt_grid_sufficient d s hd (by dsimp only [s]; omega)).2.1
    change 2 * d < 2 ^ k at h
    omega
  have hw := gaussian_optimized_log_work d k s v (gaussianArrayInput input) hfit hP
  dsimp only
  rw [log_stage_reference]
  apply Finset.sup_le
  intro j _
  let u := (gaussianIntegerDefect P.first s q.first.values[j.val]).toNat
  have h := hw j
  have hn : gaussianLogTerms (2 * P.first + s) u (P.log + 2) ≤ 512 * A := by
    have ht := h.2.2.1
    rw [log_stage_terms d k s v input j] at ht
    exact ht
  exact (gaussian_integer_log_live_peak (2 * P.first + s) u P.log _ h.2.2.2).trans
    (log_stage_budget A _ (by dsimp only [A]; omega) hn)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
