import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeRetainedScansRecords
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicPiPipeline
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicReductionPipeline
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAssemblyPipeline
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitControlPipeline
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

private abbrev algebraParameters (k s v : ℕ) : GaussianParameterValues :=
  let P := gaussianOptimizedPrecisions k s v
  ⟨s, k, v, P.first, P.log, P.half, P.last, P.last + k⟩

private theorem pi_counted_table_value (b k : ℕ) :
    (gaussianCountedDirectTable b k).table = gaussianDirectTwiddles b k :=
  (gaussian_counted_direct_table_correct b k).1

private theorem pi_control_reference_charge (d k s v : ℕ) (input : GaussianDyadicArray d) :
    let P := gaussianOptimizedPrecisions k s v
    let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
    (generalFloorPreparedPiRun d (algebraParameters k s v) (gaussianBinarySourceArray d (algebraParameters k s v).first input).values).piCharge =
      (gaussianScanPi (P.first + 4)).charge + (gaussianScanPi (P.log + 4)).charge +
      (gaussianScanPi (P.half + 4)).charge + (gaussianScanPi (P.last + 4)).charge +
      (gaussianPiSplitArray P.half (s + 2) P.last q.third.values).piCharge := by
  dsimp only [generalFloorPreparedPiRun, algebraParameters, GaussianParameterValues.precisions,
    generalFloorOptimizedResourceRun]
  simp only [gaussian_pi_fft_storage_previous, gaussian_binary_source_array_value,
    gaussian_scan_log_array_values, Vector.getElem_ofFn, Vector.getElem_map, Vector.map_map,
    Function.comp_def, gaussianScanIntToNat, gaussian_fft_control_positive_value,
    gaussian_fft_control_value, (gaussian_fft_direct_storage_correct _ _).2, pi_counted_table_value,
    gaussian_binary_positive_value, gaussian_binary_fft_value, gaussianBinaryDefectSetup,
    gaussian_binary_defect_core_value, gaussian_binary_half_value, Nat.cast_pow, Nat.cast_ofNat]
  rfl


private theorem generic_pi_charge (d k s v : ℕ) (input : GaussianDyadicArray d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    (generalFloorPreparedPiRun d (algebraParameters k s v)
      (gaussianBinarySourceArray d (algebraParameters k s v).first input).values).piCharge ≤
        (2 : ℕ) ^ 67 * 2 ^ k * (k + s + v + 16) ^ 5 := by
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  let third := generalFloorOptimizedHalfRun d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianShortShiftReencode (gaussianArrayInput input) P.first)
  have hA : 16 ≤ A := by dsimp only [A]; omega
  have hk : k ≤ A := by dsimp only [A]; omega
  have hs : s + 2 ≤ A := by dsimp only [A]; omega
  have hsz : (s + 2).size ≤ s + 2 := Nat.size_le.mpr Nat.lt_two_pow_self
  have he := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * A ∧ P.log ≤ 32 * A ∧ P.half ≤ 32 * A ∧ P.last ≤ 32 * A at he
  have point (j : Fin (2 ^ k)) :
      (gaussianPiSplitCore P.half third.values[j.val] (s + 2) P.last).piCharge ≤ (2 : ℕ) ^ 65 * A ^ 5 := by
    have hx := gaussian_optimized_half_bits d k s v (gaussianArrayInput input) hfit hP j
    change GaussianScalarBits third.values[j.val] (P.half + k + (s + 2).size + 2) at hx
    have harg : gaussianSplitPrecision (s + 2) P.last + third.values[j.val].2.natAbs.size + 10 ≤ 128 * A := by
      dsimp only [gaussianSplitPrecision]
      have hy := hx.2
      omega
    calc
      _ ≤ (2 : ℕ) ^ 30 * (gaussianSplitPrecision (s + 2) P.last + third.values[j.val].2.natAbs.size + 10) ^ 5 :=
        (gaussian_pi_split_certificate P.half (s + 2) P.last third.values[j.val]).2.2
      _ ≤ (2 : ℕ) ^ 30 * (128 * A) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg 5)
      _ = _ := by ring
  have hsum : (gaussianPiSplitArray P.half (s + 2) P.last third.values).piCharge ≤ (2 : ℕ) ^ 65 * 2 ^ k * A ^ 5 := by
    simp only [gaussianPiSplitArray, Vector.getElem_map]
    calc
      _ ≤ ∑ _j : Fin (2 ^ k), (2 : ℕ) ^ 65 * A ^ 5 := Finset.sum_le_sum (fun j _ => point j)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have table (b : ℕ) (hb : b ≤ 32 * A) : (gaussianScanPi (b + 4)).charge ≤ (2 : ℕ) ^ 60 * A ^ 5 := by
    calc
      _ ≤ (2 : ℕ) ^ 30 * (b + 12) ^ 5 := (gaussian_pi_fft_storage_certificate b k).2.2
      _ ≤ (2 : ℕ) ^ 30 * (64 * A) ^ 5 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : b + 12 ≤ 64 * A) 5)
      _ = _ := by ring
  have h1 := table P.first he.1
  have h2 := table P.log he.2.1
  have h3 := table P.half he.2.2.1
  have h4 := table P.last he.2.2.2
  have hAN : A ^ 5 ≤ 2 ^ k * A ^ 5 := Nat.le_mul_of_pos_left _ (by positivity)
  rw [pi_control_reference_charge, gaussian_optimized_resource_third_eq]
  change (gaussianScanPi (P.first + 4)).charge + (gaussianScanPi (P.log + 4)).charge +
    (gaussianScanPi (P.half + 4)).charge + (gaussianScanPi (P.last + 4)).charge +
    (gaussianPiSplitArray P.half (s + 2) P.last third.values).piCharge ≤ (2 : ℕ) ^ 67 * 2 ^ k * A ^ 5
  norm_num at h1 h2 h3 h4 hsum ⊢
  nlinarith only [h1, h2, h3, h4, hsum, hAN, Nat.zero_le (2 ^ k * A ^ 5)]


private theorem reduction_counted_table_value (b k : ℕ) :
    (gaussianCountedDirectTable b k).table = gaussianDirectTwiddles b k :=
  (gaussian_counted_direct_table_correct b k).1

private theorem reduction_control_reference_charge (d k s v : ℕ) (input : GaussianDyadicArray d) :
    let P := gaussianOptimizedPrecisions k s v
    let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
    (generalFloorPreparedReductionRun d (algebraParameters k s v) (gaussianBinarySourceArray d (algebraParameters k s v).first input).values).reductionCharge =
      (gaussianReductionSplitArray P.half (s + 2) P.last q.third.values).reductionCharge := by
  dsimp only [generalFloorPreparedReductionRun, algebraParameters, GaussianParameterValues.precisions,
    generalFloorOptimizedResourceRun]
  simp only [gaussian_pi_fft_storage_previous, gaussian_binary_source_array_value,
    gaussian_scan_log_array_values, Vector.getElem_ofFn, Vector.getElem_map, Vector.map_map,
    Function.comp_def, gaussianScanIntToNat, gaussian_fft_control_positive_value,
    gaussian_fft_control_value, (gaussian_fft_direct_storage_correct _ _).2, reduction_counted_table_value,
    gaussian_binary_positive_value, gaussian_binary_fft_value, gaussianBinaryDefectSetup,
    gaussian_binary_defect_core_value, gaussian_binary_half_value, Nat.cast_pow, Nat.cast_ofNat]


private theorem generic_reduction_charge (d k s v : ℕ) (input : GaussianDyadicArray d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    (generalFloorPreparedReductionRun d (algebraParameters k s v)
      (gaussianBinarySourceArray d (algebraParameters k s v).first input).values).reductionCharge ≤
        (2 : ℕ) ^ 80 * 2 ^ k * (k + s + v + 16) ^ 5 := by
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  let third := generalFloorOptimizedHalfRun d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianShortShiftReencode (gaussianArrayInput input) P.first)
  have hA : 16 ≤ A := by dsimp only [A]; omega
  have hk : k ≤ A := by dsimp only [A]; omega
  have hs : s + 2 ≤ A := by dsimp only [A]; omega
  have hsz : (s + 2).size ≤ s + 2 := Nat.size_le.mpr Nat.lt_two_pow_self
  have he := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * A ∧ P.log ≤ 32 * A ∧ P.half ≤ 32 * A ∧ P.last ≤ 32 * A at he
  have point (j : Fin (2 ^ k)) :
      (gaussianReductionSplitCore P.half third.values[j.val] (s + 2) P.last).reductionCharge ≤ (2 : ℕ) ^ 80 * A ^ 5 := by
    have hx := gaussian_optimized_half_bits d k s v (gaussianArrayInput input) hfit hP j
    change GaussianScalarBits third.values[j.val] (P.half + k + (s + 2).size + 2) at hx
    have harg : P.half + gaussianSplitPrecision (s + 2) P.last + third.values[j.val].2.natAbs.size + 80 ≤ 256 * A := by
      dsimp only [gaussianSplitPrecision]
      have hy := hx.2
      omega
    calc
      _ ≤ (2 : ℕ) ^ 40 * (P.half + gaussianSplitPrecision (s + 2) P.last + third.values[j.val].2.natAbs.size + 80) ^ 5 :=
        (gaussian_reduction_split_certificate P.half (s + 2) P.last third.values[j.val]).2
      _ ≤ (2 : ℕ) ^ 40 * (256 * A) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg 5)
      _ = _ := by ring
  rw [reduction_control_reference_charge, gaussian_optimized_resource_third_eq]
  change (gaussianReductionSplitArray P.half (s + 2) P.last third.values).reductionCharge ≤ _
  simp only [gaussianReductionSplitArray, Vector.getElem_map]
  calc
    _ ≤ ∑ _j : Fin (2 ^ k), (2 : ℕ) ^ 80 * A ^ 5 := Finset.sum_le_sum (fun j _ => point j)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring


private theorem assembly_counted_table_value (b k : ℕ) :
    (gaussianCountedDirectTable b k).table = gaussianDirectTwiddles b k :=
  (gaussian_counted_direct_table_correct b k).1

private theorem assembly_control_reference_charge (d k s v : ℕ) (input : GaussianDyadicArray d) :
    let P := gaussianOptimizedPrecisions k s v
    let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
    (generalFloorPreparedAssemblyRun d (algebraParameters k s v) (gaussianBinarySourceArray d (algebraParameters k s v).first input).values).assemblyCharge =
      (gaussianAssemblySplitArray P.half (s + 2) P.last q.third.values).assemblyCharge := by
  dsimp only [generalFloorPreparedAssemblyRun, algebraParameters, GaussianParameterValues.precisions,
    generalFloorOptimizedResourceRun]
  simp only [gaussian_pi_fft_storage_previous, gaussian_binary_source_array_value,
    gaussian_scan_log_array_values, Vector.getElem_ofFn, Vector.getElem_map, Vector.map_map,
    Function.comp_def, gaussianScanIntToNat, gaussian_fft_control_positive_value,
    gaussian_fft_control_value, (gaussian_fft_direct_storage_correct _ _).2, assembly_counted_table_value,
    gaussian_binary_positive_value, gaussian_binary_fft_value, gaussianBinaryDefectSetup,
    gaussian_binary_defect_core_value, gaussian_binary_half_value, Nat.cast_pow, Nat.cast_ofNat]



private theorem generic_assembly_charge (d k s v : ℕ) (input : GaussianDyadicArray d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    (generalFloorPreparedAssemblyRun d (algebraParameters k s v)
      (gaussianBinarySourceArray d (algebraParameters k s v).first input).values).assemblyCharge ≤
        (2 : ℕ) ^ 100 * 2 ^ k * (k + s + v + 16) ^ 6 := by
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  let W := 65536 * (128 * A) ^ 3
  let third := generalFloorOptimizedHalfRun d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianShortShiftReencode (gaussianArrayInput input) P.first)
  have hA : 16 ≤ A := by dsimp only [A]; omega
  have h13 : A ≤ A ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ A) (by decide : 1 ≤ 3)
  have hU : W + 16 ≤ (2 : ℕ) ^ 38 * A ^ 3 := by
    dsimp only [W]
    norm_num
    nlinarith only [hA, h13]
  have point (j : Fin (2 ^ k)) :
      (gaussianAssemblySplitCore P.half third.values[j.val] (s + 2) P.last).assemblyCharge ≤ (2 : ℕ) ^ 100 * A ^ 6 := by
    have hw := gaussian_optimized_full_split_work d k s v (gaussianArrayInput input) hfit hP j
    calc
      _ ≤ 16777216 * (W + 16) ^ 2 :=
        (gaussian_assembly_split_certificate P.half (s + 2) P.last third.values[j.val]).2 W hw
      _ ≤ 16777216 * ((2 : ℕ) ^ 38 * A ^ 3) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU 2)
      _ = _ := by ring
  rw [assembly_control_reference_charge, gaussian_optimized_resource_third_eq]
  change (gaussianAssemblySplitArray P.half (s + 2) P.last third.values).assemblyCharge ≤ _
  simp only [gaussianAssemblySplitArray, Vector.getElem_map]
  calc
    _ ≤ ∑ _j : Fin (2 ^ k), (2 : ℕ) ^ 100 * A ^ 6 := Finset.sum_le_sum (fun j _ => point j)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring


private theorem controlled_counted_table_value (b k : ℕ) :
    (gaussianCountedDirectTable b k).table = gaussianDirectTwiddles b k :=
  (gaussian_counted_direct_table_correct b k).1

private theorem controlled_reference_charge (d k s v : ℕ) (input : GaussianDyadicArray d) :
    let P := gaussianOptimizedPrecisions k s v
    let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
    (generalFloorPreparedControlledSplitRun d (algebraParameters k s v) (gaussianBinarySourceArray d (algebraParameters k s v).first input).values).setupCharge =
      (gaussianControlledSplitArray P.half (s + 2) P.last q.third.values).setupCharge := by
  dsimp only [generalFloorPreparedControlledSplitRun, algebraParameters, GaussianParameterValues.precisions,
    generalFloorOptimizedResourceRun]
  simp only [gaussian_pi_fft_storage_previous, gaussian_binary_source_array_value,
    gaussian_scan_log_array_values, Vector.getElem_ofFn, Vector.getElem_map, Vector.map_map,
    Function.comp_def, gaussianScanIntToNat, gaussian_fft_control_positive_value,
    gaussian_fft_control_value, (gaussian_fft_direct_storage_correct _ _).2, controlled_counted_table_value,
    gaussian_binary_positive_value, gaussian_binary_fft_value, gaussianBinaryDefectSetup,
    gaussian_binary_defect_core_value, gaussian_binary_half_value, Nat.cast_pow, Nat.cast_ofNat]

private theorem generic_split_setup_charge (d k s v : ℕ) (input : GaussianDyadicArray d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    (generalFloorPreparedControlledSplitRun d (algebraParameters k s v)
      (gaussianBinarySourceArray d (algebraParameters k s v).first input).values).setupCharge ≤
        (2 : ℕ) ^ 56 * 2 ^ k * (k + s + v + 16) ^ 3 := by
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  let W := 65536 * (128 * A) ^ 3
  let T := gaussianSplitExpLoopSteps (s + 2) P.last
  let p := gaussianSplitPrecision (s + 2) P.last
  let third := generalFloorOptimizedHalfRun d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianShortShiftReencode (gaussianArrayInput input) P.first)
  have hA : 16 ≤ A := by dsimp only [A]; omega
  have h13 : A ≤ A ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ A) (by decide : 1 ≤ 3)
  have he := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * A ∧ P.log ≤ 32 * A ∧ P.half ≤ 32 * A ∧ P.last ≤ 32 * A at he
  have hs : s + 2 ≤ A := by dsimp only [A]; omega
  have hk : k ≤ A := by dsimp only [A]; omega
  have hsz : (s + 2).size ≤ s + 2 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hT : T ≤ 512 * A := by
    have h := gaussian_split_exp_loop_steps_bound (s + 2) P.last
    change T ≤ 2 * P.last + 16 * (s + 2) + 128 at h
    omega
  have hp : p ≤ 36 * A := by dsimp only [p, gaussianSplitPrecision]; omega
  have point (j : Fin (2 ^ k)) :
      (gaussianControlledSplitCore P.half third.values[j.val] (s + 2) P.last).setupCharge ≤ (2 : ℕ) ^ 56 * A ^ 3 := by
    have hw := gaussian_optimized_full_split_work d k s v (gaussianArrayInput input) hfit hP j
    have hx := gaussian_optimized_half_bits d k s v (gaussianArrayInput input) hfit hP j
    change GaussianScalarBits third.values[j.val] (P.half + k + (s + 2).size + 2) at hx
    have hy : third.values[j.val].2.natAbs.size ≤ 36 * A := by have h := hx.2; omega
    have hU : W + T + p + third.values[j.val].2.natAbs.size + 64 ≤ (2 : ℕ) ^ 38 * A ^ 3 := by
      dsimp only [W]
      norm_num
      nlinarith only [hT, hp, hy, hA, h13]
    calc
      _ ≤ 262144 * (W + T + p + third.values[j.val].2.natAbs.size + 64) :=
        (gaussian_controlled_split_certificate P.half (s + 2) P.last third.values[j.val]).2 W hw
      _ ≤ 262144 * ((2 : ℕ) ^ 38 * A ^ 3) := Nat.mul_le_mul_left _ hU
      _ = _ := by ring
  rw [controlled_reference_charge, gaussian_optimized_resource_third_eq]
  change (gaussianControlledSplitArray P.half (s + 2) P.last third.values).setupCharge ≤ _
  simp only [gaussianControlledSplitArray, Vector.getElem_map]
  calc
    _ ≤ ∑ _j : Fin (2 ^ k), (2 : ℕ) ^ 56 * A ^ 3 := Finset.sum_le_sum (fun j _ => point j)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

private def retainedAlgebraFee (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) : ℕ :=
  let setup := (generalFloorPreparedExpStageRun d p source).previous.previous.previous.previous
  let control := setup.previous.previous.previous.previous.previous.previous
  let assembly := control.previous
  let reduction := assembly.previous
  let pi := reduction.previous
  pi.piCharge + reduction.reductionCharge + assembly.assemblyCharge + control.setupCharge

private theorem retained_algebra_fee_fields (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    retainedAlgebraFee d p source =
      (generalFloorPreparedPiRun d p source).piCharge +
      (generalFloorPreparedReductionRun d p source).reductionCharge +
      (generalFloorPreparedAssemblyRun d p source).assemblyCharge +
      (generalFloorPreparedControlledSplitRun d p source).setupCharge := by
  dsimp only [retainedAlgebraFee]
  simp only [degree_exp_prepared_setup, gaussian_prepared_setup_live_previous,
    gaussian_prepared_fft_primitive_previous, gaussian_prepared_fft_context_previous,
    gaussian_prepared_fft_lifetime_previous, gaussian_prepared_boundary_previous,
    gaussian_prepared_table_scan_previous, gaussian_prepared_controlled_split_previous,
    gaussian_prepared_assembly_previous, gaussian_prepared_reduction_previous]

private theorem algebra_sum_budget (N A : ℕ) (hA : 1 ≤ A) :
    (2 : ℕ) ^ 67 * N * A ^ 5 + (2 : ℕ) ^ 80 * N * A ^ 5 +
      (2 : ℕ) ^ 100 * N * A ^ 6 + (2 : ℕ) ^ 56 * N * A ^ 3 ≤
      (2 : ℕ) ^ 104 * N * A ^ 6 := by
  have h56 : A ^ 5 ≤ A ^ 6 := pow_le_pow_right₀ hA (by decide)
  have h36 : A ^ 3 ≤ A ^ 6 := pow_le_pow_right₀ hA (by decide)
  have h1 := Nat.mul_le_mul_left ((2 : ℕ) ^ 67 * N) h56
  have h2 := Nat.mul_le_mul_left ((2 : ℕ) ^ 80 * N) h56
  have h4 := Nat.mul_le_mul_left ((2 : ℕ) ^ 56 * N) h36
  norm_num at h1 h2 h4 ⊢
  nlinarith only [h1, h2, h4, Nat.zero_le (N * A ^ 6)]

private theorem generic_algebra_sum (d k s v : ℕ) (input : GaussianDyadicArray d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let p := algebraParameters k s v
    let source := (gaussianBinarySourceArray d p.first input).values
    (generalFloorPreparedPiRun d p source).piCharge +
      (generalFloorPreparedReductionRun d p source).reductionCharge +
      (generalFloorPreparedAssemblyRun d p source).assemblyCharge +
      (generalFloorPreparedControlledSplitRun d p source).setupCharge ≤
      (2 : ℕ) ^ 104 * 2 ^ k * (k + s + v + 16) ^ 6 := by
  have h1 := generic_pi_charge d k s v input hfit hP
  have h2 := generic_reduction_charge d k s v input hfit hP
  have h3 := generic_assembly_charge d k s v input hfit hP
  have h4 := generic_split_setup_charge d k s v input hfit hP
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4).trans
    (algebra_sum_budget (2 ^ k) (k + s + v + 16) (by omega))

/-- R77/G451: full frozen actual pi/reduction/assembly/setup fee. -/
theorem degree_retained_algebra_charge :
    ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let w := degreeRetainedScanRun d t input
  w.algebraCharge ≤ (2 : ℕ) ^ 104 * 2 ^ k * (k + s + v + 16) ^ 6 := by
  intro d t input _hd hP
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  change retainedAlgebraFee d (gramCauchyDegreePlan d t).value
    (gaussianBinarySourceArray d (gramCauchyDegreePlan d t).value.first input).values ≤ _
  rw [retained_algebra_fee_fields, (gram_cauchy_degree_plan_values d t).2.1]
  exact generic_algebra_sum d k s v input (degree_retained_scan_fit d t) hP

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
