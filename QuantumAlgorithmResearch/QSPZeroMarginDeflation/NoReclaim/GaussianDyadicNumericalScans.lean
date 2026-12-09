import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicNumericalScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicLogControl
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicTableScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicSplitScans
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Same-execution numerical/table/array scan bounds from original finite
input. This retains, rather than shrinks, the parent zero-margin endpoint. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

private theorem numerical_table_value (b k : ℕ) :
    (gaussianScanDirectStorage b k).table = gaussianFFTDirectStorage b k :=
  (gaussian_scan_direct_storage_certificate b k).1

/-- G266: the entire preceding numerical/control/log record is preserved. -/
theorem gaussian_prepared_numerical_scan_value (d k s v : ℕ)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedNumericalScanRun d k s v source).previous =
      generalFloorPreparedLogControlRun d k s v source := by
  simp only [generalFloorPreparedNumericalScanRun, generalFloorPreparedLogControlRun,
    gaussianScanNatAdd, numerical_table_value, Vector.map_map, Function.comp_def,
    gaussian_scan_split_exp_value, gaussian_optimized_split_core_value]

/-- All previously charged public fields remain the same, not merely bounded. -/
theorem gaussian_numerical_scan_finite_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorNumericalScanFiniteRun d t input).previous = generalFloorLogControlFiniteRun d t input := by
  dsimp only [generalFloorNumericalScanFiniteRun, generalFloorLogControlFiniteRun]
  rw [gaussian_prepared_numerical_scan_value]

private theorem numerical_size_le (x : ℕ) : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self

/-- Each actual third-FFT sample has a complete scalar scan fee. -/
private theorem numerical_split_sample_fee (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let P := gaussianOptimizedPrecisions k s v
    let q := generalFloorOptimizedResourceRun d k s v input
    ∀ j : Fin (2 ^ k),
      (gaussianScanSplitExp P.half q.third.values[j.val] (s + 2) P.last).charge ≤
        2 ^ 134 * (k + s + v + 16) ^ 7 := by
  let P := gaussianOptimizedPrecisions k s v
  let T := k + s + v + 16
  let q := generalFloorOptimizedResourceRun d k s v input
  let W := 65536 * (128 * T) ^ 3
  dsimp only
  intro j
  let x := q.third.values[j.val]
  let U := P.half + P.last + (s + 2) + x.2.natAbs.size + 128
  have hT : 16 ≤ T := by dsimp [T]; omega
  have henv := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * T ∧ P.log ≤ 32 * T ∧ P.half ≤ 32 * T ∧ P.last ≤ 32 * T at henv
  have hy : x.2.natAbs.size ≤ P.half + k + (s + 2).size + 2 := by
    dsimp only [x, q]
    rw [gaussian_optimized_resource_third_eq]
    exact (gaussian_optimized_half_bits d k s v input hfit hP j).2
  have hs := numerical_size_le (s + 2)
  have hU : U ≤ 1024 * T := by dsimp only [U, T] at henv hy hs ⊢; omega
  have hw : GaussianSplitAllWorkBounded P.half x (s + 2) P.last W := by
    dsimp only [x, q]
    rw [gaussian_optimized_resource_third_eq]
    exact gaussian_optimized_full_split_work d k s v input hfit hP j
  have h13 : T ≤ T ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ T) (by decide : 1 ≤ 3)
  have hWU : W + U ≤ 2 ^ 38 * T ^ 3 := by
    dsimp only [W]
    norm_num only [Nat.reducePow]
    nlinarith only [hU, h13]
  have hfee := gaussian_scan_split_exp_charge P.half x (s + 2) P.last W hw
  change (gaussianScanSplitExp P.half x (s + 2) P.last).charge ≤ 2 ^ 48 * U * (W + U) ^ 2 at hfee
  change (gaussianScanSplitExp P.half x (s + 2) P.last).charge ≤ 2 ^ 134 * T ^ 7
  calc
    _ ≤ 2 ^ 48 * U * (W + U) ^ 2 := hfee
    _ ≤ 2 ^ 48 * (1024 * T) * (2 ^ 38 * T ^ 3) ^ 2 := by gcongr
    _ = _ := by norm_num only [Nat.reducePow]; ring

/-- The new array's input/output copies use the same data already audited. -/
private theorem numerical_split_sample_moves (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let P := gaussianOptimizedPrecisions k s v
    let q := generalFloorOptimizedResourceRun d k s v input
    ∀ j : Fin (2 ^ k),
      gaussianFFTMoveCharge k q.third.values[j.val] +
      gaussianFFTMoveCharge k (gaussianScanSplitExp P.half q.third.values[j.val] (s + 2) P.last).value ≤
        4096 * (k + s + v + 16) := by
  let P := gaussianOptimizedPrecisions k s v
  let T := k + s + v + 16
  let q := generalFloorOptimizedResourceRun d k s v input
  dsimp only
  intro j
  let x := q.third.values[j.val]
  have henv := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * T ∧ P.log ≤ 32 * T ∧ P.half ≤ 32 * T ∧ P.last ≤ 32 * T at henv
  have hx : GaussianScalarBits x (P.half + k + (s + 2).size + 2) := by
    dsimp only [x, q]
    rw [gaussian_optimized_resource_third_eq]
    exact gaussian_optimized_half_bits d k s v input hfit hP j
  have hr : |(gaussianScalarDecode P.half x).re| ≤ ((s + 2 : ℕ) : ℝ) := by
    dsimp only [x, q]
    rw [gaussian_optimized_resource_third_eq]
    simpa only [Nat.cast_add, Nat.cast_ofNat] using gaussian_optimized_half_real_bound d k s v input hfit hP j
  have ho := gaussian_split_exp_output_bits P.half (s + 2) P.last x hr
  change gaussianFFTMoveCharge k x + gaussianFFTMoveCharge k (gaussianScanSplitExp P.half x (s + 2) P.last).value ≤ 4096 * T
  rw [gaussian_scan_split_exp_value]
  have hs := numerical_size_le (s + 2)
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨ho1, ho2⟩ := ho
  dsimp only [gaussianFFTMoveCharge]
  dsimp only [T] at henv hs ⊢
  omega

/-- Only a proof reference to the old third-FFT data; no extra execution. -/
private theorem numerical_split_charge_eq (d k s v : ℕ) (input : GaussianDyadicArray d) :
    let P := gaussianOptimizedPrecisions k s v
    let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
    let source := gaussianBinarySourceArray d P.first input
    (generalFloorPreparedNumericalScanRun d k s v source.values).splitCharge =
      4 * (s.size + (2 : ℕ).size + 2) + 8 * (k + P.half.size + P.last.size + (s + 2).size + 16) +
      ∑ j : Fin (2 ^ k), ((gaussianScanSplitExp P.half q.third.values[j.val] (s + 2) P.last).charge +
        gaussianFFTMoveCharge k q.third.values[j.val] +
        gaussianFFTMoveCharge k (gaussianScanSplitExp P.half q.third.values[j.val] (s + 2) P.last).value) := by
  dsimp only [generalFloorPreparedNumericalScanRun, generalFloorOptimizedResourceRun]
  rw [gaussian_binary_source_array_value]
  simp only [gaussianScanNatAdd, numerical_table_value, gaussian_control_log_array_value,
    Vector.getElem_ofFn, Vector.getElem_map, Vector.map_map, Function.comp_def,
    gaussian_fft_control_value, gaussian_fft_control_positive_value,
    (gaussian_fft_direct_storage_correct _ _).2, (gaussian_counted_direct_table_correct _ _).1,
    gaussian_binary_fft_value, gaussian_binary_positive_value,
    gaussianBinaryDefectSetup, gaussian_binary_defect_core_value, gaussian_binary_half_value,
    Nat.cast_pow, Nat.cast_ofNat]

private theorem numerical_table_stage_fee (d k s v : ℕ) (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedNumericalScanRun d k s v source).tableCharge ≤
      2 ^ 100 * 2 ^ k * (k + s + v + 16) ^ 7 := by
  let P := gaussianOptimizedPrecisions k s v
  let T := k + s + v + 16
  have hT : 16 ≤ T := by dsimp [T]; omega
  have henv := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * T ∧ P.log ≤ 32 * T ∧ P.half ≤ 32 * T ∧ P.last ≤ 32 * T at henv
  have bound (b : ℕ) (hb : b ≤ 32 * T) :
      (gaussianScanDirectStorage b k).charge ≤ 2 ^ 94 * 2 ^ k * T ^ 5 := by
    have hparam : b + k + 128 ≤ 64 * T := by dsimp only [T] at hb ⊢; omega
    calc
      _ ≤ 2 ^ 64 * 2 ^ k * (b + k + 128) ^ 5 := gaussian_scan_direct_storage_charge b k
      _ ≤ 2 ^ 64 * 2 ^ k * (64 * T) ^ 5 := by gcongr
      _ = _ := by norm_num only [Nat.reducePow]; ring
  have h1 := bound P.first henv.1
  have h2 := bound P.log henv.2.1
  have h3 := bound P.half henv.2.2.1
  have h4 := bound P.last henv.2.2.2
  have h57 : T ^ 5 ≤ T ^ 7 := pow_le_pow_right₀ (by omega : 1 ≤ T) (by decide : 5 ≤ 7)
  have hNT := Nat.mul_le_mul_left (2 ^ k) h57
  change (gaussianScanDirectStorage P.first k).charge + (gaussianScanDirectStorage P.log k).charge +
    (gaussianScanDirectStorage P.half k).charge + (gaussianScanDirectStorage P.last k).charge ≤
      2 ^ 100 * 2 ^ k * T ^ 7
  norm_num only [Nat.reducePow] at h1 h2 h3 h4 ⊢
  nlinarith only [h1, h2, h3, h4, hNT, Nat.zero_le (2 ^ k * T ^ 7)]

/-- G267: all newly charged nonlinear/table work belongs to the actual run. -/
theorem gaussian_numerical_scan_stage_bound (d k s v : ℕ) (input : GaussianDyadicArray d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let source := gaussianBinarySourceArray d (gaussianOptimizedPrecisions k s v).first input
    let r := generalFloorPreparedNumericalScanRun d k s v source.values
    r.splitCharge + r.tableCharge ≤ 2 ^ 140 * 2 ^ k * (k + s + v + 16) ^ 7 := by
  let P := gaussianOptimizedPrecisions k s v
  let T := k + s + v + 16
  let N := 2 ^ k
  let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
  let source := gaussianBinarySourceArray d P.first input
  let r := generalFloorPreparedNumericalScanRun d k s v source.values
  have hT : 16 ≤ T := by dsimp [T]; omega
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have h17 : T ≤ T ^ 7 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ T) (by decide : 1 ≤ 7)
  have henv := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * T ∧ P.log ≤ 32 * T ∧ P.half ≤ 32 * T ∧ P.last ≤ 32 * T at henv
  have hf := numerical_split_sample_fee d k s v (gaussianArrayInput input) hfit hP
  have hm := numerical_split_sample_moves d k s v (gaussianArrayInput input) hfit hP
  have hsum : (∑ j : Fin (2 ^ k),
      ((gaussianScanSplitExp P.half q.third.values[j.val] (s + 2) P.last).charge +
        gaussianFFTMoveCharge k q.third.values[j.val] +
        gaussianFFTMoveCharge k (gaussianScanSplitExp P.half q.third.values[j.val] (s + 2) P.last).value)) ≤
      2 ^ 135 * N * T ^ 7 := by
    calc
      _ ≤ ∑ _j : Fin (2 ^ k), 2 ^ 135 * T ^ 7 := Finset.sum_le_sum (fun j _ => by
        have hfj := hf j
        have hmj := hm j
        change (gaussianScanSplitExp P.half q.third.values[j.val] (s + 2) P.last).charge ≤ 2 ^ 134 * T ^ 7 at hfj
        change gaussianFFTMoveCharge k q.third.values[j.val] +
          gaussianFFTMoveCharge k (gaussianScanSplitExp P.half q.third.values[j.val] (s + 2) P.last).value ≤ 4096 * T at hmj
        norm_num only [Nat.reducePow] at hfj ⊢
        nlinarith only [hfj, hmj, h17])
      _ = _ := by simp [N, mul_comm, mul_left_comm]
  have hs := numerical_size_le s
  have hs2 := numerical_size_le (s + 2)
  have hh := numerical_size_le P.half
  have hl := numerical_size_le P.last
  have hheader : 4 * (s.size + (2 : ℕ).size + 2) +
      8 * (k + P.half.size + P.last.size + (s + 2).size + 16) ≤ 2048 * T := by
    norm_num only [show (2 : ℕ).size = 2 by decide]
    dsimp only [T] at henv ⊢
    omega
  have hTN : T ≤ N * T ^ 7 := h17.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hsplit : r.splitCharge ≤ 2 ^ 136 * N * T ^ 7 := by
    change (generalFloorPreparedNumericalScanRun d k s v source.values).splitCharge ≤ _
    rw [numerical_split_charge_eq]
    norm_num only [Nat.reducePow] at hsum ⊢
    nlinarith only [hsum, hheader, hTN, Nat.zero_le (N * T ^ 7)]
  have ht := numerical_table_stage_fee d k s v source.values
  change r.tableCharge ≤ 2 ^ 100 * N * T ^ 7 at ht
  change r.splitCharge + r.tableCharge ≤ 2 ^ 140 * N * T ^ 7
  norm_num only [Nat.reducePow] at hsplit ht ⊢
  nlinarith only [hsplit, ht, Nat.zero_le (N * T ^ 7)]

/-- G268: same original whole-circle output with all selected numerical scans. -/
theorem gaussian_numerical_scan_finite_certificate (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let r := generalFloorNumericalScanFiniteRun d t input
    let out := gaussianNumericalScanOutput r
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput out))
    r.previous = generalFloorLogControlFiniteRun d t input ∧
    out = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    gaussianArrayPayload out ≤ out.precision.size + (d + 1) * (2 * out.precision + 6) ∧
    gaussianNumericalSelectedCharge r ≤ 2 ^ 142 *
      ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let T := k + s + v + 16
  let r := generalFloorNumericalScanFiniteRun d t input
  have hfit : d + 1 ≤ 2 ^ k := by
    have h := (gaussian_sqrt_grid_sufficient d s hd (by dsimp [s]; omega)).2.1
    change 2 * d < 2 ^ k at h
    omega
  have heq := gaussian_numerical_scan_finite_previous d t input
  have h := gaussian_log_control_finite_certificate d t input hd hP
  rw [← heq] at h
  have hn := gaussian_numerical_scan_stage_bound d k s v input hfit hP
  change r.splitCharge + r.tableCharge ≤ 2 ^ 140 * 2 ^ k * T ^ 7 at hn
  dsimp only
  refine ⟨heq, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
  have ho := h.2.2.2.2.2
  change gaussianLogControlSelectedCharge r.previous ≤
    19807040628566084398385987584 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * T ^ 5) at ho
  have h57 : T ^ 5 ≤ T ^ 7 := pow_le_pow_right₀ (by dsimp [T]; omega) (by decide)
  have hNT := Nat.mul_le_mul_left (2 ^ k) h57
  change gaussianLogControlSelectedCharge r.previous + r.splitCharge + r.tableCharge ≤
    2 ^ 142 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * T ^ 7)
  norm_num only [Nat.reducePow] at hn ⊢
  nlinarith only [ho, hn, hNT, Nat.zero_le ((gaussianArrayPayload input) ^ 2), Nat.zero_le (2 ^ k * T ^ 7)]

/-- G269: explicit public degree/accuracy/payload parameters of this same fee. -/
theorem gaussian_numerical_scan_public_bound (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    gaussianNumericalSelectedCharge (generalFloorNumericalScanFiniteRun d t input) ≤ 2 ^ 184 *
      ((gaussianArrayPayload input) ^ 2 + (d + 1) ^ 2 * (3 * (d + 1).size + t + 9) *
        2 ^ ((t + 6) / 2) * (t + (d + 1).size + 16) ^ 7) := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let L := gaussianArrayPayload input
  let S := t + (d + 1).size + 16
  let T := k + s + v + 16
  let B := (d + 1) ^ 2 * (3 * (d + 1).size + t + 9) * 2 ^ ((t + 6) / 2)
  have ht : T ≤ 8 * S := gaussian_joined_parameter_bound d t
  have hn : 2 ^ k ≤ 2097152 * B := by
    simpa only [k, s, B, Nat.add_assoc, Nat.mul_assoc] using (gaussian_sqrt_grid_size d (t + 5)).2.2
  have hseventh : T ^ 7 ≤ 2097152 * S ^ 7 := by
    calc
      _ ≤ (8 * S) ^ 7 := Nat.pow_le_pow_left ht 7
      _ = _ := by ring
  have hprod := Nat.mul_le_mul hn hseventh
  have hfee := (gaussian_numerical_scan_finite_certificate d t input hd hP).2.2.2.2.2
  change _ ≤ 2 ^ 142 * (L ^ 2 + 2 ^ k * T ^ 7) at hfee
  apply hfee.trans
  change 2 ^ 142 * (L ^ 2 + 2 ^ k * T ^ 7) ≤ 2 ^ 184 * (L ^ 2 + B * S ^ 7)
  norm_num only [Nat.reducePow]
  nlinarith only [hprod, Nat.zero_le (L ^ 2)]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
