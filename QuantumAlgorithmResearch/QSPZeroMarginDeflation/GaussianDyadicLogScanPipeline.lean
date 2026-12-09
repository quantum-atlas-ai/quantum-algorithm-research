import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicLogScanPipelineModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTControlPipeline
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedLogScans
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Actual log-to-FFT integration. The reference pipeline appears only in
proofs: the public producer executes the scan log and retains the old fields.
The selected fee excludes tables, split exponentials, parameter selection
and peak storage. It is not a whole-program or host-runtime certificate. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- Values of the one actual array execution, including an empty array. -/
theorem gaussian_scan_log_array_values (e b : ℕ) {m : ℕ} (us : Vector ℕ m) :
    (gaussianScanLogArray e b us).values =
      us.map (fun u => (gaussianCountedIntegerLog e u b).value) := by
  dsimp only [gaussianScanLogArray]
  simp only [Vector.map_map, Function.comp_def, gaussian_scan_integer_log_value]

/-- G241: preserve every old stage, numeric fee and structural fee. -/
theorem gaussian_prepared_log_control_stages (d k s v : ℕ)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedLogControlRun d k s v source).stages =
      generalFloorPreparedControlRun d k s v source := by
  dsimp only [generalFloorPreparedLogControlRun, generalFloorPreparedControlRun]
  simp only [gaussian_scan_log_array_values, gaussianScanIntToNat,
    Vector.map_map, Function.comp_def]

/-- Complete public-record preservation, not just an output-only bridge. -/
theorem gaussian_log_control_finite_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorLogControlFiniteRun d t input).previous =
      generalFloorFFTControlFiniteRun d t input := by
  dsimp only [generalFloorLogControlFiniteRun, generalFloorFFTControlFiniteRun]
  rw [gaussian_prepared_log_control_stages]

private theorem log_counted_table_value (b k : ℕ) :
    (gaussianCountedDirectTable b k).table = gaussianDirectTwiddles b k :=
  (gaussian_counted_direct_table_correct b k).1

/-- The reference supplies only mathematical names for the already executed
values. Conversion, input-vector copying and array-log fees are all retained. -/
private theorem log_control_reference_charge (d k s v : ℕ) (input : GaussianDyadicArray d) :
    let P := gaussianOptimizedPrecisions k s v
    let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
    let xs := (gaussianBinarySourceArray d P.first input).values
    let r := generalFloorPreparedLogControlRun d k s v xs
    let zs := q.first.values.map (fun z => gaussianIntegerDefect P.first s z)
    let us := zs.map Int.toNat
    r.logCharge = ((2 ^ k).size + 8 + (∑ j : Fin (2 ^ k),
      ((gaussianScanIntToNat zs[j.val]).charge +
        8 * (j.val.size + zs[j.val].natAbs.size + us[j.val].size + 8)))) +
      (gaussianScanLogArray (2 * P.first + s) P.log us).charge := by
  dsimp only [generalFloorPreparedLogControlRun, generalFloorOptimizedResourceRun]
  rw [gaussian_binary_source_array_value]
  simp only [Vector.getElem_ofFn, Vector.getElem_map, Vector.map_map, Function.comp_def,
    gaussian_fft_control_positive_value, (gaussian_fft_direct_storage_correct _ _).2,
    log_counted_table_value, gaussian_binary_positive_value, gaussianBinaryDefectSetup,
    gaussian_binary_defect_core_value, gaussianScanIntToNat, Nat.cast_pow, Nat.cast_ofNat]

private theorem log_positive_abs_bits (x : ℤ) (W : ℕ)
    (hp : 0 < x.toNat) (hw : x.toNat.size ≤ W) : x.natAbs.size ≤ W := by
  cases x with
  | ofNat n => exact hw
  | negSucc n => simp at hp

private theorem log_conversion_cell (j x u A : ℕ)
    (hA : 16 ≤ A) (hj : j ≤ A) (hx : x ≤ 128 * A) (hu : u ≤ 128 * A) :
    x + 1 + 8 * (j + x + u + 8) ≤ 4096 * A := by omega

/-- All new fees from the original finite input, including the signed-defect
conversion which is upstream of the Nat-input G193 contract. -/
theorem gaussian_log_control_stage_charge (d k s v : ℕ) (input : GaussianDyadicArray d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let P := gaussianOptimizedPrecisions k s v
    let source := gaussianBinarySourceArray d P.first input
    let r := generalFloorPreparedLogControlRun d k s v source.values
    r.logCharge ≤ 9903520314283042199192993792 * 2 ^ k * (k + s + v + 16) ^ 5 := by
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  let N := 2 ^ k
  let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
  let zs := q.first.values.map (fun z => gaussianIntegerDefect P.first s z)
  let us := zs.map Int.toNat
  have hA : 16 ≤ A := by dsimp only [A]; omega
  have hk : k + 1 ≤ A := by dsimp only [A]; omega
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hlog : (gaussianScanLogArray (2 * P.first + s) P.log us).charge ≤
      4951760157141521099596496896 * N * A ^ 5 := by
    have h := (gaussian_optimized_log_array_certificate d k s v (gaussianArrayInput input) hfit hP).2
    simpa only [us, zs, Vector.map_map, Function.comp_def] using h
  have point (j : Fin (2 ^ k)) :
      (gaussianScanIntToNat zs[j.val]).charge +
        8 * (j.val.size + zs[j.val].natAbs.size + us[j.val].size + 8) ≤ 4096 * A := by
    have hw := gaussian_optimized_log_work d k s v (gaussianArrayInput input) hfit hP j
    have hu : zs[j.val].toNat.size ≤ 128 * A := by
      simpa only [zs, Vector.getElem_map] using hw.2.1
    have hp : 0 < zs[j.val].toNat := by
      simpa only [zs, Vector.getElem_map] using hw.1
    have hx := log_positive_abs_bits zs[j.val] (128 * A) hp hu
    have hj : j.val.size ≤ A := (Nat.size_le.mpr j.isLt).trans (by omega : k ≤ A)
    simp only [gaussianScanIntToNat, us, Vector.getElem_map]
    exact log_conversion_cell _ _ _ A hA hj hx hu
  have hsum : (∑ j : Fin (2 ^ k), ((gaussianScanIntToNat zs[j.val]).charge +
        8 * (j.val.size + zs[j.val].natAbs.size + us[j.val].size + 8))) ≤ 4096 * N * A := by
    calc
      _ ≤ ∑ _j : Fin (2 ^ k), 4096 * A := Finset.sum_le_sum (fun j _ => point j)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; dsimp only [N]; ring
  have hheader : (2 ^ k).size + 8 ≤ 2 * A := by
    simp only [Nat.size_pow]
    omega
  have hAN : A ≤ N * A := Nat.le_mul_of_pos_left _ (by omega)
  have hpow : A ≤ A ^ 5 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ A) (by decide : 1 ≤ 5)
  have hNpow := Nat.mul_le_mul_left N hpow
  dsimp only
  rw [log_control_reference_charge]
  change (2 ^ k).size + 8 + _ + _ ≤ 9903520314283042199192993792 * N * A ^ 5
  nlinarith only [hlog, hsum, hheader, hAN, hNpow, Nat.zero_le (N * A ^ 5)]

/-- G240: same output, full old public record and all selected new fees.
Tables/split/parameter-selection work and peak space are still separate. -/
theorem gaussian_log_control_finite_certificate (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let r := generalFloorLogControlFiniteRun d t input
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput r.previous.previous.output))
    r.previous = generalFloorFFTControlFiniteRun d t input ∧
    r.previous.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    r.previous.previous.sourceCharge + r.previous.previous.fftCharge + r.previous.previous.pointCharge +
      r.previous.previous.outputCharge + r.previous.controlCharge + r.logCharge ≤
      19807040628566084398385987584 *
        ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 5) := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let r := generalFloorLogControlFiniteRun d t input
  have hfit : d + 1 ≤ 2 ^ k := by
    have h := (gaussian_sqrt_grid_sufficient d s hd (by dsimp only [s]; omega)).2.1
    change 2 * d < 2 ^ k at h
    omega
  have heq := gaussian_log_control_finite_previous d t input
  have h := gaussian_fft_control_finite_certificate d t input hd hP
  rw [← heq] at h
  have hl := gaussian_log_control_stage_charge d k s v input hfit hP
  change r.logCharge ≤ 9903520314283042199192993792 * 2 ^ k * A ^ 5 at hl
  dsimp only
  refine ⟨heq, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  have hprev := h.2.2.2.2
  change r.previous.previous.sourceCharge + r.previous.previous.fftCharge + r.previous.previous.pointCharge +
    r.previous.previous.outputCharge + r.previous.controlCharge ≤
    274877906944 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * A ^ 3) at hprev
  have hA : 1 ≤ A := by dsimp only [A]; omega
  have h35 : A ^ 3 ≤ A ^ 5 := pow_le_pow_right₀ hA (by decide)
  have hprev' : r.previous.previous.sourceCharge + r.previous.previous.fftCharge + r.previous.previous.pointCharge +
    r.previous.previous.outputCharge + r.previous.controlCharge ≤
    274877906944 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * A ^ 5) := by
    exact hprev.trans (by gcongr)
  change r.previous.previous.sourceCharge + r.previous.previous.fftCharge + r.previous.previous.pointCharge +
    r.previous.previous.outputCharge + r.previous.controlCharge + r.logCharge ≤
    19807040628566084398385987584 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * A ^ 5)
  nlinarith only [hprev', hl, Nat.zero_le ((gaussianArrayPayload input) ^ 2), Nat.zero_le (2 ^ k * A ^ 5)]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
