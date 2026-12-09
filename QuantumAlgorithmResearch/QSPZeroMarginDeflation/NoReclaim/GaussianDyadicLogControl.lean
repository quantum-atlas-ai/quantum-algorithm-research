import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicLogControlModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicOptimizedLogScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTControlPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Original-output and selected-scan certificates for the integrated log.
Reference executions are used only in proofs, never by the new producer. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- Exact values, including zero and invalid log inputs as total semantics. -/
theorem gaussian_control_log_array_value (first s b k : ℕ) (us : Vector ℕ (2 ^ k)) :
    (gaussianControlLogArray first s b k us).values =
      us.map (fun u => (gaussianCountedIntegerLog (2 * first + s) u b).value) := by
  simp only [gaussianControlLogArray, gaussianScanNatAdd, gaussian_scan_log_array_value, two_mul]

/-- G240: all four FFT/control records and pre-existing charges are retained. -/
theorem gaussian_prepared_log_control_value (d k s v : ℕ) (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedLogControlRun d k s v source).previous =
      generalFloorPreparedControlRun d k s v source := by
  simp only [generalFloorPreparedLogControlRun, generalFloorPreparedControlRun,
    gaussian_control_log_array_value, Vector.map_map, Function.comp_def]

/-- Every public R28 field is unchanged, including all five old fees. -/
theorem gaussian_log_control_finite_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorLogControlFiniteRun d t input).previous = generalFloorFFTControlFiniteRun d t input := by
  dsimp only [generalFloorLogControlFiniteRun, generalFloorFFTControlFiniteRun]
  rw [gaussian_prepared_log_control_value]

/-- Exact decomposition of the new call-site fees; it is a proof expression,
not an extra execution used to produce any numerical result. -/
theorem gaussian_control_log_array_charge (first s b k : ℕ) (us : Vector ℕ (2 ^ k)) :
    (gaussianControlLogArray first s b k us).charge =
      4 * (first.size + first.size + 2) + 4 * ((2 * first).size + s.size + 2) +
      gaussianLogInputCharge k us + (gaussianScanLogArray (2 * first + s) b us).charge := by
  simp only [gaussianControlLogArray, gaussianScanNatAdd, two_mul]

/-- The newly materialized natural input vector has a paid header and every
entry is copied, including zero entries. This is indexed-array scan cost. -/
theorem gaussian_log_input_charge_bound (k U : ℕ) (us : Vector ℕ (2 ^ k))
    (hu : ∀ j : Fin (2 ^ k), us[j.val].size ≤ U) :
    gaussianLogInputCharge k us ≤ 16 * 2 ^ k * (U + k + 2) := by
  have hsum : (∑ j : Fin (2 ^ k), 8 * (k + us[j.val].size + 2)) ≤
      8 * 2 ^ k * (U + k + 2) := by
    calc
      _ ≤ ∑ _j : Fin (2 ^ k), 8 * (U + k + 2) := Finset.sum_le_sum (fun j _ => by
        have h := hu j; omega)
      _ = _ := by simp [mul_comm, mul_left_comm]
  have hheader : k + 1 ≤ 2 ^ k * (U + k + 2) := by
    have h := Nat.mul_le_mul_left (U + k + 2) (Nat.one_le_two_pow (n := k))
    nlinarith only [h]
  dsimp only [gaussianLogInputCharge]
  nlinarith only [hsum, hheader]

/-- The actual first-FFT defect vector, not a second reference computation,
supplies the log charge. This equality is used only to transport old audits. -/
theorem gaussian_log_control_stage_charge_eq (d k s v : ℕ) (input : GaussianDyadicArray d) :
    let P := gaussianOptimizedPrecisions k s v
    let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
    let source := gaussianBinarySourceArray d P.first input
    let us := q.first.values.map (fun z => (gaussianIntegerDefect P.first s z).toNat)
    (generalFloorPreparedLogControlRun d k s v source.values).logCharge =
      (gaussianControlLogArray P.first s P.log k us).charge := by
  dsimp only [generalFloorPreparedLogControlRun, generalFloorOptimizedResourceRun]
  rw [gaussian_binary_source_array_value]
  simp only [Vector.getElem_ofFn, Vector.map_map, Function.comp_def,
    gaussian_fft_control_positive_value, (gaussian_fft_direct_storage_correct _ _).2,
    (gaussian_counted_direct_table_correct _ _).1, gaussian_binary_positive_value,
    gaussianBinaryDefectSetup, gaussian_binary_defect_core_value, Nat.cast_pow, Nat.cast_ofNat]

/-- G241: scanned scalar logs, input-array copies and exponent preparation,
all bounded from the original input. No intermediate resource premise. -/
theorem gaussian_log_control_stage_bound (d k s v : ℕ) (input : GaussianDyadicArray d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let source := gaussianBinarySourceArray d (gaussianOptimizedPrecisions k s v).first input
    let r := generalFloorPreparedLogControlRun d k s v source.values
    r.logCharge ≤ 9903520314283042199192993792 * 2 ^ k * (k + s + v + 16) ^ 5 := by
  let P := gaussianOptimizedPrecisions k s v
  let T := k + s + v + 16
  let N := 2 ^ k
  let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
  let us := q.first.values.map (fun z => (gaussianIntegerDefect P.first s z).toNat)
  have hT : 16 ≤ T := by dsimp [T]; omega
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hp := (gaussian_optimized_precision_envelope k s v).1
  change P.first ≤ 32 * T at hp
  have hu (j : Fin (2 ^ k)) : us[j.val].size ≤ 128 * T := by
    simpa only [us, Vector.getElem_map] using
      (gaussian_optimized_log_work d k s v (gaussianArrayInput input) hfit hP j).2.1
  have hlog := (gaussian_scan_log_array_certificate d k s v (gaussianArrayInput input) hfit hP).2
  change (gaussianScanLogArray (2 * P.first + s) P.log us).charge ≤
    4951760157141521099596496896 * N * T ^ 5 at hlog

  have hcopy : gaussianLogInputCharge k us ≤ 4096 * N * T := by
    apply (gaussian_log_input_charge_bound k (128 * T) us hu).trans
    have hwidth : 128 * T + k + 2 ≤ 256 * T := by dsimp only [T]; omega
    calc
      _ ≤ 16 * N * (256 * T) := Nat.mul_le_mul_left _ hwidth
      _ = _ := by ring
  have hfirst : P.first.size ≤ 32 * T := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hp
  have hdouble : (2 * P.first).size ≤ 64 * T :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hs : s.size ≤ T := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by dsimp [T]; omega)
  have hexp : 4 * (P.first.size + P.first.size + 2) + 4 * ((2 * P.first).size + s.size + 2) ≤
      1024 * T := by omega
  have h15 : T ≤ T ^ 5 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ T) (by decide : 1 ≤ 5)
  have hNT : N * T ≤ N * T ^ 5 := Nat.mul_le_mul_left N h15
  have hTN : T ≤ N * T := Nat.le_mul_of_pos_left _ (by omega)
  change (generalFloorPreparedLogControlRun d k s v
    (gaussianBinarySourceArray d P.first input).values).logCharge ≤
      9903520314283042199192993792 * N * T ^ 5
  rw [gaussian_log_control_stage_charge_eq, gaussian_control_log_array_charge]
  change 4 * (P.first.size + P.first.size + 2) + 4 * ((2 * P.first).size + s.size + 2) +
    gaussianLogInputCharge k us + (gaussianScanLogArray (2 * P.first + s) P.log us).charge ≤
      9903520314283042199192993792 * N * T ^ 5
  nlinarith only [hlog, hcopy, hexp, hNT, hTN, Nat.zero_le (N * T ^ 5)]

/-- G242: the original finite-array whole-circle result and all selected
scopes, now including the actual scanned logs, belong to one producer. -/
theorem gaussian_log_control_finite_certificate (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let r := generalFloorLogControlFiniteRun d t input
    let out := r.previous.previous.output
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput out))
    r.previous = generalFloorFFTControlFiniteRun d t input ∧
    out = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    gaussianArrayPayload out ≤ out.precision.size + (d + 1) * (2 * out.precision + 6) ∧
    gaussianLogControlSelectedCharge r ≤ 19807040628566084398385987584 *
      ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 5) := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let T := k + s + v + 16
  let r := generalFloorLogControlFiniteRun d t input
  have hfit : d + 1 ≤ 2 ^ k := by
    have h := (gaussian_sqrt_grid_sufficient d s hd (by dsimp [s]; omega)).2.1
    change 2 * d < 2 ^ k at h
    omega

  have heq := gaussian_log_control_finite_previous d t input
  have h := gaussian_fft_control_finite_certificate d t input hd hP
  rw [← heq] at h
  have hlog := gaussian_log_control_stage_bound d k s v input hfit hP
  change r.logCharge ≤ 9903520314283042199192993792 * 2 ^ k * T ^ 5 at hlog
  dsimp only
  refine ⟨heq, h.2.1, h.2.2.1, h.2.2.2.1, ?_, ?_⟩
  · rw [h.2.1]
    exact (gaussian_array_output_payload d t input hd hP).2
  · have hold := h.2.2.2.2
    change r.previous.previous.sourceCharge + r.previous.previous.fftCharge +
      r.previous.previous.pointCharge + r.previous.previous.outputCharge + r.previous.controlCharge ≤
      274877906944 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * T ^ 3) at hold
    have h35 : T ^ 3 ≤ T ^ 5 := pow_le_pow_right₀ (by dsimp [T]; omega) (by decide)
    have hNT := Nat.mul_le_mul_left (2 ^ k) h35
    change r.previous.previous.sourceCharge + r.previous.previous.fftCharge +
      r.previous.previous.pointCharge + r.previous.previous.outputCharge + r.previous.controlCharge + r.logCharge ≤
      19807040628566084398385987584 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * T ^ 5)
    nlinarith only [hold, hlog, hNT, Nat.zero_le ((gaussianArrayPayload input) ^ 2), Nat.zero_le (2 ^ k * T ^ 5)]

/-- G243: explicit public parameters for the same-run selected scans.
This does not assert that the as-yet uncharged stages cost zero. -/
theorem gaussian_log_control_public_bound (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    gaussianLogControlSelectedCharge (generalFloorLogControlFiniteRun d t input) ≤ 2 ^ 130 *
      ((gaussianArrayPayload input) ^ 2 + (d + 1) ^ 2 * (3 * (d + 1).size + t + 9) *
        2 ^ ((t + 6) / 2) * (t + (d + 1).size + 16) ^ 5) := by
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
  have hfifth : T ^ 5 ≤ 32768 * S ^ 5 := by
    calc
      _ ≤ (8 * S) ^ 5 := Nat.pow_le_pow_left ht 5
      _ = _ := by ring
  have hprod := Nat.mul_le_mul hn hfifth
  have hfee := (gaussian_log_control_finite_certificate d t input hd hP).2.2.2.2.2
  change _ ≤ 19807040628566084398385987584 * (L ^ 2 + 2 ^ k * T ^ 5) at hfee
  apply hfee.trans
  change 19807040628566084398385987584 * (L ^ 2 + 2 ^ k * T ^ 5) ≤ 2 ^ 130 * (L ^ 2 + B * S ^ 5)
  norm_num only [Nat.reducePow]
  nlinarith only [hprod, Nat.zero_le (L ^ 2)]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
