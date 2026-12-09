import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTControlPipelineModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTControl
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryOutput
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Same-execution array FFT control fees from original finite input. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

private theorem counted_table_value (b k : ℕ) :
    (gaussianCountedDirectTable b k).table = gaussianDirectTwiddles b k :=
  (gaussian_counted_direct_table_correct b k).1

/-- G236: all original numerical stages and fees are preserved. -/
theorem gaussian_prepared_control_value (d k s v : ℕ) (source : Vector GaussianDyadicScalar (d + 1)) :
    gaussianFFTControlErase (generalFloorPreparedControlRun d k s v source) =
      generalFloorPreparedPointwiseRun d k s v source := by
  dsimp only [gaussianFFTControlErase, generalFloorPreparedControlRun, generalFloorPreparedPointwiseRun]
  simp only [gaussian_fft_control_value, gaussian_fft_control_positive_value,
    (gaussian_fft_direct_storage_correct _ _).2, counted_table_value,
    Vector.getElem_ofFn, Vector.getElem_map]

/-- Public data and every pre-existing fee are unchanged, not merely bounded. -/
theorem gaussian_fft_control_finite_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorFFTControlFiniteRun d t input).previous = generalFloorBinaryOutputFiniteRun d t input := by
  dsimp only [generalFloorFFTControlFiniteRun, generalFloorBinaryOutputFiniteRun,
    generalFloorBinaryPointwiseRun, generalFloorPreparedControlRun, gaussianFFTControlErase,
    generalFloorPreparedPointwiseRun]
  simp only [gaussian_fft_control_value, gaussian_fft_control_positive_value,
    (gaussian_fft_direct_storage_correct _ _).2, counted_table_value,
    Vector.getElem_ofFn, Vector.getElem_map]


/-- The reference is used only in the proof, never executed alongside the run. -/
private theorem control_reference_fields (d k s v : ℕ) (input : GaussianDyadicArray d) :
    let P := gaussianOptimizedPrecisions k s v
    let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
    let xs := (gaussianBinarySourceArray d P.first input).values
    let r := generalFloorPreparedControlRun d k s v xs
    let padded := Vector.ofFn (fun j : Fin (2 ^ k) => if h : j.val < d + 1 then q.source ⟨j.val, h⟩ else (0, 0))
    r.first = gaussianFFTControlPositive (2 ^ P.first) k (gaussianFFTDirectStorage P.first k) padded ∧
    r.second = gaussianFFTControl (2 ^ P.log) k (gaussianFFTDirectStorage P.log k) (q.logs.map (fun z => z.value)) ∧
    r.third = gaussianFFTControlPositive (2 ^ P.half) k (gaussianFFTDirectStorage P.half k) q.bins ∧
    r.fourth = gaussianFFTControl (2 ^ P.last) k (gaussianFFTDirectStorage P.last k) (q.samples.map (fun z => z.value)) ∧
    r.prepareCharge = P.first + P.log + P.half + P.last + 4 +
      (∑ j : Fin (2 ^ k), (gaussianFFTMoveCharge k padded[j.val] +
        gaussianFFTMoveCharge k q.logs[j.val].value + gaussianFFTMoveCharge k q.samples[j.val].value)) := by
  dsimp only [generalFloorPreparedControlRun, generalFloorOptimizedResourceRun]
  rw [gaussian_binary_source_array_value]
  simp only [Vector.getElem_ofFn, Vector.getElem_map, Vector.map_map, Function.comp_def,
    gaussian_fft_control_value, gaussian_fft_control_positive_value,
    (gaussian_fft_direct_storage_correct _ _).2, counted_table_value,
    gaussian_binary_fft_value, gaussian_binary_positive_value,
    gaussianBinaryDefectSetup, gaussian_binary_defect_core_value, gaussian_binary_half_value, true_and,
    Nat.cast_pow, Nat.cast_ofNat]

/-- G237: the original finite input, not the caller, supplies all word bounds. -/
theorem gaussian_fft_control_stage_bound (d k s v : ℕ) (input : GaussianDyadicArray d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let source := gaussianBinarySourceArray d (gaussianOptimizedPrecisions k s v).first input
    let r := generalFloorPreparedControlRun d k s v source.values
    gaussianFFTControlStageCharge r ≤ 34359738368 * 2 ^ k * (k + s + v + 16) ^ 3 := by
  let P := gaussianOptimizedPrecisions k s v
  let T := k + s + v + 16
  let W := 256 * T
  let N := 2 ^ k
  let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
  let source := gaussianBinarySourceArray d P.first input
  let r := generalFloorPreparedControlRun d k s v source.values
  let padded := Vector.ofFn (fun j : Fin (2 ^ k) => if h : j.val < d + 1 then q.source ⟨j.val, h⟩ else (0, 0))
  have href := control_reference_fields d k s v input
  change r.first = gaussianFFTControlPositive (2 ^ P.first) k (gaussianFFTDirectStorage P.first k) padded ∧
    r.second = gaussianFFTControl (2 ^ P.log) k (gaussianFFTDirectStorage P.log k) (q.logs.map (fun z => z.value)) ∧
    r.third = gaussianFFTControlPositive (2 ^ P.half) k (gaussianFFTDirectStorage P.half k) q.bins ∧
    r.fourth = gaussianFFTControl (2 ^ P.last) k (gaussianFFTDirectStorage P.last k) (q.samples.map (fun z => z.value)) ∧
    r.prepareCharge = P.first + P.log + P.half + P.last + 4 +
      (∑ j : Fin (2 ^ k), (gaussianFFTMoveCharge k padded[j.val] +
        gaussianFFTMoveCharge k q.logs[j.val].value + gaussianFFTMoveCharge k q.samples[j.val].value)) at href
  have hdata0 := gaussian_optimized_four_fft_work d k s v (gaussianArrayInput input) hfit hP
  have hdata : GaussianFFTIntegerBounded ((2 : ℤ) ^ P.first) k q.firstTable.table
      (fun j => gaussianScalarConj padded[j.val]) (2 ^ W - 1) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ P.log) k q.logTable.table (fun j => q.logs[j.val].value) (2 ^ W - 1) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ P.half) k q.halfTable.table (fun j => gaussianScalarConj q.bins[j.val]) (2 ^ W - 1) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ P.last) k q.lastTable.table (fun j => q.samples[j.val].value) (2 ^ W - 1) := by
    simpa only [padded, Vector.getElem_ofFn, GaussianOptimizedFourFFTWorkBounded] using hdata0
  have htables (b : ℕ) : gaussianFFTTableRead (gaussianFFTDirectStorage b k) =
      (gaussianCountedDirectTable b k).table := by rw [(gaussian_fft_direct_storage_correct b k).2, counted_table_value]
  have ht1 : q.firstTable.table = (gaussianCountedDirectTable P.first k).table := rfl
  have ht2 : q.logTable.table = (gaussianCountedDirectTable P.log k).table := rfl
  have ht3 : q.halfTable.table = (gaussianCountedDirectTable P.half k).table := rfl
  have ht4 : q.lastTable.table = (gaussianCountedDirectTable P.last k).table := rfl
  have h1 : r.first.controlCharge ≤ 8192 * (k + 1) * N * (W + k + 2) ^ 2 := by
    rw [href.1]
    apply gaussian_fft_control_positive_structure_bound (2 ^ P.first) k W _ _
    simpa only [htables, ht1, Nat.cast_pow, Nat.cast_ofNat] using hdata.1
  have h2 : r.second.controlCharge ≤ 8192 * (k + 1) * N * (W + k + 2) ^ 2 := by
    rw [href.2.1]
    exact (gaussian_fft_control_structure_bound (2 ^ P.log) k W _ _
      (by simpa only [htables, ht2, Nat.cast_pow, Nat.cast_ofNat, Vector.getElem_map] using hdata.2.1)).trans
      (by dsimp only [N]; gcongr; norm_num)
  have h3 : r.third.controlCharge ≤ 8192 * (k + 1) * N * (W + k + 2) ^ 2 := by
    rw [href.2.2.1]
    apply gaussian_fft_control_positive_structure_bound (2 ^ P.half) k W _ _
    simpa only [htables, ht3, Nat.cast_pow, Nat.cast_ofNat] using hdata.2.2.1
  have h4 : r.fourth.controlCharge ≤ 8192 * (k + 1) * N * (W + k + 2) ^ 2 := by
    rw [href.2.2.2.1]
    exact (gaussian_fft_control_structure_bound (2 ^ P.last) k W _ _
      (by simpa only [htables, ht4, Nat.cast_pow, Nat.cast_ofNat, Vector.getElem_map] using hdata.2.2.2)).trans
      (by dsimp only [N]; gcongr; norm_num)
  have hT : 16 ≤ T := by dsimp only [T]; omega
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hV : W + k + 2 ≤ 512 * T := by dsimp only [W, T]; omega
  have hk : k + 1 ≤ T := by dsimp only [T]; omega
  have hcommon : 8192 * (k + 1) * N * (W + k + 2) ^ 2 ≤ 2147483648 * N * T ^ 3 := by
    calc
      _ ≤ 8192 * T * N * (512 * T) ^ 2 := by gcongr
      _ = _ := by ring
  have hx (j : Fin (2 ^ k)) : GaussianScalarBits padded[j.val] W := by
    have h := gaussian_fft_audit_input_bits ((2 : ℤ) ^ P.first) k W _ _ hdata.1 j
    simpa only [GaussianScalarBits, gaussianScalarConj, Int.natAbs_neg] using h
  have hl := gaussian_fft_audit_input_bits ((2 : ℤ) ^ P.log) k W _ _ hdata.2.1
  have hs := gaussian_fft_audit_input_bits ((2 : ℤ) ^ P.last) k W _ _ hdata.2.2.2
  have hm (x : GaussianDyadicScalar) (hx : GaussianScalarBits x W) :
      gaussianFFTMoveCharge k x ≤ 8192 * T := by
    obtain ⟨hx1, hx2⟩ := hx
    dsimp only [gaussianFFTMoveCharge]
    dsimp only [W, T] at hx1 hx2 ⊢
    omega
  have hsum : (∑ j : Fin (2 ^ k), (gaussianFFTMoveCharge k padded[j.val] +
      gaussianFFTMoveCharge k q.logs[j.val].value + gaussianFFTMoveCharge k q.samples[j.val].value)) ≤ 24576 * N * T := by
    calc
      _ ≤ ∑ _j : Fin (2 ^ k), 24576 * T := Finset.sum_le_sum (fun j _ => by
        have ha := hm _ (hx j); have hb := hm _ (hl j); have hc := hm _ (hs j); omega)
      _ = _ := by simp [N, mul_comm, mul_left_comm]
  have henv := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * T ∧ P.log ≤ 32 * T ∧ P.half ≤ 32 * T ∧ P.last ≤ 32 * T at henv
  have hden : P.first + P.log + P.half + P.last + 4 ≤ 132 * T := by omega
  have h13 : T ≤ T ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ T) (by decide : 1 ≤ 3)
  have hNT := Nat.mul_le_mul_left N h13
  have hTNT : T ≤ N * T := Nat.le_mul_of_pos_left _ (by omega)
  have hp : r.prepareCharge ≤ 65536 * N * T ^ 3 := by
    rw [href.2.2.2.2]
    nlinarith only [hden, hsum, hNT, hTNT, Nat.zero_le (N * T ^ 3)]
  have hh1 := h1.trans hcommon
  have hh2 := h2.trans hcommon
  have hh3 := h3.trans hcommon
  have hh4 := h4.trans hcommon
  change r.first.controlCharge + r.second.controlCharge + r.third.controlCharge + r.fourth.controlCharge + r.prepareCharge ≤
    34359738368 * N * T ^ 3
  nlinarith only [hh1, hh2, hh3, hh4, hp, Nat.zero_le (N * T ^ 3)]


/-- G238: the same original output with all selected fees, now including
actual FFT array structure and boundary-vector preparations. -/
theorem gaussian_fft_control_finite_certificate (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let r := generalFloorFFTControlFiniteRun d t input
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput r.previous.output))
    r.previous = generalFloorBinaryOutputFiniteRun d t input ∧
    r.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    r.previous.sourceCharge + r.previous.fftCharge + r.previous.pointCharge + r.previous.outputCharge + r.controlCharge ≤
      274877906944 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 3) := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorFFTControlFiniteRun d t input
  have hfit : d + 1 ≤ 2 ^ k := by
    have h := (gaussian_sqrt_grid_sufficient d s hd (by dsimp [s]; omega)).2.1
    change 2 * d < 2 ^ k at h
    omega
  have heq := gaussian_fft_control_finite_previous d t input
  have h := gaussian_binary_output_finite_certificate d t input hd hP
  rw [← heq] at h
  have hc := gaussian_fft_control_stage_bound d k s v input hfit hP
  change r.controlCharge ≤ 34359738368 * 2 ^ k * (k + s + v + 16) ^ 3 at hc
  dsimp only
  refine ⟨heq, h.1, h.2.1, h.2.2.1, ?_⟩
  have hh := h.2.2.2
  change r.previous.sourceCharge + r.previous.fftCharge + r.previous.pointCharge + r.previous.outputCharge ≤
    137438953472 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 3) at hh
  change r.previous.sourceCharge + r.previous.fftCharge + r.previous.pointCharge + r.previous.outputCharge + r.controlCharge ≤
    274877906944 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 3)
  nlinarith only [hh, hc, Nat.zero_le ((gaussianArrayPayload input) ^ 2), Nat.zero_le (2 ^ k * (k + s + v + 16) ^ 3)]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
