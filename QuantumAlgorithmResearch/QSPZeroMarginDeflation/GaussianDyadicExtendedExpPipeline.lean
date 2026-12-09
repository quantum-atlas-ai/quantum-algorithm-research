import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExtendedExpPipelineModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExtendedExp
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitScanPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Original-input full exp scans in the actual four-FFT execution.
The complete older public records and fee fields remain exactly equal. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem gaussian_extended_split_array_previous (a B b : ℕ) {m : ℕ}
    (xs : Vector GaussianDyadicScalar m) :
    (gaussianExtendedSplitArray a B b xs).previous = gaussianLoopScanSplitArray a B b xs := by
  dsimp only [gaussianExtendedSplitArray, gaussianLoopScanSplitArray]
  simp only [Vector.map_map, Function.comp_def, Vector.getElem_map, gaussian_extended_split_previous]

/-- G259: preserve every R32 stage and fee from the expanded execution. -/
theorem gaussian_prepared_extended_exp_previous (d k s v : ℕ)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedExtendedExpRun d k s v source).previous =
      generalFloorPreparedSplitControlRun d k s v source := by
  dsimp only [generalFloorPreparedExtendedExpRun, generalFloorPreparedSplitControlRun]
  rw [gaussian_extended_split_array_previous]

theorem gaussian_extended_exp_finite_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorExtendedExpFiniteRun d t input).previous = generalFloorSplitControlFiniteRun d t input := by
  dsimp only [generalFloorExtendedExpFiniteRun, generalFloorSplitControlFiniteRun]
  rw [gaussian_prepared_extended_exp_previous]

private theorem extended_counted_table_value (b k : ℕ) :
    (gaussianCountedDirectTable b k).table = gaussianDirectTwiddles b k :=
  (gaussian_counted_direct_table_correct b k).1

/-- Identify the actual third FFT only for proof-side reuse of its word bounds. -/
private theorem extended_control_third_values (d k s v : ℕ) (input : GaussianDyadicArray d) :
    let P := gaussianOptimizedPrecisions k s v
    let source := gaussianBinarySourceArray d P.first input
    (generalFloorPreparedLogControlRun d k s v source.values).stages.third.binary.run =
      (generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)).third := by
  dsimp only [generalFloorPreparedLogControlRun, generalFloorOptimizedResourceRun]
  rw [gaussian_binary_source_array_value]
  simp only [gaussian_scan_log_array_values, Vector.getElem_ofFn, Vector.getElem_map,
    Vector.map_map, Function.comp_def, gaussianScanIntToNat,
    gaussian_fft_control_positive_value, gaussian_fft_control_value,
    (gaussian_fft_direct_storage_correct _ _).2, extended_counted_table_value,
    gaussian_binary_positive_value, gaussian_binary_fft_value,
    gaussianBinaryDefectSetup, gaussian_binary_defect_core_value,
    gaussian_binary_half_value, Nat.cast_pow, Nat.cast_ofNat]

private theorem extended_control_reference_charge (d k s v : ℕ) (input : GaussianDyadicArray d) :
    let P := gaussianOptimizedPrecisions k s v
    let source := gaussianBinarySourceArray d P.first input
    let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
    (generalFloorPreparedExtendedExpRun d k s v source.values).extraCharge =
      (gaussianExtendedSplitArray P.half (s + 2) P.last q.third.values).extraCharge := by
  dsimp only
  change (gaussianExtendedSplitArray _ _ _
    (generalFloorPreparedLogControlRun d k s v
      (gaussianBinarySourceArray d (gaussianOptimizedPrecisions k s v).first input).values).stages.third.binary.run.values).extraCharge = _
  rw [extended_control_third_values]

private theorem extended_exp_budget (A T : ℕ) (hA : 16 ≤ A) (hT : T ≤ 512 * A) :
    4194304 * T * (65536 * (128 * A) ^ 3 + 16) ^ 2 ≤ (2 : ℕ) ^ 107 * A ^ 7 := by
  have h13 : A ≤ A ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ A) (by decide : 1 ≤ 3)
  have hU : 65536 * (128 * A) ^ 3 + 16 ≤ (2 : ℕ) ^ 38 * A ^ 3 := by
    norm_num
    nlinarith only [hA, h13]
  calc
    _ ≤ 4194304 * (512 * A) * ((2 : ℕ) ^ 38 * A ^ 3) ^ 2 := by gcongr
    _ = _ := by ring

/-- G260: original input supplies every new scalar setup/finish word bound. -/
theorem gaussian_extended_exp_stage_charge (d k s v : ℕ) (input : GaussianDyadicArray d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let source := gaussianBinarySourceArray d (gaussianOptimizedPrecisions k s v).first input
    (generalFloorPreparedExtendedExpRun d k s v source.values).extraCharge ≤
      (2 : ℕ) ^ 107 * 2 ^ k * (k + s + v + 16) ^ 7 := by
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  let T := gaussianSplitExpLoopSteps (s + 2) P.last
  let W := 65536 * (128 * A) ^ 3
  let third := generalFloorOptimizedHalfRun d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianShortShiftReencode (gaussianArrayInput input) P.first)
  have hA : 16 ≤ A := by dsimp only [A]; omega
  have hsb : s + 2 ≤ A := by dsimp only [A]; omega
  have he := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * A ∧ P.log ≤ 32 * A ∧ P.half ≤ 32 * A ∧ P.last ≤ 32 * A at he
  have hT : T ≤ 512 * A := by
    have hh := gaussian_split_exp_loop_steps_bound (s + 2) P.last
    change T ≤ 2 * P.last + 16 * (s + 2) + 128 at hh
    omega
  have point (j : Fin (2 ^ k)) :
      (gaussianExtendedSplitCore P.half third.values[j.val] (s + 2) P.last).extraCharge ≤
        (2 : ℕ) ^ 107 * A ^ 7 := by
    have hw := gaussian_optimized_full_split_work d k s v (gaussianArrayInput input) hfit hP j
    have hf := (gaussian_extended_split_certificate P.half (s + 2) P.last third.values[j.val]).2 W hw
    exact (Nat.le_add_left _ _).trans (hf.trans (extended_exp_budget A T hA hT))
  dsimp only
  rw [extended_control_reference_charge, gaussian_optimized_resource_third_eq]
  change (gaussianExtendedSplitArray P.half (s + 2) P.last third.values).extraCharge ≤ _
  simp only [gaussianExtendedSplitArray, Vector.getElem_map]
  calc
    _ ≤ ∑ _j : Fin (2 ^ k), (2 : ℕ) ^ 107 * A ^ 7 :=
      Finset.sum_le_sum (fun j _ => point j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      dsimp only [A]; ring

/-- G261: same original all-circle output, with complete scalar exp scans. -/
theorem gaussian_extended_exp_finite_certificate : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorExtendedExpFiniteRun d t input
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput r.previous.previous.previous.previous.output))
  r.previous = generalFloorSplitControlFiniteRun d t input ∧
  r.previous.previous.previous.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  r.previous.previous.previous.previous.sourceCharge + r.previous.previous.previous.previous.fftCharge +
    r.previous.previous.previous.previous.pointCharge + r.previous.previous.previous.previous.outputCharge +
    r.previous.previous.previous.controlCharge + r.previous.previous.logCharge + r.previous.splitCharge +
    r.extraCharge ≤ (2 : ℕ) ^ 108 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) := by
  intro d t input hd hP
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let r := generalFloorExtendedExpFiniteRun d t input
  have hfit : d + 1 ≤ 2 ^ k := by
    have hh := (gaussian_sqrt_grid_sufficient d s hd (by dsimp only [s]; omega)).2.1
    change 2 * d < 2 ^ k at hh
    omega
  have heq := gaussian_extended_exp_finite_previous d t input
  have h := gaussian_split_control_finite_certificate d t input hd hP
  rw [← heq] at h
  have hc := gaussian_extended_exp_stage_charge d k s v input hfit hP
  change r.extraCharge ≤ (2 : ℕ) ^ 107 * 2 ^ k * A ^ 7 at hc
  dsimp only
  refine ⟨heq, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  have hp := h.2.2.2.2
  change r.previous.previous.previous.previous.sourceCharge + r.previous.previous.previous.previous.fftCharge +
    r.previous.previous.previous.previous.pointCharge + r.previous.previous.previous.previous.outputCharge +
    r.previous.previous.previous.controlCharge + r.previous.previous.logCharge + r.previous.splitCharge ≤
      (2 : ℕ) ^ 103 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * A ^ 7) at hp
  change r.previous.previous.previous.previous.sourceCharge + r.previous.previous.previous.previous.fftCharge +
    r.previous.previous.previous.previous.pointCharge + r.previous.previous.previous.previous.outputCharge +
    r.previous.previous.previous.controlCharge + r.previous.previous.logCharge + r.previous.splitCharge + r.extraCharge ≤
      (2 : ℕ) ^ 108 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * A ^ 7)
  norm_num at hp hc ⊢
  nlinarith only [hp, hc, Nat.zero_le ((gaussianArrayPayload input) ^ 2), Nat.zero_le (2 ^ k * A ^ 7)]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
