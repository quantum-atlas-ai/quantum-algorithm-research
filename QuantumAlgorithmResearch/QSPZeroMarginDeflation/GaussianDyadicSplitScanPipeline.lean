import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitScanPipelineModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpScanIntegration
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicLogScanPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Actual split-loop scans feeding the fourth FFT, with original-input
bounds and the unchanged all-circle finite-output guarantee. The fee is
only for the declared selected scope, not all program work or peak storage. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- Array erasure also covers the empty array. -/
theorem gaussian_loop_scan_split_array_values (a B b : ℕ) {m : ℕ}
    (xs : Vector GaussianDyadicScalar m) :
    (gaussianLoopScanSplitArray a B b xs).values =
      xs.map (fun x => (gaussianOptimizedSplitCore a x B b).value) := by
  dsimp only [gaussianLoopScanSplitArray]
  simp only [Vector.map_map, Function.comp_def, gaussian_loop_scan_split_core_value]

/-- G251: every original stage and fee survives the actual replacement. -/
theorem gaussian_prepared_split_control_previous (d k s v : ℕ)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedSplitControlRun d k s v source).previous =
      generalFloorPreparedLogControlRun d k s v source := by
  dsimp only [generalFloorPreparedSplitControlRun, generalFloorPreparedLogControlRun]
  simp only [gaussian_loop_scan_split_array_values, Vector.map_map, Function.comp_def]

/-- Preserve the full R29 public record, not merely the output polynomial. -/
theorem gaussian_split_control_finite_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorSplitControlFiniteRun d t input).previous =
      generalFloorLogControlFiniteRun d t input := by
  dsimp only [generalFloorSplitControlFiniteRun, generalFloorLogControlFiniteRun]
  rw [gaussian_prepared_split_control_previous]

private theorem split_counted_table_value (b k : ℕ) :
    (gaussianCountedDirectTable b k).table = gaussianDirectTwiddles b k :=
  (gaussian_counted_direct_table_correct b k).1

/-- Identify the actual third FFT only for proof-side reuse of its word bounds. -/
private theorem split_control_third_values (d k s v : ℕ) (input : GaussianDyadicArray d) :
    let P := gaussianOptimizedPrecisions k s v
    let source := gaussianBinarySourceArray d P.first input
    (generalFloorPreparedLogControlRun d k s v source.values).stages.third.binary.run =
      (generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)).third := by
  dsimp only [generalFloorPreparedLogControlRun, generalFloorOptimizedResourceRun]
  rw [gaussian_binary_source_array_value]
  simp only [gaussian_scan_log_array_values, Vector.getElem_ofFn, Vector.getElem_map,
    Vector.map_map, Function.comp_def, gaussianScanIntToNat,
    gaussian_fft_control_positive_value, gaussian_fft_control_value,
    (gaussian_fft_direct_storage_correct _ _).2, split_counted_table_value,
    gaussian_binary_positive_value, gaussian_binary_fft_value,
    gaussianBinaryDefectSetup, gaussian_binary_defect_core_value,
    gaussian_binary_half_value, Nat.cast_pow, Nat.cast_ofNat]

private theorem split_control_reference_charge (d k s v : ℕ) (input : GaussianDyadicArray d) :
    let P := gaussianOptimizedPrecisions k s v
    let source := gaussianBinarySourceArray d P.first input
    let r := generalFloorPreparedSplitControlRun d k s v source.values
    let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
    r.splitCharge = (gaussianLoopScanSplitArray P.half (s + 2) P.last q.third.values).charge := by
  dsimp only
  change (gaussianLoopScanSplitArray _ _ _
    (generalFloorPreparedLogControlRun d k s v
      (gaussianBinarySourceArray d (gaussianOptimizedPrecisions k s v).first input).values).stages.third.binary.run.values).charge = _
  rw [split_control_third_values]

/-- The iteration count is linear in the local accuracy and real-part bound. -/
theorem gaussian_split_exp_loop_steps_bound (B b : ℕ) :
    gaussianSplitExpLoopSteps B b ≤ 2 * b + 16 * B + 128 := by
  let p := gaussianSplitPrecision B b
  have hr := (gaussian_exp_parameter_bounds B p).2
  have hsize : (B + 1).size ≤ B + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hp : gaussianExpTerms 8 (p + 3 + 2) = p + 77 := by
    simp only [gaussianExpTerms, show gaussianExpScale 8 = 5 by decide]
    norm_num
  have hs : gaussianExpScale 8 = 5 := by decide
  change gaussianExpTerms B (p + 2) + gaussianExpScale B +
    gaussianExpTerms 8 (p + 3 + 2) + gaussianExpScale 8 + 4 ≤ _
  rw [hp, hs, gaussianExpScale]
  dsimp only [p, gaussianSplitPrecision] at hr ⊢
  omega

private theorem split_loop_budget (A T : ℕ) (hA : 16 ≤ A) (hT : T ≤ 512 * A) :
    32768 * T * (65536 * (128 * A) ^ 3 + 2 * T.size + 8) ^ 2 ≤ (2 : ℕ) ^ 100 * A ^ 7 := by
  have hsize : T.size ≤ T := Nat.size_le.mpr Nat.lt_two_pow_self
  have h13 : A ≤ A ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ A) (by decide : 1 ≤ 3)
  have hU : 65536 * (128 * A) ^ 3 + 2 * T.size + 8 ≤ (2 : ℕ) ^ 38 * A ^ 3 := by
    norm_num
    nlinarith only [hT, hsize, h13, hA]
  calc
    _ ≤ 32768 * (512 * A) * ((2 : ℕ) ^ 38 * A ^ 3) ^ 2 := by gcongr
    _ = _ := by ring

/-- G252: the original input supplies all loop and array-copy word bounds. -/
theorem gaussian_split_control_stage_charge (d k s v : ℕ) (input : GaussianDyadicArray d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let P := gaussianOptimizedPrecisions k s v
    let source := gaussianBinarySourceArray d P.first input
    let r := generalFloorPreparedSplitControlRun d k s v source.values
    r.splitCharge ≤ (2 : ℕ) ^ 102 * 2 ^ k * (k + s + v + 16) ^ 7 := by
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  let T := gaussianSplitExpLoopSteps (s + 2) P.last
  let W := 65536 * (128 * A) ^ 3
  let third := generalFloorOptimizedHalfRun d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianShortShiftReencode (gaussianArrayInput input) P.first)

  have hA : 16 ≤ A := by dsimp only [A]; omega
  have hB : s + 2 ≤ A := by dsimp only [A]; omega
  have henv := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * A ∧ P.log ≤ 32 * A ∧ P.half ≤ 32 * A ∧ P.last ≤ 32 * A at henv
  have hT : T ≤ 512 * A := by
    have ht := gaussian_split_exp_loop_steps_bound (s + 2) P.last
    change T ≤ 2 * P.last + 16 * (s + 2) + 128 at ht
    omega
  have hps : P.half.size ≤ 32 * A := (Nat.size_le.mpr Nat.lt_two_pow_self).trans henv.2.2.1
  have hbs : (s + 2).size ≤ A := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hB
  have hls : P.last.size ≤ 32 * A := (Nat.size_le.mpr Nat.lt_two_pow_self).trans henv.2.2.2
  have h17 : A ≤ A ^ 7 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ A) (by decide : 1 ≤ 7)
  have cell (j : Fin (2 ^ k)) :
      let x := third.values[j.val]
      let r := gaussianLoopScanSplitCore P.half x (s + 2) P.last
      r.charge + 8 * (j.val.size + P.half.size + (s + 2).size + P.last.size +
        x.1.natAbs.size + x.2.natAbs.size + r.value.value.1.natAbs.size +
        r.value.value.2.natAbs.size + 8) ≤ (2 : ℕ) ^ 101 * A ^ 7 := by
    let x := third.values[j.val]
    let r := gaussianLoopScanSplitCore P.half x (s + 2) P.last
    have hw := gaussian_optimized_full_split_work d k s v (gaussianArrayInput input) hfit hP j
    have hf := (gaussian_loop_scan_split_core_certificate P.half (s + 2) P.last x).2 W hw
    have hfee : r.charge ≤ (2 : ℕ) ^ 100 * A ^ 7 := hf.trans (split_loop_budget A T hA hT)
    have hx0 := gaussian_optimized_half_bits d k s v (gaussianArrayInput input) hfit hP j
    change GaussianScalarBits x (P.half + k + (s + 2).size + 2) at hx0
    have hxlen : P.half + k + (s + 2).size + 2 ≤ 64 * A := by
      have hk : k ≤ A := by dsimp only [A]; omega
      omega
    have hx : GaussianScalarBits x (64 * A) := ⟨hx0.1.trans hxlen, hx0.2.trans hxlen⟩
    have hre : |(gaussianScalarDecode P.half x).re| ≤ ((s + 2 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using
        gaussian_optimized_half_real_bound d k s v (gaussianArrayInput input) hfit hP j
    have ho : GaussianScalarBits r.value.value (64 * A) := by
      have h := (gaussian_loop_scan_split_input_certificate P.half (s + 2) P.last x hre).2.1
      exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩
    have hj : j.val.size ≤ A := (Nat.size_le.mpr j.isLt).trans (by dsimp only [A]; omega)
    have hcopy : 8 * (j.val.size + P.half.size + (s + 2).size + P.last.size +
        x.1.natAbs.size + x.2.natAbs.size + r.value.value.1.natAbs.size +
        r.value.value.2.natAbs.size + 8) ≤ 8192 * A := by
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨ho1, ho2⟩ := ho
      omega
    change r.charge + _ ≤ _
    norm_num at hfee ⊢
    nlinarith only [hfee, hcopy, h17, Nat.zero_le (A ^ 7)]
  have hsum : (∑ j : Fin (2 ^ k),
      ((gaussianLoopScanSplitCore P.half third.values[j.val] (s + 2) P.last).charge +
        8 * (j.val.size + P.half.size + (s + 2).size + P.last.size +
          third.values[j.val].1.natAbs.size + third.values[j.val].2.natAbs.size +
          (gaussianLoopScanSplitCore P.half third.values[j.val] (s + 2) P.last).value.value.1.natAbs.size +
          (gaussianLoopScanSplitCore P.half third.values[j.val] (s + 2) P.last).value.value.2.natAbs.size + 8))) ≤
        (2 : ℕ) ^ 101 * 2 ^ k * A ^ 7 := by
    calc
      _ ≤ ∑ _j : Fin (2 ^ k), (2 : ℕ) ^ 101 * A ^ 7 := Finset.sum_le_sum (fun j _ => cell j)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hheader : P.half.size + (s + 2).size + P.last.size + (2 ^ k).size + 8 ≤ 128 * A := by
    simp only [Nat.size_pow]
    dsimp only [A] at hps hbs hls ⊢
    omega
  have hAN : A ≤ 2 ^ k * A := Nat.le_mul_of_pos_left _ (by positivity)
  have hN17 := Nat.mul_le_mul_left (2 ^ k) h17
  dsimp only
  rw [split_control_reference_charge, gaussian_optimized_resource_third_eq]
  change (gaussianLoopScanSplitArray P.half (s + 2) P.last third.values).charge ≤ _
  simp only [gaussianLoopScanSplitArray, Vector.getElem_map]
  change P.half.size + (s + 2).size + P.last.size + (2 ^ k).size + 8 + _ ≤
    (2 : ℕ) ^ 102 * 2 ^ k * A ^ 7
  norm_num at hsum ⊢
  nlinarith only [hsum, hheader, hAN, hN17, Nat.zero_le (2 ^ k * A ^ 7)]

/-- G253: same finite output and all earlier fee fields, plus actual split
loop/array scans. This selected scope still excludes the remaining kernels. -/
theorem gaussian_split_control_finite_certificate (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let r := generalFloorSplitControlFiniteRun d t input
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput r.previous.previous.previous.output))
    r.previous = generalFloorLogControlFiniteRun d t input ∧
    r.previous.previous.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    r.previous.previous.previous.sourceCharge + r.previous.previous.previous.fftCharge +
      r.previous.previous.previous.pointCharge + r.previous.previous.previous.outputCharge +
      r.previous.previous.controlCharge + r.previous.logCharge + r.splitCharge ≤
        (2 : ℕ) ^ 103 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let r := generalFloorSplitControlFiniteRun d t input
  have hfit : d + 1 ≤ 2 ^ k := by
    have h := (gaussian_sqrt_grid_sufficient d s hd (by dsimp only [s]; omega)).2.1
    change 2 * d < 2 ^ k at h
    omega

  have heq := gaussian_split_control_finite_previous d t input
  have h := gaussian_log_control_finite_certificate d t input hd hP
  rw [← heq] at h
  have hs := gaussian_split_control_stage_charge d k s v input hfit hP
  change r.splitCharge ≤ (2 : ℕ) ^ 102 * 2 ^ k * A ^ 7 at hs
  dsimp only
  refine ⟨heq, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  have hp := h.2.2.2.2
  change r.previous.previous.previous.sourceCharge + r.previous.previous.previous.fftCharge +
    r.previous.previous.previous.pointCharge + r.previous.previous.previous.outputCharge +
    r.previous.previous.controlCharge + r.previous.logCharge ≤
    19807040628566084398385987584 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * A ^ 5) at hp
  have h57 : A ^ 5 ≤ A ^ 7 := pow_le_pow_right₀ (by dsimp only [A]; omega) (by decide)
  have hp' : r.previous.previous.previous.sourceCharge + r.previous.previous.previous.fftCharge +
      r.previous.previous.previous.pointCharge + r.previous.previous.previous.outputCharge +
      r.previous.previous.controlCharge + r.previous.logCharge ≤
      19807040628566084398385987584 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * A ^ 7) :=
    hp.trans (by gcongr)
  change r.previous.previous.previous.sourceCharge + r.previous.previous.previous.fftCharge +
    r.previous.previous.previous.pointCharge + r.previous.previous.previous.outputCharge +
    r.previous.previous.controlCharge + r.previous.logCharge + r.splitCharge ≤
    (2 : ℕ) ^ 103 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * A ^ 7)
  norm_num at hs ⊢
  nlinarith only [hp', hs, Nat.zero_le ((gaussianArrayPayload input) ^ 2), Nat.zero_le (2 ^ k * A ^ 7)]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
