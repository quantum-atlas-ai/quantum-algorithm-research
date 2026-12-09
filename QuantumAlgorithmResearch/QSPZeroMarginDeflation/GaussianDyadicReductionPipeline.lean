import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicReductionPipelineModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicReducedAngleScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicPiPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Paid reduction and angle actually feed the phase exp and fourth FFT.
Every earlier public record and fee is preserved, without a parallel run. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- G275: the retained pi and angle share precisely the R38 execution. -/
theorem gaussian_extended_reduced_angle_records (a b : ℕ) (y : ℤ) :
    let r := gaussianExtendedReducedAngle a y b
    r.pi = (gaussianScanPi (b + y.natAbs.size + 2)).value ∧
    r.reduction = gaussianPhaseReduction a y r.pi.value ∧
    r.value = gaussianReducedAngle a y b ∧
    r.piCharge = (gaussianScanPi (b + y.natAbs.size + 2)).charge ∧
    r.piCharge + r.reductionCharge = (gaussianScanReducedAngle a y b).charge := by
  refine ⟨rfl, ?_, ?_, rfl, ?_⟩
  · simp only [gaussianExtendedReducedAngle, gaussian_scan_phase_reduction_value]
  · exact gaussian_scan_reduced_angle_value a b y
  · dsimp only [gaussianExtendedReducedAngle, gaussianScanReducedAngle]
    ac_rfl

theorem gaussian_reduction_split_previous (a B b : ℕ) (x : GaussianDyadicScalar) :
    (gaussianReductionSplitCore a x B b).previous = gaussianPiSplitCore a x B b := by
  simp only [gaussianReductionSplitCore, gaussianPiSplitCore, gaussianExtendedReducedAngle,
    gaussianScanNatSize, gaussianScanNatAdd, gaussian_scan_phase_reduction_value,
    gaussian_scan_pow2_value, gaussianScanNatCast, gaussian_scan_int_mul_value,
    gaussian_scan_int_div_value, Nat.cast_pow, Nat.cast_ofNat]

/-- G276: no second pi execution is added to the old scalar record. -/
theorem gaussian_reduction_split_certificate (a B b : ℕ) (x : GaussianDyadicScalar) :
    let r := gaussianReductionSplitCore a x B b
    r.previous = gaussianPiSplitCore a x B b ∧
    r.reductionCharge ≤ (2 : ℕ) ^ 40 * (a + gaussianSplitPrecision B b + x.2.natAbs.size + 80) ^ 5 := by
  refine ⟨gaussian_reduction_split_previous a B b x, ?_⟩
  have he := (gaussian_extended_reduced_angle_records a (gaussianSplitPrecision B b) x.2).2.2.2.2
  have hb := (gaussian_scan_reduced_angle_certificate a (gaussianSplitPrecision B b) x.2).2
  rw [← he] at hb
  exact (Nat.le_add_left _ _).trans hb

theorem gaussian_reduction_split_array_previous (a B b : ℕ) {m : ℕ}
    (xs : Vector GaussianDyadicScalar m) :
    (gaussianReductionSplitArray a B b xs).previous = gaussianPiSplitArray a B b xs := by
  dsimp only [gaussianReductionSplitArray, gaussianPiSplitArray]
  simp only [Vector.map_map, Function.comp_def, Vector.getElem_map, gaussian_reduction_split_previous]

/-- G277: complete preservation includes the existing pi fee fields. -/
theorem gaussian_prepared_reduction_previous (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedReductionRun d p source).previous = generalFloorPreparedPiRun d p source := by
  dsimp only [generalFloorPreparedReductionRun, generalFloorPreparedPiRun]
  rw [gaussian_reduction_split_array_previous]

theorem gaussian_parameter_reduction_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorParameterReductionFiniteRun d t input).previous = generalFloorParameterPiFiniteRun d t input := by
  dsimp only [generalFloorParameterReductionFiniteRun, generalFloorParameterPiFiniteRun]
  rw [gaussian_prepared_reduction_previous]

private theorem reduction_counted_table_value (b k : ℕ) :
    (gaussianCountedDirectTable b k).table = gaussianDirectTwiddles b k :=
  (gaussian_counted_direct_table_correct b k).1

private theorem reduction_control_reference_charge (d t : ℕ) (input : GaussianDyadicArray d) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let P := gaussianOptimizedPrecisions k s v
    let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
    (generalFloorParameterReductionFiniteRun d t input).reductionCharge =
      (gaussianReductionSplitArray P.half (s + 2) P.last q.third.values).reductionCharge := by
  dsimp only [generalFloorParameterReductionFiniteRun]
  rw [gaussian_parameter_scan_value]
  dsimp only [generalFloorPreparedReductionRun, gaussianParameterReference, GaussianParameterValues.precisions,
    generalFloorOptimizedResourceRun]
  simp only [gaussian_pi_fft_storage_previous, gaussian_binary_source_array_value,
    gaussian_scan_log_array_values, Vector.getElem_ofFn, Vector.getElem_map, Vector.map_map,
    Function.comp_def, gaussianScanIntToNat, gaussian_fft_control_positive_value,
    gaussian_fft_control_value, (gaussian_fft_direct_storage_correct _ _).2, reduction_counted_table_value,
    gaussian_binary_positive_value, gaussian_binary_fft_value, gaussianBinaryDefectSetup,
    gaussian_binary_defect_core_value, gaussian_binary_half_value, Nat.cast_pow, Nat.cast_ofNat]

/-- G278: the original valid input controls all new reduction/angle work. -/
theorem gaussian_parameter_reduction_charge (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    (generalFloorParameterReductionFiniteRun d t input).reductionCharge ≤ (2 : ℕ) ^ 80 * 2 ^ k * (k + s + v + 16) ^ 5 := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  let third := generalFloorOptimizedHalfRun d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianShortShiftReencode (gaussianArrayInput input) P.first)
  have hfit : d + 1 ≤ 2 ^ k := by
    have h := (gaussian_sqrt_grid_sufficient d s hd (by dsimp only [s]; omega)).2.1
    change 2 * d < 2 ^ k at h
    omega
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
  dsimp only
  rw [reduction_control_reference_charge, gaussian_optimized_resource_third_eq]
  change (gaussianReductionSplitArray P.half (s + 2) P.last third.values).reductionCharge ≤ _
  simp only [gaussianReductionSplitArray, Vector.getElem_map]
  calc
    _ ≤ ∑ _j : Fin (2 ^ k), (2 : ℕ) ^ 80 * A ^ 5 := Finset.sum_le_sum (fun j _ => point j)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- G279: all original finite fields and all-circle guarantees, with the new scans. -/
theorem gaussian_parameter_reduction_finite_certificate : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorParameterReductionFiniteRun d t input
  let old := r.previous.previous
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput old.previous.previous.previous.previous.previous.output))
  r.previous = generalFloorParameterPiFiniteRun d t input ∧
  r.previous.previous = generalFloorParameterExpFiniteRun d t input ∧
  gaussianParameterExpErase old = generalFloorParameterScanFiniteRun d t input ∧
  old.parameterCharge = (gaussianParameterScan d t).charge ∧
  old.previous.previous.previous.previous.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  old.previous.previous.previous.previous.previous.sourceCharge + old.previous.previous.previous.previous.previous.fftCharge +
    old.previous.previous.previous.previous.previous.pointCharge + old.previous.previous.previous.previous.previous.outputCharge +
    old.previous.previous.previous.previous.controlCharge + old.previous.previous.previous.logCharge + old.previous.previous.splitCharge +
    old.previous.extraCharge + old.parameterCharge + r.previous.piCharge + r.reductionCharge ≤
      (2 : ℕ) ^ 111 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7)
 := by
  intro d t input hd hP
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let B := (gaussianArrayPayload input) ^ 2 + 2 ^ k * A ^ 7
  let r := generalFloorParameterReductionFiniteRun d t input
  have heq := gaussian_parameter_reduction_previous d t input
  have h := gaussian_parameter_pi_finite_certificate d t input hd hP
  rw [← heq] at h
  rcases h with ⟨hprev, hparam, hplan, hout, hdeg, hcircle, hfee⟩
  dsimp only
  refine ⟨heq, hprev, hparam, hplan, hout, hdeg, hcircle, ?_⟩
  have hp := gaussian_parameter_reduction_charge d t input hd hP
  change r.reductionCharge ≤ (2 : ℕ) ^ 80 * 2 ^ k * A ^ 5 at hp
  have hA : 1 ≤ A := by dsimp only [A]; omega
  have h57 : A ^ 5 ≤ A ^ 7 := pow_le_pow_right₀ hA (by decide)
  have hNB : 2 ^ k * A ^ 5 ≤ B :=
    (Nat.mul_le_mul_left (2 ^ k) h57).trans (Nat.le_add_left _ _)
  have hpB : r.reductionCharge ≤ (2 : ℕ) ^ 80 * B := by
    calc
      _ ≤ (2 : ℕ) ^ 80 * 2 ^ k * A ^ 5 := hp
      _ = (2 : ℕ) ^ 80 * (2 ^ k * A ^ 5) := by ring
      _ ≤ (2 : ℕ) ^ 80 * B := Nat.mul_le_mul_left _ hNB
  change _ ≤ (2 : ℕ) ^ 110 * B at hfee
  change _ ≤ (2 : ℕ) ^ 111 * B
  calc
    _ ≤ (2 : ℕ) ^ 110 * B + (2 : ℕ) ^ 80 * B := Nat.add_le_add hfee hpB
    _ = ((2 : ℕ) ^ 110 + (2 : ℕ) ^ 80) * B := by ring
    _ ≤ (2 : ℕ) ^ 111 * B := Nat.mul_le_mul_right B (by norm_num)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
