import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicPiPipelineModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicPiScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicParameterExpPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! All actual pi calls in the shared-plan pipeline. Reference runs occur
only in proofs. Scalar pi costs do not cover remaining split/table kernels. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem gaussian_pi_split_previous (a B b : ℕ) (x : GaussianDyadicScalar) :
    (gaussianPiSplitCore a x B b).previous = gaussianExtendedSplitCore a x B b := by
  dsimp only [gaussianPiSplitCore, gaussianExtendedSplitCore]
  rw [gaussian_scan_pi_value]

/-- G267: the same paid fraction and counters supply the complete split. -/
theorem gaussian_pi_split_certificate (a B b : ℕ) (x : GaussianDyadicScalar) :
    let r := gaussianPiSplitCore a x B b
    r.previous = gaussianExtendedSplitCore a x B b ∧
    r.piCharge = (gaussianScanPi (gaussianSplitPrecision B b + x.2.natAbs.size + 2)).charge ∧
    r.piCharge ≤ (2 : ℕ) ^ 30 * (gaussianSplitPrecision B b + x.2.natAbs.size + 10) ^ 5 := by
  refine ⟨gaussian_pi_split_previous a B b x, rfl, ?_⟩
  change (gaussianScanPi (gaussianSplitPrecision B b + x.2.natAbs.size + 2)).charge ≤ _
  simpa only [Nat.add_assoc, show (2 : ℕ) + 8 = 10 by decide] using
    (gaussian_scan_pi_certificate (gaussianSplitPrecision B b + x.2.natAbs.size + 2)).2

theorem gaussian_pi_fft_storage_previous (b k : ℕ) :
    (gaussianPiFFTStorage b k).previous = gaussianFFTDirectStorage b k := by
  simp only [gaussianPiFFTStorage, gaussianFFTDirectStorage, gaussian_scan_pi_value,
    (gaussian_counted_pi_correct (b + 4)).1]

/-- G268: one shared paid pi, even when the table has no rows. -/
theorem gaussian_pi_fft_storage_certificate (b k : ℕ) :
    let r := gaussianPiFFTStorage b k
    r.previous = gaussianFFTDirectStorage b k ∧
    r.piCharge = (gaussianScanPi (b + 4)).charge ∧
    r.piCharge ≤ (2 : ℕ) ^ 30 * (b + 12) ^ 5 := by
  refine ⟨gaussian_pi_fft_storage_previous b k, rfl, ?_⟩
  change (gaussianScanPi (b + 4)).charge ≤ _
  simpa only [Nat.add_assoc, show (4 : ℕ) + 8 = 12 by decide] using
    (gaussian_scan_pi_certificate (b + 4)).2

theorem gaussian_pi_split_array_previous (a B b : ℕ) {m : ℕ}
    (xs : Vector GaussianDyadicScalar m) :
    (gaussianPiSplitArray a B b xs).previous = gaussianExtendedSplitArray a B b xs := by
  dsimp only [gaussianPiSplitArray, gaussianExtendedSplitArray]
  simp only [Vector.map_map, Function.comp_def, Vector.getElem_map, gaussian_pi_split_previous]

/-- G269: all original stage fields and all original fees remain equal. -/
theorem gaussian_prepared_pi_previous (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedPiRun d p source).previous = generalFloorPreparedParameterExpRun d p source := by
  dsimp only [generalFloorPreparedPiRun, generalFloorPreparedParameterExpRun]
  simp only [gaussian_pi_fft_storage_previous, gaussian_pi_split_array_previous]

theorem gaussian_parameter_pi_finite_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorParameterPiFiniteRun d t input).previous = generalFloorParameterExpFiniteRun d t input := by
  dsimp only [generalFloorParameterPiFiniteRun, generalFloorParameterExpFiniteRun]
  rw [gaussian_prepared_pi_previous]

private theorem pi_counted_table_value (b k : ℕ) :
    (gaussianCountedDirectTable b k).table = gaussianDirectTwiddles b k :=
  (gaussian_counted_direct_table_correct b k).1

private theorem pi_control_reference_charge (d t : ℕ) (input : GaussianDyadicArray d) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let P := gaussianOptimizedPrecisions k s v
    let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
    (generalFloorParameterPiFiniteRun d t input).piCharge =
      (gaussianScanPi (P.first + 4)).charge + (gaussianScanPi (P.log + 4)).charge +
      (gaussianScanPi (P.half + 4)).charge + (gaussianScanPi (P.last + 4)).charge +
      (gaussianPiSplitArray P.half (s + 2) P.last q.third.values).piCharge := by
  dsimp only [generalFloorParameterPiFiniteRun]
  rw [gaussian_parameter_scan_value]
  dsimp only [generalFloorPreparedPiRun, gaussianParameterReference, GaussianParameterValues.precisions,
    generalFloorOptimizedResourceRun]
  simp only [gaussian_pi_fft_storage_previous, gaussian_binary_source_array_value,
    gaussian_scan_log_array_values, Vector.getElem_ofFn, Vector.getElem_map, Vector.map_map,
    Function.comp_def, gaussianScanIntToNat, gaussian_fft_control_positive_value,
    gaussian_fft_control_value, (gaussian_fft_direct_storage_correct _ _).2, pi_counted_table_value,
    gaussian_binary_positive_value, gaussian_binary_fft_value, gaussianBinaryDefectSetup,
    gaussian_binary_defect_core_value, gaussian_binary_half_value, Nat.cast_pow, Nat.cast_ofNat]
  rfl

/-- G270: all N split pi calls and four shared table pi calls, from raw input. -/
theorem gaussian_parameter_pi_charge (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    (generalFloorParameterPiFiniteRun d t input).piCharge ≤ (2 : ℕ) ^ 67 * 2 ^ k * (k + s + v + 16) ^ 5 := by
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
  dsimp only
  rw [pi_control_reference_charge, gaussian_optimized_resource_third_eq]
  change (gaussianScanPi (P.first + 4)).charge + (gaussianScanPi (P.log + 4)).charge +
    (gaussianScanPi (P.half + 4)).charge + (gaussianScanPi (P.last + 4)).charge +
    (gaussianPiSplitArray P.half (s + 2) P.last third.values).piCharge ≤ (2 : ℕ) ^ 67 * 2 ^ k * A ^ 5
  norm_num at h1 h2 h3 h4 hsum ⊢
  nlinarith only [h1, h2, h3, h4, hsum, hAN, Nat.zero_le (2 ^ k * A ^ 5)]

/-- G271: same finite output and old records, now including every pi call. -/
theorem gaussian_parameter_pi_finite_certificate : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorParameterPiFiniteRun d t input
  let old := r.previous
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput old.previous.previous.previous.previous.previous.output))
  r.previous = generalFloorParameterExpFiniteRun d t input ∧
  gaussianParameterExpErase old = generalFloorParameterScanFiniteRun d t input ∧
  old.parameterCharge = (gaussianParameterScan d t).charge ∧
  old.previous.previous.previous.previous.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  old.previous.previous.previous.previous.previous.sourceCharge + old.previous.previous.previous.previous.previous.fftCharge +
    old.previous.previous.previous.previous.previous.pointCharge + old.previous.previous.previous.previous.previous.outputCharge +
    old.previous.previous.previous.previous.controlCharge + old.previous.previous.previous.logCharge + old.previous.previous.splitCharge +
    old.previous.extraCharge + old.parameterCharge + r.piCharge ≤
      (2 : ℕ) ^ 110 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) := by
  intro d t input hd hP
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let B := (gaussianArrayPayload input) ^ 2 + 2 ^ k * A ^ 7
  let r := generalFloorParameterPiFiniteRun d t input
  have heq := gaussian_parameter_pi_finite_previous d t input
  have h := gaussian_parameter_exp_finite_certificate d t input hd hP
  rw [← heq] at h
  rcases h with ⟨_hprev, hparam, hplan, hout, hdeg, hcircle, hfee⟩
  dsimp only
  refine ⟨heq, hparam, hplan, hout, hdeg, hcircle, ?_⟩
  have hp := gaussian_parameter_pi_charge d t input hd hP
  change r.piCharge ≤ (2 : ℕ) ^ 67 * 2 ^ k * A ^ 5 at hp
  have hA : 1 ≤ A := by dsimp only [A]; omega
  have h57 : A ^ 5 ≤ A ^ 7 := pow_le_pow_right₀ hA (by decide)
  have hNB : 2 ^ k * A ^ 5 ≤ B :=
    (Nat.mul_le_mul_left (2 ^ k) h57).trans (Nat.le_add_left _ _)
  have hpB : r.piCharge ≤ (2 : ℕ) ^ 67 * B := by
    calc
      _ ≤ (2 : ℕ) ^ 67 * 2 ^ k * A ^ 5 := hp
      _ = (2 : ℕ) ^ 67 * (2 ^ k * A ^ 5) := by ring
      _ ≤ (2 : ℕ) ^ 67 * B := Nat.mul_le_mul_left _ hNB
  change _ ≤ (2 : ℕ) ^ 109 * B at hfee
  change _ ≤ (2 : ℕ) ^ 110 * B
  calc
    _ ≤ (2 : ℕ) ^ 109 * B + (2 : ℕ) ^ 67 * B := Nat.add_le_add hfee hpB
    _ = ((2 : ℕ) ^ 109 + (2 : ℕ) ^ 67) * B := by ring
    _ ≤ (2 : ℕ) ^ 110 * B := Nat.mul_le_mul_right B (by norm_num)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
