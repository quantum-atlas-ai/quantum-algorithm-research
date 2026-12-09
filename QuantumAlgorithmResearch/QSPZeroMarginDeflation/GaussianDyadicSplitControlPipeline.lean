import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitControlPipelineModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitControlIntegration
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Same-run split control and original-input all-circle fee certificate. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem gaussian_controlled_split_array_previous (a B b : ℕ) {m : ℕ}
    (xs : Vector GaussianDyadicScalar m) :
    (gaussianControlledSplitArray a B b xs).previous = gaussianAssemblySplitArray a B b xs := by
  dsimp only [gaussianControlledSplitArray, gaussianAssemblySplitArray]
  simp only [Vector.map_map, Function.comp_def, Vector.getElem_map, gaussian_controlled_split_previous]

/-- G290: complete preservation includes the existing pi fee fields. -/
theorem gaussian_prepared_controlled_split_previous (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedControlledSplitRun d p source).previous = generalFloorPreparedAssemblyRun d p source := by
  dsimp only [generalFloorPreparedControlledSplitRun, generalFloorPreparedAssemblyRun]
  rw [gaussian_controlled_split_array_previous]

theorem gaussian_parameter_controlled_split_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorParameterControlledSplitRun d t input).previous = generalFloorParameterAssemblyFiniteRun d t input := by
  dsimp only [generalFloorParameterControlledSplitRun, generalFloorParameterAssemblyFiniteRun]
  rw [gaussian_prepared_controlled_split_previous]

private theorem controlled_counted_table_value (b k : ℕ) :
    (gaussianCountedDirectTable b k).table = gaussianDirectTwiddles b k :=
  (gaussian_counted_direct_table_correct b k).1

private theorem controlled_reference_charge (d t : ℕ) (input : GaussianDyadicArray d) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let P := gaussianOptimizedPrecisions k s v
    let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
    (generalFloorParameterControlledSplitRun d t input).setupCharge =
      (gaussianControlledSplitArray P.half (s + 2) P.last q.third.values).setupCharge := by
  dsimp only [generalFloorParameterControlledSplitRun]
  rw [gaussian_parameter_scan_value]
  dsimp only [generalFloorPreparedControlledSplitRun, gaussianParameterReference, GaussianParameterValues.precisions,
    generalFloorOptimizedResourceRun]
  simp only [gaussian_pi_fft_storage_previous, gaussian_binary_source_array_value,
    gaussian_scan_log_array_values, Vector.getElem_ofFn, Vector.getElem_map, Vector.map_map,
    Function.comp_def, gaussianScanIntToNat, gaussian_fft_control_positive_value,
    gaussian_fft_control_value, (gaussian_fft_direct_storage_correct _ _).2, controlled_counted_table_value,
    gaussian_binary_positive_value, gaussian_binary_fft_value, gaussianBinaryDefectSetup,
    gaussian_binary_defect_core_value, gaussian_binary_half_value, Nat.cast_pow, Nat.cast_ofNat]


/-- G291: the raw finite input bounds every executed setup and counter scan. -/
theorem gaussian_parameter_controlled_split_charge (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    (generalFloorParameterControlledSplitRun d t input).setupCharge ≤ (2 : ℕ) ^ 56 * 2 ^ k * (k + s + v + 16) ^ 3 := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  let W := 65536 * (128 * A) ^ 3
  let T := gaussianSplitExpLoopSteps (s + 2) P.last
  let p := gaussianSplitPrecision (s + 2) P.last
  let third := generalFloorOptimizedHalfRun d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianShortShiftReencode (gaussianArrayInput input) P.first)
  have hfit : d + 1 ≤ 2 ^ k := by
    have h := (gaussian_sqrt_grid_sufficient d s hd (by dsimp only [s]; omega)).2.1
    change 2 * d < 2 ^ k at h
    omega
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
  dsimp only
  rw [controlled_reference_charge, gaussian_optimized_resource_third_eq]
  change (gaussianControlledSplitArray P.half (s + 2) P.last third.values).setupCharge ≤ _
  simp only [gaussianControlledSplitArray, Vector.getElem_map]
  calc
    _ ≤ ∑ _j : Fin (2 ^ k), (2 : ℕ) ^ 56 * A ^ 3 := Finset.sum_le_sum (fun j _ => point j)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- G292: all old records, same output and now paid split metadata. -/
theorem gaussian_parameter_controlled_split_certificate : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorParameterControlledSplitRun d t input
  let old := r.previous.previous.previous.previous
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput old.previous.previous.previous.previous.previous.output))
  r.previous = generalFloorParameterAssemblyFiniteRun d t input ∧
  r.previous.previous = generalFloorParameterReductionFiniteRun d t input ∧
  r.previous.previous.previous = generalFloorParameterPiFiniteRun d t input ∧
  r.previous.previous.previous.previous = generalFloorParameterExpFiniteRun d t input ∧
  gaussianParameterExpErase old = generalFloorParameterScanFiniteRun d t input ∧
  old.parameterCharge = (gaussianParameterScan d t).charge ∧
  old.previous.previous.previous.previous.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  old.previous.previous.previous.previous.previous.sourceCharge + old.previous.previous.previous.previous.previous.fftCharge +
    old.previous.previous.previous.previous.previous.pointCharge + old.previous.previous.previous.previous.previous.outputCharge +
    old.previous.previous.previous.previous.controlCharge + old.previous.previous.previous.logCharge + old.previous.previous.splitCharge +
    old.previous.extraCharge + old.parameterCharge + r.previous.previous.previous.piCharge + r.previous.previous.reductionCharge + r.previous.assemblyCharge + r.setupCharge ≤
      (2 : ℕ) ^ 113 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7)
 := by
  intro d t input hd hP
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let B := (gaussianArrayPayload input) ^ 2 + 2 ^ k * A ^ 7
  let r := generalFloorParameterControlledSplitRun d t input
  have heq := gaussian_parameter_controlled_split_previous d t input
  have h := gaussian_parameter_assembly_finite_certificate d t input hd hP
  rw [← heq] at h
  rcases h with ⟨hasm, hred, hprev, hparam, hplan, hout, hdeg, hcircle, hfee⟩
  dsimp only
  refine ⟨heq, hasm, hred, hprev, hparam, hplan, hout, hdeg, hcircle, ?_⟩
  have hp := gaussian_parameter_controlled_split_charge d t input hd hP
  change r.setupCharge ≤ (2 : ℕ) ^ 56 * 2 ^ k * A ^ 3 at hp
  have hA : 1 ≤ A := by dsimp only [A]; omega
  have h57 : A ^ 3 ≤ A ^ 7 := pow_le_pow_right₀ hA (by decide)
  have hNB : 2 ^ k * A ^ 3 ≤ B :=
    (Nat.mul_le_mul_left (2 ^ k) h57).trans (Nat.le_add_left _ _)
  have hpB : r.setupCharge ≤ (2 : ℕ) ^ 56 * B := by
    calc
      _ ≤ (2 : ℕ) ^ 56 * 2 ^ k * A ^ 3 := hp
      _ = (2 : ℕ) ^ 56 * (2 ^ k * A ^ 3) := by ring
      _ ≤ (2 : ℕ) ^ 56 * B := Nat.mul_le_mul_left _ hNB
  change _ ≤ (2 : ℕ) ^ 112 * B at hfee
  change _ ≤ (2 : ℕ) ^ 113 * B
  calc
    _ ≤ (2 : ℕ) ^ 112 * B + (2 : ℕ) ^ 56 * B := Nat.add_le_add hfee hpB
    _ = ((2 : ℕ) ^ 112 + (2 : ℕ) ^ 56) * B := by ring
    _ ≤ (2 : ℕ) ^ 113 * B := Nat.mul_le_mul_right B (by norm_num)


end QuantumAlgorithmResearch.QSPZeroMarginDeflation
