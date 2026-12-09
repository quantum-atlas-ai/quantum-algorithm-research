import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAssemblyPipelineModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitAssemblyScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicReductionPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Numerical split finishing and all original fee fields belong to one run. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem gaussian_assembly_split_previous (a B b : ℕ) (x : GaussianDyadicScalar) :
    (gaussianAssemblySplitCore a x B b).previous = gaussianReductionSplitCore a x B b := by
  dsimp only [gaussianAssemblySplitCore, gaussianReductionSplitCore]
  rw [gaussian_scan_split_assembly_value]

private theorem assembly_exp_output (a B b W : ℕ) (x : GaussianDyadicScalar)
    (hw : GaussianExpWorkBounded a x B b W) :
    GaussianScalarBits (gaussianIntegerDyadicExp a x B b) W ∧ b + 1 ≤ W := by
  have h := hw.2.2
  simp only [gaussianIntegerExpWork, List.forall_mem_cons] at h
  rcases h with ⟨_hn1, _hn2, _hd, hs, _hp1, _hp2, h1, h2⟩
  refine ⟨⟨h1, h2.1⟩, ?_⟩
  simpa only [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl, Nat.size_pow] using hs

private theorem assembly_extended_exp_value (a B b : ℕ) (x : GaussianDyadicScalar) :
    (gaussianExtendedIntegerExp a x B b).previous.value.value = gaussianIntegerDyadicExp a x B b := by
  rw [gaussian_extended_integer_exp_previous, gaussian_loop_scan_integer_exp_value]
  rfl

/-- G283: old numerical work already supplies both raw exp outputs and p/b. -/
theorem gaussian_assembly_split_certificate (a B b : ℕ) (x : GaussianDyadicScalar) :
    let r := gaussianAssemblySplitCore a x B b
    r.previous = gaussianReductionSplitCore a x B b ∧
    (∀ W : ℕ, GaussianSplitAllWorkBounded a x B b W →
      r.assemblyCharge ≤ 16777216 * (W + 16) ^ 2) := by
  refine ⟨gaussian_assembly_split_previous a B b x, ?_⟩
  intro W hw
  let p := gaussianSplitPrecision B b
  let y := gaussianReducedAngle a x.2 p
  obtain ⟨hr, _h5, _h239, _hpi, _hred, _hang, hq, _hfin, _hprod⟩ := hw
  have hreal := assembly_exp_output a B p W (x.1, 0) hr
  have hphase := assembly_exp_output (p + 3) 8 (p + 3) W (0, y) hq
  have hp : p ≤ W := by omega
  have hb : b ≤ W := by dsimp only [p, gaussianSplitPrecision] at hp; omega
  have h := (gaussian_scan_split_assembly_certificate p b W
    (gaussianIntegerDyadicExp a (x.1, 0) B p)
    (gaussianIntegerDyadicExp (p + 3) (0, y) 8 (p + 3)) hreal.1 hphase.1 hp hb).2.2
  dsimp only [gaussianAssemblySplitCore]
  rw [assembly_extended_exp_value, assembly_extended_exp_value,
    (gaussian_extended_reduced_angle_records a p x.2).2.2.1]
  exact h

theorem gaussian_assembly_split_array_previous (a B b : ℕ) {m : ℕ}
    (xs : Vector GaussianDyadicScalar m) :
    (gaussianAssemblySplitArray a B b xs).previous = gaussianReductionSplitArray a B b xs := by
  dsimp only [gaussianAssemblySplitArray, gaussianReductionSplitArray]
  simp only [Vector.map_map, Function.comp_def, Vector.getElem_map, gaussian_assembly_split_previous]

/-- G284: complete preservation includes the existing pi fee fields. -/
theorem gaussian_prepared_assembly_previous (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedAssemblyRun d p source).previous = generalFloorPreparedReductionRun d p source := by
  dsimp only [generalFloorPreparedAssemblyRun, generalFloorPreparedReductionRun]
  rw [gaussian_assembly_split_array_previous]

theorem gaussian_parameter_assembly_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorParameterAssemblyFiniteRun d t input).previous = generalFloorParameterReductionFiniteRun d t input := by
  dsimp only [generalFloorParameterAssemblyFiniteRun, generalFloorParameterReductionFiniteRun]
  rw [gaussian_prepared_assembly_previous]

private theorem assembly_counted_table_value (b k : ℕ) :
    (gaussianCountedDirectTable b k).table = gaussianDirectTwiddles b k :=
  (gaussian_counted_direct_table_correct b k).1

private theorem assembly_control_reference_charge (d t : ℕ) (input : GaussianDyadicArray d) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let P := gaussianOptimizedPrecisions k s v
    let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
    (generalFloorParameterAssemblyFiniteRun d t input).assemblyCharge =
      (gaussianAssemblySplitArray P.half (s + 2) P.last q.third.values).assemblyCharge := by
  dsimp only [generalFloorParameterAssemblyFiniteRun]
  rw [gaussian_parameter_scan_value]
  dsimp only [generalFloorPreparedAssemblyRun, gaussianParameterReference, GaussianParameterValues.precisions,
    generalFloorOptimizedResourceRun]
  simp only [gaussian_pi_fft_storage_previous, gaussian_binary_source_array_value,
    gaussian_scan_log_array_values, Vector.getElem_ofFn, Vector.getElem_map, Vector.map_map,
    Function.comp_def, gaussianScanIntToNat, gaussian_fft_control_positive_value,
    gaussian_fft_control_value, (gaussian_fft_direct_storage_correct _ _).2, assembly_counted_table_value,
    gaussian_binary_positive_value, gaussian_binary_fft_value, gaussianBinaryDefectSetup,
    gaussian_binary_defect_core_value, gaussian_binary_half_value, Nat.cast_pow, Nat.cast_ofNat]


/-- G285: original finite input supplies all numerical finishing widths. -/
theorem gaussian_parameter_assembly_charge (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    (generalFloorParameterAssemblyFiniteRun d t input).assemblyCharge ≤ (2 : ℕ) ^ 100 * 2 ^ k * (k + s + v + 16) ^ 6 := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  let W := 65536 * (128 * A) ^ 3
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
  dsimp only
  rw [assembly_control_reference_charge, gaussian_optimized_resource_third_eq]
  change (gaussianAssemblySplitArray P.half (s + 2) P.last third.values).assemblyCharge ≤ _
  simp only [gaussianAssemblySplitArray, Vector.getElem_map]
  calc
    _ ≤ ∑ _j : Fin (2 ^ k), (2 : ℕ) ^ 100 * A ^ 6 := Finset.sum_le_sum (fun j _ => point j)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- G286: same full-circle output and all previous records, with paid assembly. -/
theorem gaussian_parameter_assembly_finite_certificate : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorParameterAssemblyFiniteRun d t input
  let old := r.previous.previous.previous
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput old.previous.previous.previous.previous.previous.output))
  r.previous = generalFloorParameterReductionFiniteRun d t input ∧
  r.previous.previous = generalFloorParameterPiFiniteRun d t input ∧
  r.previous.previous.previous = generalFloorParameterExpFiniteRun d t input ∧
  gaussianParameterExpErase old = generalFloorParameterScanFiniteRun d t input ∧
  old.parameterCharge = (gaussianParameterScan d t).charge ∧
  old.previous.previous.previous.previous.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  old.previous.previous.previous.previous.previous.sourceCharge + old.previous.previous.previous.previous.previous.fftCharge +
    old.previous.previous.previous.previous.previous.pointCharge + old.previous.previous.previous.previous.previous.outputCharge +
    old.previous.previous.previous.previous.controlCharge + old.previous.previous.previous.logCharge + old.previous.previous.splitCharge +
    old.previous.extraCharge + old.parameterCharge + r.previous.previous.piCharge + r.previous.reductionCharge + r.assemblyCharge ≤
      (2 : ℕ) ^ 112 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) := by
  intro d t input hd hP
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let B := (gaussianArrayPayload input) ^ 2 + 2 ^ k * A ^ 7
  let r := generalFloorParameterAssemblyFiniteRun d t input
  have heq := gaussian_parameter_assembly_previous d t input
  have h := gaussian_parameter_reduction_finite_certificate d t input hd hP
  rw [← heq] at h
  rcases h with ⟨hred, hprev, hparam, hplan, hout, hdeg, hcircle, hfee⟩
  dsimp only
  refine ⟨heq, hred, hprev, hparam, hplan, hout, hdeg, hcircle, ?_⟩
  have hp := gaussian_parameter_assembly_charge d t input hd hP
  change r.assemblyCharge ≤ (2 : ℕ) ^ 100 * 2 ^ k * A ^ 6 at hp
  have hA : 1 ≤ A := by dsimp only [A]; omega
  have h57 : A ^ 6 ≤ A ^ 7 := pow_le_pow_right₀ hA (by decide)
  have hNB : 2 ^ k * A ^ 6 ≤ B :=
    (Nat.mul_le_mul_left (2 ^ k) h57).trans (Nat.le_add_left _ _)
  have hpB : r.assemblyCharge ≤ (2 : ℕ) ^ 100 * B := by
    calc
      _ ≤ (2 : ℕ) ^ 100 * 2 ^ k * A ^ 6 := hp
      _ = (2 : ℕ) ^ 100 * (2 ^ k * A ^ 6) := by ring
      _ ≤ (2 : ℕ) ^ 100 * B := Nat.mul_le_mul_left _ hNB
  change _ ≤ (2 : ℕ) ^ 111 * B at hfee
  change _ ≤ (2 : ℕ) ^ 112 * B
  calc
    _ ≤ (2 : ℕ) ^ 111 * B + (2 : ℕ) ^ 100 * B := Nat.add_le_add hfee hpB
    _ = ((2 : ℕ) ^ 111 + (2 : ℕ) ^ 100) * B := by ring
    _ ≤ (2 : ℕ) ^ 112 * B := Nat.mul_le_mul_right B (by norm_num)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
