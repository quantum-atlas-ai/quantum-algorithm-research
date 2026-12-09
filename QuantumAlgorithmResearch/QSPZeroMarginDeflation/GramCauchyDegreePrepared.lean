import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyDegreePlan
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyDegreeGridScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSetupLive
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOuterSetupLifetime
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! The charged parameter record drives one full prepared execution. Structural
projection preserves all prior fields; erasure preserves the entire binary
kernel, not just a polynomial whose values happen to be close. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped Matrix.Norms.L2Operator

private def parameterValue (k s v : ℕ) : GaussianParameterValues :=
  let P := gaussianOptimizedPrecisions k s v
  ⟨s, k, v, P.first, P.log, P.half, P.last, P.last + k⟩

private def liveStages (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    GaussianFFTControlStages d p.k :=
  let r := generalFloorPreparedSetupLiveRun d p source
  r.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages

private theorem stored_table (b k : ℕ) :
    (gaussianScanFFTStorage b k).previous.previous = gaussianFFTDirectStorage b k := by
  rw [gaussian_scan_fft_storage_previous, gaussian_pi_fft_storage_previous]
private theorem counted_table (b k : ℕ) :
    (gaussianCountedDirectTable b k).table = gaussianDirectTwiddles b k :=
  (gaussian_counted_direct_table_correct b k).1
private theorem split_samples (a B b : ℕ) {m : ℕ} (xs : Vector GaussianDyadicScalar m) :
    (gaussianControlledSplitArray a B b xs).previous.previous.previous.previous.previous.values =
      xs.map (fun x => (gaussianOptimizedSplitCore a x B b).value) := by
  rw [gaussian_controlled_split_array_previous, gaussian_assembly_split_array_previous,
    gaussian_reduction_split_array_previous, gaussian_pi_split_array_previous,
    gaussian_extended_split_array_previous, gaussian_loop_scan_split_array_values]
private theorem prepared_kernel (d k s v : ℕ) (input : GaussianDyadicArray d) :
    (gaussianFFTControlErase (liveStages d (parameterValue k s v)
      (gaussianBinarySourceArray d (parameterValue k s v).first input).values)).kernel =
      (generalFloorOptimizedSourceKernelRun d k s v input).kernel := by
  dsimp only [liveStages]
  rw [gaussian_prepared_setup_live_previous]
  dsimp only [generalFloorPreparedFFTPrimitiveRun, parameterValue,
    GaussianParameterValues.precisions, generalFloorOptimizedSourceKernelRun, gaussianFFTControlErase]
  simp only [stored_table, gaussian_boundary_pad_values, gaussian_binary_source_array_value,
    gaussian_scan_log_array_values, split_samples,
    gaussian_fft_primitive_previous, gaussian_fft_primitive_positive_previous,
    gaussian_fft_lifetime_previous, gaussian_fft_lifetime_positive_previous,
    Vector.getElem_ofFn, Vector.getElem_map, Vector.map_map, Function.comp_def,
    gaussianScanIntToNat, gaussian_fft_control_positive_value, gaussian_fft_control_value,
    (gaussian_fft_direct_storage_correct _ _).2, counted_table,
    gaussian_binary_defect_core_value, gaussian_binary_half_value, gaussianBinaryDefectSetup]

private theorem paid_source_eq (d t : ℕ) (input : GaussianDyadicArray d) :
    (gramCauchyDegreePreparedRun d t input).2.1 = (gramCauchyDegreeSourceRun d t input).source := by
  change gaussianBinarySourceArray d (gramCauchyDegreePlan d t).value.first input = _
  rw [(gram_cauchy_degree_plan_values d t).2.1]
  rfl

private theorem paid_kernel_heq (d t : ℕ) (input : GaussianDyadicArray d) :
    HEq (gaussianFFTControlErase (gramCauchyDegreePreparedStages d t input)).kernel
      (gramCauchyDegreeSourceRun d t input).kernel := by
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  change HEq (gaussianFFTControlErase (liveStages d (gramCauchyDegreePlan d t).value
    (gaussianBinarySourceArray d (gramCauchyDegreePlan d t).value.first input).values)).kernel _
  rw [(gram_cauchy_degree_plan_values d t).2.1]
  change HEq (gaussianFFTControlErase (liveStages d (parameterValue k s v)
    (gaussianBinarySourceArray d (parameterValue k s v).first input).values)).kernel
      (generalFloorOptimizedSourceKernelRun d k s v input).kernel
  exact heq_of_eq (prepared_kernel d k s v input)

private theorem kernel_output_of_heq {d k l : ℕ}
    (x : GaussianBinaryKernelRun d k) (y : GaussianBinaryKernelRun d l)
    (hk : k = l) (h : HEq x y) : x.output = y.output := by
  subst l
  exact congrArg GaussianBinaryKernelRun.output (eq_of_heq h)

private theorem paid_output_eq (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    (gramCauchyDegreePreparedStages d t input).output =
      gramCauchyDegreeOptimizedOutput d t (gaussianArrayInput input) := by
  have hk : (gramCauchyDegreePlan d t).value.k = gramCauchyDegreeGrid d (t + 5) := by
    rw [(gram_cauchy_degree_plan_values d t).2.1]
    rfl
  have he := kernel_output_of_heq
    (gaussianFFTControlErase (gramCauchyDegreePreparedStages d t input)).kernel
    (gramCauchyDegreeSourceRun d t input).kernel hk (paid_kernel_heq d t input)
  exact he.trans (gram_cauchy_degree_grid_source_charge d t input hd hP).1

/-- R74/G433: full frozen prepared-record contract. -/
theorem gram_cauchy_degree_prepared_records :
    ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  let r := gramCauchyDegreePreparedRun d t input
  r.1.value = gramCauchyDegreePlanValues d t ∧
  r.2.1 = gaussianBinarySourceArray d r.1.value.first input ∧
  r.2.2.previous = generalFloorPreparedFFTPrimitiveRun d r.1.value r.2.1.values ∧
  r.2.2.setupCharge = (gaussianOuterSetupScan r.1.value).charge ∧
  r.2.2.setupWords = gaussianOuterSetupWords (gaussianOuterSetupScan r.1.value).value ∧
  r.2.2.fftSetupWordPeak = r.2.2.previous.fftWordPeak + r.2.2.setupWords := by
  intro d t input
  refine ⟨(gram_cauchy_degree_plan_values d t).2.1, rfl, ?_, rfl, rfl, rfl⟩
  exact gaussian_prepared_setup_live_previous d _ _

/-- R74/G434: full frozen prepared-record contract. -/
theorem gram_cauchy_degree_prepared_kernel :
    ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let r := gramCauchyDegreePreparedRun d t input
  let stages := gramCauchyDegreePreparedStages d t input
  let b := gramCauchyDegreeSourceRun d t input
  let a := stages.output
  r.2.1 = b.source ∧
  HEq (gaussianFFTControlErase stages).kernel b.kernel ∧
  a = gramCauchyDegreeOptimizedOutput d t (gaussianArrayInput input) ∧
  (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 →
    circleResidual (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input)))
      (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input)))
      (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
      circleCompletion (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input)))
        (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  (∀ i : Fin (d + 1), (a.realNumerator i).natAbs.size ≤ a.precision + 2 ∧
    (a.imagNumerator i).natAbs.size ≤ a.precision + 2) := by
  intro d t input hd hP
  have hout := paid_output_eq d t input hd hP
  have hc := gram_cauchy_degree_grid_optimized d t (gaussianArrayInput input) hd hP
  rw [← hout] at hc
  exact ⟨paid_source_eq d t input, paid_kernel_heq d t input, hout, hc.1, hc.2.1, hc.2.2⟩

/-- R74/G435: full frozen prepared-record contract. -/
theorem gram_cauchy_degree_prepared_setup_bounds :
    ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let r := gramCauchyDegreePreparedRun d t input
  r.2.2.setupCharge ≤ (2 : ℕ) ^ 20 * A ∧
  r.2.2.setupWords ≤ 1024 * A ∧
  (gaussianOuterSetupLifetime r.1.value).previous.charge = r.2.2.setupCharge ∧
  (gaussianOuterSetupLifetime r.1.value).peak ≤ (2 : ℕ) ^ 16 * A := by
  intro d t input
  dsimp only
  refine ⟨?_, ?_, rfl, ?_⟩
  · change (gaussianOuterSetupScan (gramCauchyDegreePlan d t).value).charge ≤ _
    have hfee := gaussian_outer_setup_scan_charge (gramCauchyDegreePlan d t).value
    rw [(gram_cauchy_degree_plan_values d t).2.1] at hfee ⊢
    have hp := gaussian_optimized_precision_envelope (gramCauchyDegreeGrid d (t + 5))
      (t + 5) (t + 5 + (d + 1).size + 2)
    apply hfee.trans
    dsimp only [gramCauchyDegreePlanValues] at hp ⊢
    norm_num
    omega
  · change gaussianOuterSetupWords (gaussianOuterSetupScan (gramCauchyDegreePlan d t).value).value ≤ _
    rw [(gram_cauchy_degree_plan_values d t).2.1]
    have hw := gaussian_outer_setup_words_bound (gramCauchyDegreePlanValues d t)
    have hp := gaussian_optimized_precision_envelope (gramCauchyDegreeGrid d (t + 5))
      (t + 5) (t + 5 + (d + 1).size + 2)
    apply hw.trans
    dsimp only [gramCauchyDegreePlanValues] at hp ⊢
    omega
  · change (gaussianOuterSetupLifetime (gramCauchyDegreePlan d t).value).peak ≤ _
    have hpeak := gaussian_outer_setup_lifetime_peak_bound (gramCauchyDegreePlan d t).value
    rw [(gram_cauchy_degree_plan_values d t).2.1] at hpeak ⊢
    have hp := gaussian_optimized_precision_envelope (gramCauchyDegreeGrid d (t + 5))
      (t + 5) (t + 5 + (d + 1).size + 2)
    apply hpeak.trans
    dsimp only [gramCauchyDegreePlanValues] at hp ⊢
    norm_num
    omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
