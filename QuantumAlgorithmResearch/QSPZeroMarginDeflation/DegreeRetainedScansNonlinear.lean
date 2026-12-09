import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeRetainedScansRecords
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitScanPipeline
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExtendedExpPipeline
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private abbrev nonlinearParameters (k s v : ℕ) : GaussianParameterValues :=
  let P := gaussianOptimizedPrecisions k s v
  ⟨s, k, v, P.first, P.log, P.half, P.last, P.last + k⟩

private def retainedSplitExpFee (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) : ℕ :=
  let setup := (generalFloorPreparedExpStageRun d p source).previous.previous.previous.previous
  let exp := setup.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous
  exp.previous.splitCharge + exp.extraCharge

private theorem retained_split_exp_fee_fields (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    retainedSplitExpFee d p source =
      (generalFloorPreparedParameterExpRun d p source).previous.splitCharge +
        (generalFloorPreparedParameterExpRun d p source).extraCharge := by
  dsimp only [retainedSplitExpFee]
  simp only [degree_exp_prepared_setup, gaussian_prepared_setup_live_previous,
    gaussian_prepared_fft_primitive_previous, gaussian_prepared_fft_context_previous,
    gaussian_prepared_fft_lifetime_previous, gaussian_prepared_boundary_previous,
    gaussian_prepared_table_scan_previous, gaussian_prepared_controlled_split_previous,
    gaussian_prepared_assembly_previous, gaussian_prepared_reduction_previous,
    gaussian_prepared_pi_previous]

private theorem parameter_exp_reference (d k s v : ℕ)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    generalFloorPreparedParameterExpRun d (nonlinearParameters k s v) source =
      generalFloorPreparedExtendedExpRun d k s v source := rfl

private theorem generic_split_exp_sum (d k s v : ℕ) (input : GaussianDyadicArray d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let p := nonlinearParameters k s v
    let source := (gaussianBinarySourceArray d p.first input).values
    (generalFloorPreparedParameterExpRun d p source).previous.splitCharge +
      (generalFloorPreparedParameterExpRun d p source).extraCharge ≤
        (2 : ℕ) ^ 108 * 2 ^ k * (k + s + v + 16) ^ 7 := by
  have h1 := gaussian_split_control_stage_charge d k s v input hfit hP
  have h2 := gaussian_extended_exp_stage_charge d k s v input hfit hP
  dsimp only
  rw [parameter_exp_reference, gaussian_prepared_extended_exp_previous]
  calc
    _ ≤ (2 : ℕ) ^ 102 * 2 ^ k * (k + s + v + 16) ^ 7 +
      (2 : ℕ) ^ 107 * 2 ^ k * (k + s + v + 16) ^ 7 := Nat.add_le_add h1 h2
    _ = ((2 : ℕ) ^ 102 + (2 : ℕ) ^ 107) * (2 ^ k * (k + s + v + 16) ^ 7) := by ring
    _ ≤ (2 : ℕ) ^ 108 * (2 ^ k * (k + s + v + 16) ^ 7) :=
      Nat.mul_le_mul_right _ (by norm_num)
    _ = _ := by ring

/-- R77/G450: full frozen actual split and complete-exp additional scan fee. -/
theorem degree_retained_split_exp_charge :
    ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let w := degreeRetainedScanRun d t input
  w.splitExpCharge ≤ (2 : ℕ) ^ 108 * 2 ^ k * (k + s + v + 16) ^ 7 := by
  intro d t input _hd hP
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  change retainedSplitExpFee d (gramCauchyDegreePlan d t).value
    (gaussianBinarySourceArray d (gramCauchyDegreePlan d t).value.first input).values ≤ _
  rw [retained_split_exp_fee_fields, (gram_cauchy_degree_plan_values d t).2.1]
  exact generic_split_exp_sum d k s v input (degree_retained_scan_fit d t) hP

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
