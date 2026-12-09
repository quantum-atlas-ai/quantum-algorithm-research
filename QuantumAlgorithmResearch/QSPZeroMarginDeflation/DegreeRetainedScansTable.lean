import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeRetainedScansRecords
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicTableScanPipeline
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

private abbrev tableParameters (k s v : ℕ) : GaussianParameterValues :=
  let P := gaussianOptimizedPrecisions k s v
  ⟨s, k, v, P.first, P.log, P.half, P.last, P.last + k⟩

private theorem generic_table_charge (d k s v : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorPreparedTableScanRun d (tableParameters k s v)
      (gaussianBinarySourceArray d (tableParameters k s v).first input).values).tableCharge ≤
        (2 : ℕ) ^ 90 * 2 ^ k * (k + s + v + 16) ^ 5 := by
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  have he := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * A ∧ P.log ≤ 32 * A ∧ P.half ≤ 32 * A ∧ P.last ≤ 32 * A at he
  have one (b : ℕ) (hb : b ≤ 32 * A) :
      (gaussianScanFFTStorage b k).tableCharge ≤ (2 : ℕ) ^ 87 * 2 ^ k * A ^ 5 := by
    have harg : b + k + 88 ≤ 128 * A := by dsimp only [A] at hb ⊢; omega
    calc
      _ ≤ (2 : ℕ) ^ 52 * 2 ^ k * (b + k + 88) ^ 5 := (gaussian_scan_fft_storage_certificate b k).2
      _ ≤ (2 : ℕ) ^ 52 * 2 ^ k * (128 * A) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg 5)
      _ = _ := by ring
  have h1 := one P.first he.1
  have h2 := one P.log he.2.1
  have h3 := one P.half he.2.2.1
  have h4 := one P.last he.2.2.2
  dsimp only [generalFloorPreparedTableScanRun, tableParameters, GaussianParameterValues.precisions]
  change (gaussianScanFFTStorage P.first k).tableCharge + (gaussianScanFFTStorage P.log k).tableCharge +
    (gaussianScanFFTStorage P.half k).tableCharge + (gaussianScanFFTStorage P.last k).tableCharge ≤
    (2 : ℕ) ^ 90 * 2 ^ k * A ^ 5
  norm_num at h1 h2 h3 h4 ⊢
  nlinarith only [h1, h2, h3, h4, Nat.zero_le (2 ^ k * A ^ 5)]

private def retainedTableFee (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) : ℕ :=
  (generalFloorPreparedExpStageRun d p source).previous.previous.previous.previous.previous.previous.previous.previous.previous.tableCharge

private theorem retained_table_fee_fields (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    retainedTableFee d p source = (generalFloorPreparedTableScanRun d p source).tableCharge := by
  dsimp only [retainedTableFee]
  simp only [degree_exp_prepared_setup, gaussian_prepared_setup_live_previous,
    gaussian_prepared_fft_primitive_previous, gaussian_prepared_fft_context_previous,
    gaussian_prepared_fft_lifetime_previous, gaussian_prepared_boundary_previous]

/-- R77/G452: full frozen actual materialized-table fee. -/
theorem degree_retained_table_charge :
    ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let w := degreeRetainedScanRun d t input
  w.tableCharge ≤ (2 : ℕ) ^ 90 * 2 ^ k * (k + s + v + 16) ^ 5 := by
  intro d t input
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  change retainedTableFee d (gramCauchyDegreePlan d t).value
    (gaussianBinarySourceArray d (gramCauchyDegreePlan d t).value.first input).values ≤ _
  rw [retained_table_fee_fields, (gram_cauchy_degree_plan_values d t).2.1]
  exact generic_table_charge d k s v input

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
