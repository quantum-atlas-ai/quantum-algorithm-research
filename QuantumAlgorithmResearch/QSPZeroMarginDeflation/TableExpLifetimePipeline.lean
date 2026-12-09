import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableExpLifetimePipelineModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableExpLifetimeBounds
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeExpStageScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeExpStagePeak
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyDegreeFFTWindowResult
set_option backward.isDefEq.respectTransparency false
/-! The four new tables genuinely drive the FFTs; complete old records survive. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem table_exp_prepared_previous (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedTableExpRun d p source).previous = generalFloorPreparedExpStageRun d p source := by
  dsimp only [generalFloorPreparedTableExpRun, generalFloorPreparedExpStageRun]
  simp only [table_exp_storage_previous]

theorem table_exp_output_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (gramCauchyDegreeTableExpRun d t input).previous = gramCauchyDegreeExpOutputRun d t input := by
  dsimp only [gramCauchyDegreeTableExpRun, gramCauchyDegreeExpOutputRun, gramCauchyDegreeExpPreparedRun]
  rw [table_exp_prepared_previous]

theorem table_exp_degree_fee (d t : ℕ) (input : GaussianDyadicArray d) :
    gramCauchyDegreeTableExpSelectedCharge d t input = gramCauchyDegreeExpSelectedCharge d t input := by
  dsimp only [gramCauchyDegreeTableExpSelectedCharge, gramCauchyDegreeExpSelectedCharge]
  rw [table_exp_output_previous]

/-- G458: all old output, charge and window fields are from this one run. -/
theorem table_exp_pipeline_records :
    (∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)),
      (generalFloorPreparedTableExpRun d p source).previous = generalFloorPreparedExpStageRun d p source) ∧
    (∀ (d t : ℕ) (input : GaussianDyadicArray d),
      (gramCauchyDegreeTableExpRun d t input).previous = gramCauchyDegreeExpOutputRun d t input ∧
      gramCauchyDegreeTableExpSelectedCharge d t input = gramCauchyDegreeExpSelectedCharge d t input) :=
  ⟨table_exp_prepared_previous, fun d t input => ⟨table_exp_output_previous d t input, table_exp_degree_fee d t input⟩⟩

theorem table_exp_degree_peak_eq (d t : ℕ) (input : GaussianDyadicArray d) :
    let p := (gramCauchyDegreePlan d t).value
    (gramCauchyDegreeTableExpRun d t input).expScalarPeak =
      max (gaussianTableExpStorage p.first p.k).expScalarPeak
        (max (gaussianTableExpStorage p.log p.k).expScalarPeak
          (max (gaussianTableExpStorage p.half p.k).expScalarPeak (gaussianTableExpStorage p.last p.k).expScalarPeak)) := rfl

theorem table_exp_degree_peak (d t : ℕ) (input : GaussianDyadicArray d) :
    let s := t + 5
    let k := gramCauchyDegreeGrid d s
    let v := s + (d + 1).size + 2
    (gramCauchyDegreeTableExpRun d t input).expScalarPeak ≤ (2 : ℕ) ^ 72 * (k + s + v + 16) ^ 4 := by
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  have hA : 16 ≤ A := by dsimp only [A]; omega
  have hk : k ≤ A := by dsimp only [A]; omega
  have single (b : ℕ) (hb : b ≤ 32 * A) :
      (gaussianTableExpStorage b k).expScalarPeak ≤ (2 : ℕ) ^ 72 * A ^ 4 := by
    calc
      _ ≤ (2 : ℕ) ^ 44 * (b + k + 88) ^ 4 := table_exp_storage_peak b k
      _ ≤ (2 : ℕ) ^ 44 * (128 * A) ^ 4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
      _ = _ := by norm_num; ring
  have hp := gaussian_optimized_precision_envelope k s v
  rw [table_exp_degree_peak_eq, (gram_cauchy_degree_plan_values d t).2.1]
  change max (gaussianTableExpStorage (gaussianOptimizedPrecisions k s v).first k).expScalarPeak
    (max (gaussianTableExpStorage (gaussianOptimizedPrecisions k s v).log k).expScalarPeak
      (max (gaussianTableExpStorage (gaussianOptimizedPrecisions k s v).half k).expScalarPeak
        (gaussianTableExpStorage (gaussianOptimizedPrecisions k s v).last k).expScalarPeak)) ≤ (2 : ℕ) ^ 72 * A ^ 4
  exact max_le (single _ hp.1) (max_le (single _ hp.2.1) (max_le (single _ hp.2.2.1) (single _ hp.2.2.2)))

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
