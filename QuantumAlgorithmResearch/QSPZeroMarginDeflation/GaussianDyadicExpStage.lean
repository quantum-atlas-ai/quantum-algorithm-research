import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpStageModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpSplitLifetime
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSetupGenerationPipeline
set_option backward.isDefEq.respectTransparency false
/-! Actual live split samples preserve the complete seven-window finite run. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem gaussian_prepared_exp_stage_previous (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedExpStageRun d p source).previous = generalFloorPreparedSetupGenerationRun d p source := by
  dsimp only [generalFloorPreparedExpStageRun, generalFloorPreparedSetupGenerationRun]
  rw [gaussian_exp_live_split_array_previous]

theorem gaussian_parameter_exp_stage_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorParameterExpStageRun d t input).previous = generalFloorParameterSetupGenerationRun d t input := by
  dsimp only [generalFloorParameterExpStageRun, generalFloorParameterSetupGenerationRun]
  rw [gaussian_prepared_exp_stage_previous]

/-- G416: both complete records, without validity or internal width assumptions. -/
theorem gaussian_exp_stage_records :
    (∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)),
      (generalFloorPreparedExpStageRun d p source).previous = generalFloorPreparedSetupGenerationRun d p source) ∧
    (∀ (d t : ℕ) (input : GaussianDyadicArray d),
      (generalFloorParameterExpStageRun d t input).previous = generalFloorParameterSetupGenerationRun d t input) :=
  ⟨gaussian_prepared_exp_stage_previous, gaussian_parameter_exp_stage_previous⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
