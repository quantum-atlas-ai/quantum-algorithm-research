import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDefectStageModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDefectLifetime
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSetupLivePipeline
set_option backward.isDefEq.respectTransparency false
/-! Preserve the whole setup-driven path while consuming actual live defects. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem gaussian_prepared_defect_stage_previous (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedDefectStageRun d p source).previous = generalFloorPreparedSetupLiveRun d p source := by
  dsimp only [generalFloorPreparedDefectStageRun, generalFloorPreparedSetupLiveRun]
  simp only [Vector.map_map, Function.comp_def, Vector.getElem_map, gaussian_defect_live_previous]

theorem gaussian_parameter_defect_stage_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorParameterDefectStageRun d t input).previous = generalFloorParameterSetupLiveRun d t input := by
  dsimp only [generalFloorParameterDefectStageRun, generalFloorParameterSetupLiveRun]
  rw [gaussian_prepared_defect_stage_previous]

/-- G356: same numerical/scan/setup records and all the older residency fields. -/
theorem gaussian_defect_stage_records :
    (∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)),
      (generalFloorPreparedDefectStageRun d p source).previous = generalFloorPreparedSetupLiveRun d p source) ∧
    (∀ (d t : ℕ) (input : GaussianDyadicArray d),
      (generalFloorParameterDefectStageRun d t input).previous = generalFloorParameterSetupLiveRun d t input) :=
  ⟨gaussian_prepared_defect_stage_previous, gaussian_parameter_defect_stage_previous⟩

private theorem defect_context_envelope (words tables source pad first defects naturals logs
    second bins third samples p1 p2 p3 p4 primitive dp : ℕ) :
    let base := gaussianFFTContextPeak tables source pad first defects naturals logs
      second bins third samples p1 p2 p3 p4 + primitive + words
    let window := words + tables + source + pad + first + defects + dp
    max base dp ≤ max base window ∧ max base window ≤ base + dp := by
  dsimp only [gaussianFFTContextPeak]
  omega

/-- G357: the second FFT's existing context already covers the defect buffers. -/
theorem gaussian_prepared_defect_stage_envelope (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    let r := generalFloorPreparedDefectStageRun d p source
    r.selectedWordPeak = max r.previous.fftSetupWordPeak r.defectWindowPeak ∧
    max r.previous.fftSetupWordPeak r.defectPrimitivePeak ≤ r.selectedWordPeak ∧
    r.selectedWordPeak ≤ r.previous.fftSetupWordPeak + r.defectPrimitivePeak := by
  dsimp only [generalFloorPreparedDefectStageRun]
  exact ⟨rfl, defect_context_envelope _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩

private theorem defect_raw_envelope (raw base window dp : ℕ)
    (h : max base dp ≤ max base window ∧ max base window ≤ base + dp) :
    max (raw + base) dp ≤ max (raw + base) (raw + window) ∧
    max (raw + base) (raw + window) ≤ raw + base + dp := by omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
