import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicLogStageModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicLogLifetimeBounds
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDefectStageCertificate
import Qatlib.Papers.LatentPQCTran26.MainResults.ActualWarmRoute
open Qatlib.Papers.LatentPQCTran26.MainResults.ActualWarmRoute
set_option backward.isDefEq.respectTransparency false
/-! Actual log-array outputs feed the later FFTs; all earlier fields survive. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem gaussian_log_array_live_previous (e b m : ℕ) (us : Vector ℕ m) :
    (gaussianLogArrayLive e b us).previous = gaussianScanLogArray e b us := by
  simp only [gaussianLogArrayLive, gaussianScanLogArray, Vector.map_map, Function.comp_def,
    Vector.getElem_map, gaussian_integer_log_live_previous]

theorem gaussian_log_array_live_peak_eq (e b m : ℕ) (us : Vector ℕ m) :
    (gaussianLogArrayLive e b us).peak = Finset.univ.sup (fun j : Fin m => (gaussianIntegerLogLive e us[j.val] b).peak) := by
  simp only [gaussianLogArrayLive, Vector.getElem_map]

/-- G377: a maximum over the actual scalar calls, including an empty array. -/
theorem gaussian_log_array_live_certificate (e b m : ℕ) (us : Vector ℕ m) :
    (gaussianLogArrayLive e b us).previous = gaussianScanLogArray e b us ∧
    (∀ T W : ℕ, (∀ j : Fin m, gaussianLogTerms e us[j.val] (b + 2) ≤ T ∧ GaussianLogWorkBounded e us[j.val] b W) →
      (gaussianLogArrayLive e b us).peak ≤ 16 * (T + 1) * (W + 16) + 32768 * (W + 16) ^ 2) := by
  refine ⟨gaussian_log_array_live_previous e b m us, ?_⟩
  intro T W hw
  rw [gaussian_log_array_live_peak_eq]
  apply Finset.sup_le
  intro j _
  apply (gaussian_integer_log_live_peak e us[j.val] b W (hw j).2).trans
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hw j).1 1))) _

theorem gaussian_prepared_log_stage_previous (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedLogStageRun d p source).previous = generalFloorPreparedDefectStageRun d p source := by
  dsimp only [generalFloorPreparedLogStageRun, generalFloorPreparedDefectStageRun]
  rw [gaussian_log_array_live_previous]

theorem gaussian_parameter_log_stage_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorParameterLogStageRun d t input).previous = generalFloorParameterDefectStageRun d t input := by
  dsimp only [generalFloorParameterLogStageRun, generalFloorParameterDefectStageRun]
  rw [gaussian_prepared_log_stage_previous]

/-- G378: same full numerical records, fees, and all earlier window peaks. -/
theorem gaussian_log_stage_records :
    (∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)),
      (generalFloorPreparedLogStageRun d p source).previous = generalFloorPreparedDefectStageRun d p source) ∧
    (∀ (d t : ℕ) (input : GaussianDyadicArray d),
      (generalFloorParameterLogStageRun d t input).previous = generalFloorParameterDefectStageRun d t input) :=
  ⟨gaussian_prepared_log_stage_previous, gaussian_parameter_log_stage_previous⟩

private theorem log_window_envelope (raw words tables source pad first defects naturals logs
    second bins third samples p1 p2 p3 p4 primitive dp lp : ℕ) :
    let ctx := gaussianFFTContextPeak tables source pad first defects naturals logs second bins third samples p1 p2 p3 p4
    let base := (raw + ctx) + primitive + words
    let dw := raw + (words + tables + source + pad + first + defects + dp)
    let prior := max base dw
    let lw := raw + (words + tables + source + pad + first + defects + 2 * naturals + logs + lp)
    max prior lp ≤ max prior lw ∧ max prior lw ≤ prior + lp := by
  dsimp only [gaussianFFTContextPeak]
  omega

private theorem log_window_prepared_envelope (words tables source pad first defects naturals logs
    second bins third samples p1 p2 p3 p4 primitive dp lp : ℕ) :
    let ctx := gaussianFFTContextPeak tables source pad first defects naturals logs second bins third samples p1 p2 p3 p4
    let base := ctx + primitive + words
    let dw := words + tables + source + pad + first + defects + dp
    let prior := max base dw
    let lw := words + tables + source + pad + first + defects + 2 * naturals + logs + lp
    max prior lp ≤ max prior lw ∧ max prior lw ≤ prior + lp := by
  simpa only [Nat.zero_add] using log_window_envelope 0 words tables source pad first defects naturals logs
    second bins third samples p1 p2 p3 p4 primitive dp lp

theorem gaussian_prepared_log_stage_envelope (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    let r := generalFloorPreparedLogStageRun d p source
    max r.previous.selectedWordPeak r.logScalarPeak ≤ r.selectedWordPeak ∧
    r.selectedWordPeak ≤ r.previous.selectedWordPeak + r.logScalarPeak := by
  dsimp only [generalFloorPreparedLogStageRun]
  exact log_window_prepared_envelope _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem gaussian_parameter_log_stage_envelope (d t : ℕ) (input : GaussianDyadicArray d) :
    let r := generalFloorParameterLogStageRun d t input
    max r.previous.selectedWordPeak r.logScalarPeak ≤ r.selectedWordPeak ∧
    r.selectedWordPeak ≤ r.previous.selectedWordPeak + r.logScalarPeak := by
  dsimp only [generalFloorParameterLogStageRun, generalFloorPreparedLogStageRun]
  exact log_window_envelope _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- G379: the added window is covered by the actual second FFT context plus scalar scratch. -/
theorem gaussian_log_stage_envelopes :
    (∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)),
      let r := generalFloorPreparedLogStageRun d p source
      max r.previous.selectedWordPeak r.logScalarPeak ≤ r.selectedWordPeak ∧
      r.selectedWordPeak ≤ r.previous.selectedWordPeak + r.logScalarPeak) ∧
    (∀ (d t : ℕ) (input : GaussianDyadicArray d),
      let r := generalFloorParameterLogStageRun d t input
      max r.previous.selectedWordPeak r.logScalarPeak ≤ r.selectedWordPeak ∧
      r.selectedWordPeak ≤ r.previous.selectedWordPeak + r.logScalarPeak) :=
  ⟨gaussian_prepared_log_stage_envelope, gaussian_parameter_log_stage_envelope⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
