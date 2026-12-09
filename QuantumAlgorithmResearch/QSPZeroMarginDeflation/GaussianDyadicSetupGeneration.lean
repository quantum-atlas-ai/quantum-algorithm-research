import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSetupGenerationModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOuterSetupLifetime
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicLogStageCertificate
set_option backward.isDefEq.respectTransparency false
/-! Actual generation supplies the old path; numerical generation phases are covered. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem gaussian_prepared_setup_generation_previous (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedSetupGenerationRun d p source).previous = generalFloorPreparedLogStageRun d p source := by
  rfl

theorem gaussian_parameter_setup_generation_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorParameterSetupGenerationRun d t input).previous = generalFloorParameterLogStageRun d t input := by
  dsimp only [generalFloorParameterSetupGenerationRun, generalFloorParameterLogStageRun]
  rw [gaussian_prepared_setup_generation_previous]

/-- G382: complete old records, including every fee and all six older windows. -/
theorem gaussian_setup_generation_records :
    (∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)),
      (generalFloorPreparedSetupGenerationRun d p source).previous = generalFloorPreparedLogStageRun d p source) ∧
    (∀ (d t : ℕ) (input : GaussianDyadicArray d),
      (generalFloorParameterSetupGenerationRun d t input).previous = generalFloorParameterLogStageRun d t input) :=
  ⟨gaussian_prepared_setup_generation_previous, gaussian_parameter_setup_generation_previous⟩

/-- G383: exact finite execution fields; no second setup producer. -/
theorem gaussian_setup_generation_fields (d t : ℕ) (input : GaussianDyadicArray d) :
    let p := (gaussianParameterScan d t).value
    let source := gaussianBinarySourceArray d p.first input
    let r := generalFloorParameterSetupGenerationRun d t input
    r.setupGenerationPeak = (gaussianOuterSetupLifetime p).peak ∧
    r.setupWindowPeak = input.precision.size + gaussianVectorFootprint input.coefficients +
      (gaussianVectorFootprint source.values + r.setupGenerationPeak) ∧
    r.selectedWordPeak = max r.previous.selectedWordPeak r.setupWindowPeak := ⟨rfl, rfl, rfl⟩

/-- G385: every actually declared generation phase and the old windows are covered. -/
theorem gaussian_setup_generation_coverage (d t : ℕ) (input : GaussianDyadicArray d) :
    let p := (gaussianParameterScan d t).value
    let source := gaussianBinarySourceArray d p.first input
    let raw := input.precision.size + gaussianVectorFootprint input.coefficients
    let r := generalFloorParameterSetupGenerationRun d t input
    max r.previous.selectedWordPeak r.setupGenerationPeak ≤ r.selectedWordPeak ∧
    (∀ phase ∈ (gaussianOuterSetupLifetime p).stages,
      raw + (gaussianVectorFootprint source.values + phase) ≤ r.selectedWordPeak) := by
  let r := generalFloorParameterSetupGenerationRun d t input
  have hf := gaussian_setup_generation_fields d t input
  have hwindow : r.setupWindowPeak ≤ r.selectedWordPeak := by
    rw [hf.2.2]; exact le_max_right _ _
  have hold : r.previous.selectedWordPeak ≤ r.selectedWordPeak := by
    rw [hf.2.2]; exact le_max_left _ _
  have hgen : r.setupGenerationPeak ≤ r.setupWindowPeak := by
    calc
      _ ≤ input.precision.size + gaussianVectorFootprint input.coefficients +
          (gaussianVectorFootprint (gaussianBinarySourceArray d (gaussianParameterScan d t).value.first input).values + r.setupGenerationPeak) := by omega
      _ = r.setupWindowPeak := hf.2.1.symm
  refine ⟨max_le hold (hgen.trans hwindow), ?_⟩
  intro phase hphase
  have hp := (gaussian_outer_setup_lifetime_coverage (gaussianParameterScan d t).value).2.2 phase hphase
  rw [← hf.1] at hp
  apply le_trans ?_ hwindow
  rw [hf.2.1]
  exact Nat.add_le_add_left (Nat.add_le_add_left hp _) _

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
