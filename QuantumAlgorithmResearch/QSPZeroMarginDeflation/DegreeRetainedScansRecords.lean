import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeRetainedScansModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeExpStageScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeExpStagePeak
set_option backward.isDefEq.respectTransparency false
/-! The retained ledger is a view of the actual materialized producer. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- The fixed degree grid fits the input, without caller-supplied resource data. -/
theorem degree_retained_scan_fit (d t : ℕ) : d + 1 ≤ 2 ^ gramCauchyDegreeGrid d (t + 5) := by
  have h := (gram_cauchy_degree_grid_size d (t + 5)).2.1
  omega

/-- R77/G448: whole producer, selected fee and all seventeen listed counters. -/
theorem degree_retained_scan_records :
    ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  let w := degreeRetainedScanRun d t input
  let r := w.previous
  let setup := r.1.2.2.previous.previous.previous.previous
  let boundary := setup.previous.previous.previous.previous
  let table := boundary.previous
  let control := table.previous
  let assembly := control.previous
  let reduction := assembly.previous
  let pi := reduction.previous
  let exp := pi.previous
  let split := exp.previous
  let log := split.previous
  let stages := log.stages
  w.previous = gramCauchyDegreeExpOutputRun d t input ∧
  w.selectedCharge = gramCauchyDegreeExpSelectedCharge d t input ∧
  w.retainedCharge = r.1.1.charge + r.1.2.1.charge + setup.setupCharge +
    (gaussianFFTControlErase stages).kernel.fftCharge + r.2.1.charge + r.2.2.charge +
    stages.pointCharge + gaussianFFTControlStageCharge stages + boundary.boundaryCharge +
    log.logCharge + split.splitCharge + exp.extraCharge + pi.piCharge +
    reduction.reductionCharge + assembly.assemblyCharge + control.setupCharge + table.tableCharge := by
  intro d t input
  refine ⟨rfl, rfl, ?_⟩
  dsimp only [degreeRetainedScanRun]
  ring

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
