import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableExpLifetimePipelineModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeRetainedScansModel
set_option backward.isDefEq.respectTransparency false
/-! One live-table execution supplies the same seventeen scan counters.
No old producer supplies data, and observer evaluation is not silently charged. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure TableExpRetainedView (α : Type) where
  previous : GaussianExpScalarExtension α
  ledger : DegreeRetainedScanView α
  entries : List ℕ

def tableExpRetainedRun (d t : ℕ) (input : GaussianDyadicArray d) :=
  let execution := gramCauchyDegreeTableExpRun d t input
  let previous := execution.previous
  let prep := previous.1
  let setup := prep.2.2.previous.previous.previous.previous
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
  let selected := prep.1.charge + prep.2.1.charge + setup.setupCharge +
    (gaussianFFTControlErase stages).kernel.fftCharge + previous.2.1.charge + previous.2.2.charge
  let pointControl := stages.pointCharge + gaussianFFTControlStageCharge stages + boundary.boundaryCharge
  let logs := log.logCharge
  let splitExp := split.splitCharge + exp.extraCharge
  let algebra := pi.piCharge + reduction.reductionCharge + assembly.assemblyCharge + control.setupCharge
  let tables := table.tableCharge
  let ledger : DegreeRetainedScanView _ := ⟨previous, selected, pointControl, logs, splitExp, algebra, tables,
    selected + pointControl + logs + splitExp + algebra + tables⟩
  let entries := [prep.1.charge, prep.2.1.charge, setup.setupCharge,
    (gaussianFFTControlErase stages).kernel.fftCharge, previous.2.1.charge, previous.2.2.charge,
    stages.pointCharge, gaussianFFTControlStageCharge stages, boundary.boundaryCharge,
    logs, split.splitCharge, exp.extraCharge, pi.piCharge, reduction.reductionCharge,
    assembly.assemblyCharge, control.setupCharge, tables]
  (⟨execution, ledger, entries⟩ : TableExpRetainedView _)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
