import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeExpStageModel
set_option backward.isDefEq.respectTransparency false
/-! The listed seventeen retained scan counters at the paid degree grid.
This is not host time, all observer-evaluation fees, or a global memory model.
The whole actual live-exp/extract/seal execution is kept, never re-produced. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure DegreeRetainedScanView (α : Type) where
  previous : α
  selectedCharge : ℕ
  pointControlCharge : ℕ
  logCharge : ℕ
  splitExpCharge : ℕ
  algebraCharge : ℕ
  tableCharge : ℕ
  retainedCharge : ℕ

/-- One actual materialized-output run and its existing declared scan ledger.
Grouping and evaluation of these proof-side measurements is not itself charged
in this sum. Other control/address/allocator/observer scopes remain separate. -/
def degreeRetainedScanRun (d t : ℕ) (input : GaussianDyadicArray d) :=
  let previous := gramCauchyDegreeExpOutputRun d t input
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
  (⟨previous, selected, pointControl, logs, splitExp, algebra, tables,
    selected + pointControl + logs + splitExp + algebra + tables⟩ : DegreeRetainedScanView _)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
