import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicSourceMemoryModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeRetainedScansModel
set_option backward.isDefEq.respectTransparency false
/-! A no-reclamation SOURCE frontend for the current paid degree-grid execution.
Only SOURCE has this arena interpretation. The inherited seventeen scan
receipts are legacy charges, not the memory interpreter's diagnostic scanCharge
or all machine time. Later stages have no new no-reclamation peak claim. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

/-- The entire original retained-scan result and the actual SOURCE trace sizes. -/
structure DegreeSourceArenaView (α : Type) where
  previous : α
  sourceInitialBits : ℕ
  sourceAllocatedBits : ℕ
  sourcePeakBits : ℕ

/-- One root paid plan, one memory SOURCE, one root prepared exp-stage, then
actual extraction and sealing. Every grouped receipt comes from those children;
no reference producer is executed to populate any returned field. -/
def degreeSourceArenaRun (d t : ℕ) (input : GaussianDyadicArray d) :=
  let plan := gramCauchyDegreePlan d t
  let source := gaussianMemorySourceArray d plan.value.first input
  let run := generalFloorPreparedExpStageRun d plan.value source.erasure.values
  let r := (plan, source.erasure, run)
  let view := run.previous.previous.previous.previous
  let stages := view.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
  let out := gaussianBinaryExtract d plan.value.k plan.value.exponent stages.fourth.binary.run.values
  let sealed := gaussianBoundarySeal out.output
  let previous := (r, out, sealed)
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
  let ledger := (⟨previous, selected, pointControl, logs, splitExp, algebra, tables,
    selected + pointControl + logs + splitExp + algebra + tables⟩ : DegreeRetainedScanView _)

  let initial := gaussianSourceArrayInputBits d plan.value.first input
  (⟨ledger, initial, gaussianDivisionAllocated source.allocations,
    gaussianDivisionArenaPeak initial source.allocations⟩ : DegreeSourceArenaView _)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
