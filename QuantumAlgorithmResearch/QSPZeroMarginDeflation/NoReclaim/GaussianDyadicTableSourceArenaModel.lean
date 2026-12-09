import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicDegreeSourceArenaModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableGenerationLifetimePipelineModel
set_option backward.isDefEq.respectTransparency false
/-! One actual no-reclamation SOURCE feeds the current root table-generation
consumer. All returned table-generation, exp and FFT windows and all seventeen
legacy scan entries are preserved. Only SOURCE has arena semantics; these
separate windows give no simultaneous-lifetime or total-space bound. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

/-- One root paid plan, one memory SOURCE, one prepared table-generation run,
then actual fourth-FFT extraction, sealing and this execution's full ledger.
No reference producer is executed to fill any returned field. -/
def tableSourceArenaRun (d t : ℕ) (input : GaussianDyadicArray d) :=
  let plan := gramCauchyDegreePlan d t
  let source := gaussianMemorySourceArray d plan.value.first input
  let generation := generalFloorPreparedTableGenerationRun d plan.value source.erasure.values
  let r := (plan, source.erasure, generation.previous.previous)
  let view := r.2.2.previous.previous.previous.previous
  let stages := view.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
  let out := gaussianBinaryExtract d r.1.value.k r.1.value.exponent stages.fourth.binary.run.values
  let sealed := gaussianBoundarySeal out.output
  let old := GaussianExpScalarExtension.mk (r, out, sealed) generation.previous.expScalarPeak
  let actual := GaussianPrimitiveLiveRun.mk old (input.precision.size + gaussianVectorFootprint input.coefficients + generation.peak)
  let execution := actual.previous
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
  let retained := GaussianPrimitiveLiveRun.mk (⟨execution, ledger, entries⟩ : TableExpRetainedView _) actual.peak
  let initial := gaussianSourceArrayInputBits d plan.value.first input
  (⟨retained, initial, gaussianDivisionAllocated source.allocations,
    gaussianDivisionArenaPeak initial source.allocations⟩ : DegreeSourceArenaView _)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
