import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicSourceMemoryModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicPlannedScanModel
set_option backward.isDefEq.respectTransparency false
/-! An actual memory-SOURCE frontend to the supplied-plan numerical body.
The three bit fields measure only SOURCE in its no-reclamation arena. Later
tables, transforms, nonlinear arrays and output extraction are outside that
space claim. Receipts and trace bookkeeping follow SourceMemory's excluded
instrumentation convention; no host storage or timing claim is made. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

structure GaussianSourceArenaRun (d : ℕ) where
  output : GaussianDyadicArray d
  sourceInitialBits : ℕ
  sourceAllocatedBits : ℕ
  sourcePeakBits : ℕ

/-- One executed public plan and one memory source. The numerical body consumes
that source's own materialized values, and the output is copied directly from
its fourth transform using the same supplied exponent. No reference producer
executes. Every source-space field uses this same source allocation trace. -/
def generalFloorSourceArenaRun (d t : ℕ) (input : GaussianDyadicArray d) :
    GaussianSourceArenaRun d :=
  let plan := (gaussianScanPublicPlan d t).value
  let source := gaussianMemorySourceArray d plan.precisions.first input
  let stage := generalFloorPlannedScanRun d plan.k plan.s plan.precisions
    plan.outputExponent source.erasure.values
  let out := gaussianBinaryExtract d plan.k plan.outputExponent
    stage.previous.previous.previous.fourth.binary.run.values
  let initial := gaussianSourceArrayInputBits d plan.precisions.first input
  ⟨out.output, initial, gaussianDivisionAllocated source.allocations,
    gaussianDivisionArenaPeak initial source.allocations⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
