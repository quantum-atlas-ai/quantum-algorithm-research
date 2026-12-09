import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOuterSetupModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicTableScanPipelineModel
set_option backward.isDefEq.respectTransparency false
/-! R45: outer setup words drive the one actual R44 numerical path.
Old prepare allowances are retained; padding, global records and peak storage
are not newly certified by this additional conservative setup interpretation. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

structure GaussianOuterSetupExtension (α : Type) where
  previous : α
  setupCharge : ℕ

/-- The paid grid word controls actual padding; the proof cast only restores
the public dimension. Paid D/log/split words are the actual call arguments. -/
def generalFloorPreparedOuterSetupRun (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    GaussianOuterSetupExtension (GaussianTableScanExtension (GaussianSplitControlExtension
      (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension
        (GaussianExpExtension (GaussianSplitControlStages d p.k))))))) :=
  let outer := gaussianOuterSetupScan p
  let w := outer.value
  let k := p.k
  let s := p.s
  let P := p.precisions
  let t1 := gaussianScanFFTStorage P.first k
  let t2 := gaussianScanFFTStorage P.log k
  let t3 := gaussianScanFFTStorage P.half k
  let t4 := gaussianScanFFTStorage P.last k
  let raw := Vector.ofFn (fun j : Fin w.count => if h : j.val < d + 1 then source[j.val] else (0, 0))
  let padded := raw.cast w.count_eq
  let first := gaussianFFTControlPositive w.firstDen k t1.previous.previous padded
  let setup := gaussianBinaryDefectSetup P.first s
  let defects := first.binary.run.values.map (gaussianBinaryDefectCore setup.scale setup.dc)
  let inputs := defects.map (fun z => gaussianScanIntToNat z.value)
  let us := inputs.map (fun z => z.value)
  let logs := gaussianScanLogArray w.logScale P.log us
  let logValues := logs.values
  let inputCharge := (2 ^ k).size + 8 + (∑ j : Fin (2 ^ k),
    (inputs[j.val].charge + 8 * (j.val.size + defects[j.val].value.natAbs.size + us[j.val].size + 8)))
  let second := gaussianFFTControl w.logDen k t2.previous.previous logValues
  let bins := gaussianBinaryHalfBins k second.binary.run.values
  let third := gaussianFFTControlPositive w.halfDen k t3.previous.previous bins.values
  let samples := gaussianControlledSplitArray P.half w.splitBound P.last third.binary.run.values
  let sampleValues := samples.previous.previous.previous.previous.previous.values
  let fourth := gaussianFFTControl w.lastDen k t4.previous.previous sampleValues
  let output : GaussianDyadicInput d :=
    ⟨p.exponent, fun i => (fourth.binary.run.values[(Fin.ofNat (2 ^ k) i.val).val]).1,
      fun i => (fourth.binary.run.values[(Fin.ofNat (2 ^ k) i.val).val]).2⟩
  let prepare := P.first + P.log + P.half + P.last + 4 +
    (∑ j : Fin (2 ^ k), (gaussianFFTMoveCharge k padded[j.val] +
      gaussianFFTMoveCharge k logValues[j.val] + gaussianFFTMoveCharge k sampleValues[j.val]))
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨first, second, third, fourth, output,
    setup.charge + (∑ j : Fin (2 ^ k), defects[j.val].charge) + bins.charge, prepare⟩,
    inputCharge + logs.charge⟩, samples.previous.previous.previous.previous.previous.charge⟩,
    samples.previous.previous.previous.previous.extraCharge⟩,
    t1.previous.piCharge + t2.previous.piCharge + t3.previous.piCharge + t4.previous.piCharge + samples.previous.previous.previous.piCharge⟩,
    samples.previous.previous.reductionCharge⟩, samples.previous.assemblyCharge⟩, samples.setupCharge⟩,
    t1.tableCharge + t2.tableCharge + t3.tableCharge + t4.tableCharge⟩, outer.charge⟩

/-- One parameter plan, one outer setup, one numerical path and one extraction. -/
def generalFloorParameterOuterSetupRun (d t : ℕ) (input : GaussianDyadicArray d) :
    GaussianOuterSetupExtension (GaussianTableScanExtension (GaussianSplitControlExtension
      (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianParameterExpFiniteRun d)))))) :=
  let plan := gaussianParameterScan d t
  let p := plan.value
  let source := gaussianBinarySourceArray d p.first input
  let r := generalFloorPreparedOuterSetupRun d p source.values
  let old := r.previous.previous.previous.previous.previous.previous
  let erased := gaussianFFTControlErase old.previous.previous.stages
  let out := gaussianBinaryExtract d p.k p.exponent old.previous.previous.stages.fourth.binary.run.values
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨out.output, source.charge, erased.kernel.fftCharge, old.previous.previous.stages.pointCharge, out.charge⟩,
    gaussianFFTControlStageCharge old.previous.previous.stages⟩, old.previous.previous.logCharge⟩,
    old.previous.splitCharge⟩, old.extraCharge⟩, plan.charge⟩, r.previous.previous.previous.previous.previous.piCharge⟩,
    r.previous.previous.previous.previous.reductionCharge⟩, r.previous.previous.previous.assemblyCharge⟩,
    r.previous.previous.setupCharge⟩, r.previous.tableCharge⟩, r.setupCharge⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
