import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSetupLiveModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDefectLifetimeModel
import Qatlib.Papers.LatentPQCTran26.MainResults.ActualWarmRoute
open Qatlib.Papers.LatentPQCTran26.MainResults.ActualWarmRoute
set_option backward.isDefEq.respectTransparency false
/-! The actual defect map consumes live radix squares and scaling. Its
completed numerical output array is a conservative envelope for every
partially materialized output. The defect window retains tables, source,
padding, first FFT output and setup words, then adds one scalar-call peak.
Four FFT windows and this defect window share one production path. Other
nonlinear phases and global control/heap metadata remain outside scope. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

structure GaussianDefectStageExtension (α : Type) where
  previous : α
  defectPrimitivePeak : ℕ
  defectWindowPeak : ℕ
  selectedWordPeak : ℕ

def generalFloorPreparedDefectStageRun (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) : GaussianDefectStageExtension (GaussianSetupLiveExtension (GaussianFFTPrimitiveExtension (GaussianFFTContextExtension (GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianSplitControlStages d p.k)))))))))))) :=
  let outer := gaussianOuterSetupScan p
  let w := outer.value
  let k := p.k
  let s := p.s
  let P := p.precisions
  let t1 := gaussianScanFFTStorage P.first k
  let t2 := gaussianScanFFTStorage P.log k
  let t3 := gaussianScanFFTStorage P.half k
  let t4 := gaussianScanFFTStorage P.last k
  let padding := gaussianBoundaryPad d w.count source
  let padded := padding.values.cast w.count_eq
  let first  := gaussianFFTPrimitiveLivePositive w.firstDen k t1.previous.previous padded
  let setup := gaussianBinaryDefectSetup P.first s
  let defectRuns := first.previous.previous.binary.run.values.map (gaussianDefectCoreLive setup.scale setup.dc)
  let defects := defectRuns.map (fun z => z.previous)
  let inputs := defects.map (fun z => gaussianScanIntToNat z.value)
  let us := inputs.map (fun z => z.value)
  let logs := gaussianScanLogArray w.logScale P.log us
  let logValues := logs.values
  let inputCharge := (2 ^ k).size + 8 + (∑ j : Fin (2 ^ k),
    (inputs[j.val].charge + 8 * (j.val.size + defects[j.val].value.natAbs.size + us[j.val].size + 8)))
  let second  := gaussianFFTPrimitiveLive w.logDen k t2.previous.previous logValues
  let bins := gaussianBinaryHalfBins k second.previous.previous.binary.run.values
  let third  := gaussianFFTPrimitiveLivePositive w.halfDen k t3.previous.previous bins.values
  let samples := gaussianControlledSplitArray P.half w.splitBound P.last third.previous.previous.binary.run.values
  let sampleValues := samples.previous.previous.previous.previous.previous.values
  let fourth  := gaussianFFTPrimitiveLive w.lastDen k t4.previous.previous sampleValues
  let output : GaussianDyadicInput d :=
    ⟨p.exponent, fun i => (fourth.previous.previous.binary.run.values[(Fin.ofNat (2 ^ k) i.val).val]).1,
      fun i => (fourth.previous.previous.binary.run.values[(Fin.ofNat (2 ^ k) i.val).val]).2⟩
  let prepare := P.first + P.log + P.half + P.last + 4 +
    (∑ j : Fin (2 ^ k), (gaussianFFTMoveCharge k padded[j.val] +
      gaussianFFTMoveCharge k logValues[j.val] + gaussianFFTMoveCharge k sampleValues[j.val]))
  let previous : GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianSplitControlStages d p.k))))))) := ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨first.previous.previous, second.previous.previous, third.previous.previous, fourth.previous.previous, output,
      setup.charge + (∑ j : Fin (2 ^ k), defects[j.val].charge) + bins.charge, prepare⟩,
      inputCharge + logs.charge⟩, samples.previous.previous.previous.previous.previous.charge⟩, samples.previous.previous.previous.previous.extraCharge⟩, t1.previous.piCharge + t2.previous.piCharge + t3.previous.piCharge + t4.previous.piCharge + samples.previous.previous.previous.piCharge⟩, samples.previous.previous.reductionCharge⟩, samples.previous.assemblyCharge⟩, samples.setupCharge⟩, t1.tableCharge + t2.tableCharge + t3.tableCharge + t4.tableCharge⟩, padding.charge⟩
  let wrapped : GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianSplitControlStages d p.k)))))))) := ⟨previous, max first.previous.peak (max second.previous.peak (max third.previous.peak fourth.previous.peak))⟩
  let tables := gaussianStoredTableFootprint t1.previous.previous +
    gaussianStoredTableFootprint t2.previous.previous + gaussianStoredTableFootprint t3.previous.previous +
    gaussianStoredTableFootprint t4.previous.previous
  let resident := gaussianFFTContextPeak tables (gaussianVectorFootprint source)
    (gaussianVectorFootprint padded) (gaussianVectorFootprint first.previous.previous.binary.run.values)
    (gaussianIntVectorFootprint (defects.map (fun z => z.value))) (gaussianNatVectorFootprint us)
    (gaussianVectorFootprint logValues) (gaussianVectorFootprint second.previous.previous.binary.run.values)
    (gaussianVectorFootprint bins.values) (gaussianVectorFootprint third.previous.previous.binary.run.values)
    (gaussianVectorFootprint sampleValues) first.previous.peak second.previous.peak third.previous.peak fourth.previous.peak
  let context : GaussianFFTContextExtension (GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianSplitControlStages d p.k))))))))) := ⟨wrapped, resident⟩
  let primitive := max first.peak (max second.peak (max third.peak fourth.peak))
  let joined : GaussianFFTPrimitiveExtension (GaussianFFTContextExtension (GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianSplitControlStages d p.k)))))))))) := ⟨context, primitive, resident + primitive⟩
  let words := gaussianOuterSetupWords w
  let retained : GaussianSetupLiveExtension (GaussianFFTPrimitiveExtension (GaussianFFTContextExtension (GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianSplitControlStages d p.k))))))))))) := ⟨joined, outer.charge, words, joined.fftWordPeak + words⟩
  let dp := Finset.univ.sup (fun j : Fin (2 ^ k) => defectRuns[j.val].peak)
  let dw := words + tables + gaussianVectorFootprint source + gaussianVectorFootprint padded +
    gaussianVectorFootprint first.previous.previous.binary.run.values +
    gaussianIntVectorFootprint (defects.map (fun z => z.value)) + dp
  ⟨retained, dp, dw, max retained.fftSetupWordPeak dw⟩

def generalFloorParameterDefectStageRun (d t : ℕ) (input : GaussianDyadicArray d) :
    GaussianDefectStageExtension (GaussianSetupLiveExtension (GaussianFFTPrimitiveExtension (GaussianFFTContextExtension (GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianParameterExpFiniteRun d))))))))))) :=
  let plan := gaussianParameterScan d t
  let p := plan.value
  let source := gaussianBinarySourceArray d p.first input
  let outerrun := generalFloorPreparedDefectStageRun d p source.values
  let ran := outerrun.previous
  let r := ran.previous
  let prior := r.previous.previous.previous.previous
  let old := prior.previous.previous.previous.previous.previous
  let erased := gaussianFFTControlErase old.previous.previous.stages
  let out := gaussianBinaryExtract d p.k p.exponent old.previous.previous.stages.fourth.binary.run.values
  let sealed :=  gaussianBoundarySeal out.output
  let previous : GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianParameterExpFiniteRun d)))))) := ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sealed.value, source.charge, erased.kernel.fftCharge, old.previous.previous.stages.pointCharge, out.charge⟩,
      gaussianFFTControlStageCharge old.previous.previous.stages⟩, old.previous.previous.logCharge⟩, old.previous.splitCharge⟩, old.extraCharge⟩, plan.charge⟩, prior.previous.previous.previous.previous.piCharge⟩, prior.previous.previous.previous.reductionCharge⟩, prior.previous.previous.assemblyCharge⟩, prior.previous.setupCharge⟩, prior.tableCharge⟩, r.previous.previous.previous.boundaryCharge + sealed.charge⟩
  let wrapped : GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianParameterExpFiniteRun d))))))) := ⟨previous, r.previous.previous.fftVectorPeak⟩
  let context : GaussianFFTContextExtension (GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianParameterExpFiniteRun d)))))))) := ⟨wrapped, input.precision.size + gaussianVectorFootprint input.coefficients + r.previous.fftContextPeak⟩
  let joined : GaussianFFTPrimitiveExtension (GaussianFFTContextExtension (GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianParameterExpFiniteRun d))))))))) := ⟨context, r.primitivePeak, context.fftContextPeak + r.primitivePeak⟩
  let retained : GaussianSetupLiveExtension (GaussianFFTPrimitiveExtension (GaussianFFTContextExtension (GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianParameterExpFiniteRun d)))))))))) := ⟨joined, ran.setupCharge, ran.setupWords, joined.fftWordPeak + ran.setupWords⟩
  let dw := input.precision.size + gaussianVectorFootprint input.coefficients + outerrun.defectWindowPeak
  ⟨retained, outerrun.defectPrimitivePeak, dw, max retained.fftSetupWordPeak dw⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
