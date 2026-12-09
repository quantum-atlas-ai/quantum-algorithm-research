import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSetupGenerationModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpSplitLifetimeModel
import Qatlib.Papers.LatentPQCTran26.MainResults.ActualWarmRoute
open Qatlib.Papers.LatentPQCTran26.MainResults.ActualWarmRoute
set_option backward.isDefEq.respectTransparency false
/-! Live full exponential children feed the actual fourth FFT. The entire old
seven-window record is retained; expScalarPeak is a separate maximum over
actual scalar child calls, not an eighth complete window or whole split peak. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

def generalFloorPreparedExpStageRun (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) : GaussianExpScalarExtension (GaussianSetupGenerationExtension (GaussianLogStageExtension (GaussianDefectStageExtension (GaussianSetupLiveExtension (GaussianFFTPrimitiveExtension (GaussianFFTContextExtension (GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianSplitControlStages d p.k))))))))))))))) :=
  let generation := gaussianOuterSetupLifetime p
  let outer := generation.previous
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
  let logs := gaussianLogArrayLive w.logScale P.log us
  let logValues := logs.previous.values
  let inputCharge := (2 ^ k).size + 8 + (∑ j : Fin (2 ^ k),
    (inputs[j.val].charge + 8 * (j.val.size + defects[j.val].value.natAbs.size + us[j.val].size + 8)))
  let second  := gaussianFFTPrimitiveLive w.logDen k t2.previous.previous logValues
  let bins := gaussianBinaryHalfBins k second.previous.previous.binary.run.values
  let third  := gaussianFFTPrimitiveLivePositive w.halfDen k t3.previous.previous bins.values
  let samples := gaussianExpLiveSplitArray P.half w.splitBound P.last third.previous.previous.binary.run.values
  let sampleValues := samples.previous.previous.previous.previous.previous.previous.values
  let fourth  := gaussianFFTPrimitiveLive w.lastDen k t4.previous.previous sampleValues
  let output : GaussianDyadicInput d :=
    ⟨p.exponent, fun i => (fourth.previous.previous.binary.run.values[(Fin.ofNat (2 ^ k) i.val).val]).1,
      fun i => (fourth.previous.previous.binary.run.values[(Fin.ofNat (2 ^ k) i.val).val]).2⟩
  let prepare := P.first + P.log + P.half + P.last + 4 +
    (∑ j : Fin (2 ^ k), (gaussianFFTMoveCharge k padded[j.val] +
      gaussianFFTMoveCharge k logValues[j.val] + gaussianFFTMoveCharge k sampleValues[j.val]))
  let previous : GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianSplitControlStages d p.k))))))) := ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨first.previous.previous, second.previous.previous, third.previous.previous, fourth.previous.previous, output,
      setup.charge + (∑ j : Fin (2 ^ k), defects[j.val].charge) + bins.charge, prepare⟩,
      inputCharge + logs.previous.charge⟩, samples.previous.previous.previous.previous.previous.previous.charge⟩, samples.previous.previous.previous.previous.previous.extraCharge⟩, t1.previous.piCharge + t2.previous.piCharge + t3.previous.piCharge + t4.previous.piCharge + samples.previous.previous.previous.previous.piCharge⟩, samples.previous.previous.previous.reductionCharge⟩, samples.previous.previous.assemblyCharge⟩, samples.previous.setupCharge⟩, t1.tableCharge + t2.tableCharge + t3.tableCharge + t4.tableCharge⟩, padding.charge⟩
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
  let prior : GaussianDefectStageExtension (GaussianSetupLiveExtension (GaussianFFTPrimitiveExtension (GaussianFFTContextExtension (GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianSplitControlStages d p.k)))))))))))) := ⟨retained, dp, dw, max retained.fftSetupWordPeak dw⟩
  let lw := words + tables + gaussianVectorFootprint source + gaussianVectorFootprint padded +
    gaussianVectorFootprint first.previous.previous.binary.run.values +
    gaussianIntVectorFootprint (defects.map (fun z => z.value)) + 2 * gaussianNatVectorFootprint us +
    gaussianVectorFootprint logValues + logs.peak
  let complete : GaussianLogStageExtension (GaussianDefectStageExtension (GaussianSetupLiveExtension (GaussianFFTPrimitiveExtension (GaussianFFTContextExtension (GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianSplitControlStages d p.k))))))))))))) := ⟨prior, logs.peak, lw, max prior.selectedWordPeak lw⟩
  let window := gaussianVectorFootprint source + generation.peak
  let previous : GaussianSetupGenerationExtension (GaussianLogStageExtension (GaussianDefectStageExtension (GaussianSetupLiveExtension (GaussianFFTPrimitiveExtension (GaussianFFTContextExtension (GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianSplitControlStages d p.k)))))))))))))) := ⟨complete, generation.peak, window, max complete.selectedWordPeak window⟩
  ⟨previous, samples.expScalarPeak⟩

def generalFloorParameterExpStageRun (d t : ℕ) (input : GaussianDyadicArray d) :
    GaussianExpScalarExtension (GaussianSetupGenerationExtension (GaussianLogStageExtension (GaussianDefectStageExtension (GaussianSetupLiveExtension (GaussianFFTPrimitiveExtension (GaussianFFTContextExtension (GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianParameterExpFiniteRun d)))))))))))))) :=
  let plan := gaussianParameterScan d t
  let p := plan.value
  let source := gaussianBinarySourceArray d p.first input
  let expRun := generalFloorPreparedExpStageRun d p source.values
  let setupRun := expRun.previous
  let logrun := setupRun.previous
  let outerrun := logrun.previous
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
  let prior : GaussianDefectStageExtension (GaussianSetupLiveExtension (GaussianFFTPrimitiveExtension (GaussianFFTContextExtension (GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianParameterExpFiniteRun d))))))))))) := ⟨retained, outerrun.defectPrimitivePeak, dw, max retained.fftSetupWordPeak dw⟩
  let lw := input.precision.size + gaussianVectorFootprint input.coefficients + logrun.logWindowPeak
  let complete : GaussianLogStageExtension (GaussianDefectStageExtension (GaussianSetupLiveExtension (GaussianFFTPrimitiveExtension (GaussianFFTContextExtension (GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianParameterExpFiniteRun d)))))))))))) := ⟨prior, logrun.logScalarPeak, lw, max prior.selectedWordPeak lw⟩
  let window := input.precision.size + gaussianVectorFootprint input.coefficients + setupRun.setupWindowPeak
  let previous : GaussianSetupGenerationExtension (GaussianLogStageExtension (GaussianDefectStageExtension (GaussianSetupLiveExtension (GaussianFFTPrimitiveExtension (GaussianFFTContextExtension (GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianParameterExpFiniteRun d))))))))))))) := ⟨complete, setupRun.setupGenerationPeak, window, max complete.selectedWordPeak window⟩
  ⟨previous, expRun.expScalarPeak⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
