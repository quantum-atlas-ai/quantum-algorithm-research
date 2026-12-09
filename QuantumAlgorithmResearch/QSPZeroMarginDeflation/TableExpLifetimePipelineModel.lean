import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeExpStageModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableExpLifetimeModel
import Qatlib.Papers.LatentPQCTran26.MainResults.ActualWarmRoute
open Qatlib.Papers.LatentPQCTran26.MainResults.ActualWarmRoute
set_option backward.isDefEq.respectTransparency false
/-! The four actual live-exp tables feed the four FFTs. All old fields survive.
The additional peak is the largest table-exp child call, not a full table or
split lifetime. No prior producer is run alongside to supply values or fees. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

def generalFloorPreparedTableExpRun (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) : GaussianExpScalarExtension (GaussianExpScalarExtension (GaussianSetupGenerationExtension (GaussianLogStageExtension (GaussianDefectStageExtension (GaussianSetupLiveExtension (GaussianFFTPrimitiveExtension (GaussianFFTContextExtension (GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianSplitControlStages d p.k)))))))))))))))) :=
  let generation := gaussianOuterSetupLifetime p
  let outer := generation.previous
  let w := outer.value
  let k := p.k
  let s := p.s
  let P := p.precisions
  let t1 := gaussianTableExpStorage P.first k
  let t2 := gaussianTableExpStorage P.log k
  let t3 := gaussianTableExpStorage P.half k
  let t4 := gaussianTableExpStorage P.last k
  let padding := gaussianBoundaryPad d w.count source
  let padded := padding.values.cast w.count_eq
  let first  := gaussianFFTPrimitiveLivePositive w.firstDen k t1.previous.previous.previous padded
  let setup := gaussianBinaryDefectSetup P.first s
  let defectRuns := first.previous.previous.binary.run.values.map (gaussianDefectCoreLive setup.scale setup.dc)
  let defects := defectRuns.map (fun z => z.previous)
  let inputs := defects.map (fun z => gaussianScanIntToNat z.value)
  let us := inputs.map (fun z => z.value)
  let logs := gaussianLogArrayLive w.logScale P.log us
  let logValues := logs.previous.values
  let inputCharge := (2 ^ k).size + 8 + (∑ j : Fin (2 ^ k),
    (inputs[j.val].charge + 8 * (j.val.size + defects[j.val].value.natAbs.size + us[j.val].size + 8)))
  let second  := gaussianFFTPrimitiveLive w.logDen k t2.previous.previous.previous logValues
  let bins := gaussianBinaryHalfBins k second.previous.previous.binary.run.values
  let third  := gaussianFFTPrimitiveLivePositive w.halfDen k t3.previous.previous.previous bins.values
  let samples := gaussianExpLiveSplitArray P.half w.splitBound P.last third.previous.previous.binary.run.values
  let sampleValues := samples.previous.previous.previous.previous.previous.previous.values
  let fourth  := gaussianFFTPrimitiveLive w.lastDen k t4.previous.previous.previous sampleValues
  let output : GaussianDyadicInput d :=
    ⟨p.exponent, fun i => (fourth.previous.previous.binary.run.values[(Fin.ofNat (2 ^ k) i.val).val]).1,
      fun i => (fourth.previous.previous.binary.run.values[(Fin.ofNat (2 ^ k) i.val).val]).2⟩
  let prepare := P.first + P.log + P.half + P.last + 4 +
    (∑ j : Fin (2 ^ k), (gaussianFFTMoveCharge k padded[j.val] +
      gaussianFFTMoveCharge k logValues[j.val] + gaussianFFTMoveCharge k sampleValues[j.val]))
  let previous : GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianSplitControlStages d p.k))))))) := ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨first.previous.previous, second.previous.previous, third.previous.previous, fourth.previous.previous, output,
      setup.charge + (∑ j : Fin (2 ^ k), defects[j.val].charge) + bins.charge, prepare⟩,
      inputCharge + logs.previous.charge⟩, samples.previous.previous.previous.previous.previous.previous.charge⟩, samples.previous.previous.previous.previous.previous.extraCharge⟩, t1.previous.previous.piCharge + t2.previous.previous.piCharge + t3.previous.previous.piCharge + t4.previous.previous.piCharge + samples.previous.previous.previous.previous.piCharge⟩, samples.previous.previous.previous.reductionCharge⟩, samples.previous.previous.assemblyCharge⟩, samples.previous.setupCharge⟩, t1.previous.tableCharge + t2.previous.tableCharge + t3.previous.tableCharge + t4.previous.tableCharge⟩, padding.charge⟩
  let wrapped : GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianSplitControlStages d p.k)))))))) := ⟨previous, max first.previous.peak (max second.previous.peak (max third.previous.peak fourth.previous.peak))⟩
  let tables := gaussianStoredTableFootprint t1.previous.previous.previous +
    gaussianStoredTableFootprint t2.previous.previous.previous + gaussianStoredTableFootprint t3.previous.previous.previous +
    gaussianStoredTableFootprint t4.previous.previous.previous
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
  let complete : GaussianExpScalarExtension (GaussianSetupGenerationExtension (GaussianLogStageExtension (GaussianDefectStageExtension (GaussianSetupLiveExtension (GaussianFFTPrimitiveExtension (GaussianFFTContextExtension (GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianSplitControlStages d p.k))))))))))))))) := ⟨previous, samples.expScalarPeak⟩
  ⟨complete, max t1.expScalarPeak (max t2.expScalarPeak (max t3.expScalarPeak t4.expScalarPeak))⟩

def gramCauchyDegreeTableExpRun (d t : ℕ) (input : GaussianDyadicArray d) :=
  let plan := gramCauchyDegreePlan d t
  let source := gaussianBinarySourceArray d plan.value.first input
  let execution := generalFloorPreparedTableExpRun d plan.value source.values
  let r := (plan, source, execution.previous)
  let view := r.2.2.previous.previous.previous.previous
  let stages := view.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
  let out := gaussianBinaryExtract d r.1.value.k r.1.value.exponent stages.fourth.binary.run.values
  let sealed := gaussianBoundarySeal out.output
  GaussianExpScalarExtension.mk (r, out, sealed) execution.expScalarPeak

/-- Read the six original fee components from this execution's returned record. -/
def gramCauchyDegreeTableExpSelectedCharge (d t : ℕ) (input : GaussianDyadicArray d) : ℕ :=
  let r := (gramCauchyDegreeTableExpRun d t input).previous
  let prep := r.1
  let view := prep.2.2.previous.previous.previous.previous
  let stages := view.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
  prep.1.charge + prep.2.1.charge + view.setupCharge +
    (gaussianFFTControlErase stages).kernel.fftCharge + r.2.1.charge + r.2.2.charge

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
