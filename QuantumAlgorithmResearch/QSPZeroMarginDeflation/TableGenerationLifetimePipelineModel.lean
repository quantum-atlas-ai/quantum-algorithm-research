import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableExpRetainedModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableGenerationLifetimeStorageModel
import Qatlib.Papers.LatentPQCTran26.MainResults.ActualWarmRoute
open Qatlib.Papers.LatentPQCTran26.MainResults.ActualWarmRoute
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

def tableGenerationPlanWords (p : GaussianParameterValues) : ℕ := p.s.size + p.k.size + p.v.size + p.first.size + p.log.size + p.half.size + p.last.size + p.exponent.size + 8

def generalFloorPreparedTableGenerationRun (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) : GaussianPrimitiveLiveRun (GaussianExpScalarExtension (GaussianExpScalarExtension (GaussianSetupGenerationExtension (GaussianLogStageExtension (GaussianDefectStageExtension (GaussianSetupLiveExtension (GaussianFFTPrimitiveExtension (GaussianFFTContextExtension (GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianSplitControlStages d p.k))))))))))))))))) :=
  let generation := gaussianOuterSetupLifetime p
  let outer := generation.previous
  let w := outer.value
  let k := p.k
  let s := p.s
  let P := p.precisions
  let t1 := tableGenerationStorage P.first k
  let t2 := tableGenerationStorage P.log k
  let t3 := tableGenerationStorage P.half k
  let t4 := tableGenerationStorage P.last k
  let padding := gaussianBoundaryPad d w.count source
  let padded := padding.values.cast w.count_eq
  let first  := gaussianFFTPrimitiveLivePositive w.firstDen k t1.previous.previous.previous.previous padded
  let setup := gaussianBinaryDefectSetup P.first s
  let defectRuns := first.previous.previous.binary.run.values.map (gaussianDefectCoreLive setup.scale setup.dc)
  let defects := defectRuns.map (fun z => z.previous)
  let inputs := defects.map (fun z => gaussianScanIntToNat z.value)
  let us := inputs.map (fun z => z.value)
  let logs := gaussianLogArrayLive w.logScale P.log us
  let logValues := logs.previous.values
  let inputCharge := (2 ^ k).size + 8 + (∑ j : Fin (2 ^ k),
    (inputs[j.val].charge + 8 * (j.val.size + defects[j.val].value.natAbs.size + us[j.val].size + 8)))
  let second  := gaussianFFTPrimitiveLive w.logDen k t2.previous.previous.previous.previous logValues
  let bins := gaussianBinaryHalfBins k second.previous.previous.binary.run.values
  let third  := gaussianFFTPrimitiveLivePositive w.halfDen k t3.previous.previous.previous.previous bins.values
  let samples := gaussianExpLiveSplitArray P.half w.splitBound P.last third.previous.previous.binary.run.values
  let sampleValues := samples.previous.previous.previous.previous.previous.previous.values
  let fourth  := gaussianFFTPrimitiveLive w.lastDen k t4.previous.previous.previous.previous sampleValues
  let output : GaussianDyadicInput d :=
    ⟨p.exponent, fun i => (fourth.previous.previous.binary.run.values[(Fin.ofNat (2 ^ k) i.val).val]).1,
      fun i => (fourth.previous.previous.binary.run.values[(Fin.ofNat (2 ^ k) i.val).val]).2⟩
  let prepare := P.first + P.log + P.half + P.last + 4 +
    (∑ j : Fin (2 ^ k), (gaussianFFTMoveCharge k padded[j.val] +
      gaussianFFTMoveCharge k logValues[j.val] + gaussianFFTMoveCharge k sampleValues[j.val]))
  let previous : GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianSplitControlStages d p.k))))))) := ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨first.previous.previous, second.previous.previous, third.previous.previous, fourth.previous.previous, output,
      setup.charge + (∑ j : Fin (2 ^ k), defects[j.val].charge) + bins.charge, prepare⟩,
      inputCharge + logs.previous.charge⟩, samples.previous.previous.previous.previous.previous.previous.charge⟩, samples.previous.previous.previous.previous.previous.extraCharge⟩, t1.previous.previous.previous.piCharge + t2.previous.previous.previous.piCharge + t3.previous.previous.previous.piCharge + t4.previous.previous.previous.piCharge + samples.previous.previous.previous.previous.piCharge⟩, samples.previous.previous.previous.reductionCharge⟩, samples.previous.previous.assemblyCharge⟩, samples.previous.setupCharge⟩, t1.previous.previous.tableCharge + t2.previous.previous.tableCharge + t3.previous.previous.tableCharge + t4.previous.previous.tableCharge⟩, padding.charge⟩
  let wrapped : GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianSplitControlStages d p.k)))))))) := ⟨previous, max first.previous.peak (max second.previous.peak (max third.previous.peak fourth.previous.peak))⟩
  let tables := gaussianStoredTableFootprint t1.previous.previous.previous.previous +
    gaussianStoredTableFootprint t2.previous.previous.previous.previous + gaussianStoredTableFootprint t3.previous.previous.previous.previous +
    gaussianStoredTableFootprint t4.previous.previous.previous.previous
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
  let old : GaussianExpScalarExtension (GaussianExpScalarExtension (GaussianSetupGenerationExtension (GaussianLogStageExtension (GaussianDefectStageExtension (GaussianSetupLiveExtension (GaussianFFTPrimitiveExtension (GaussianFFTContextExtension (GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianSplitControlStages d p.k)))))))))))))))) := ⟨complete, max t1.previous.expScalarPeak (max t2.previous.expScalarPeak (max t3.previous.expScalarPeak t4.previous.expScalarPeak))⟩
  let f1 := gaussianStoredTableFootprint t1.previous.previous.previous.previous
  let f2 := gaussianStoredTableFootprint t2.previous.previous.previous.previous
  let f3 := gaussianStoredTableFootprint t3.previous.previous.previous.previous
  let base := 2 * tableGenerationPlanWords p + words + gaussianVectorFootprint source + (d + 1).size + 16
  ⟨old, base + max t1.peak (f1 + max t2.peak (f2 + max t3.peak (f3 + t4.peak)))⟩

def gramCauchyDegreeTableGenerationRun (d t : ℕ) (input : GaussianDyadicArray d) :=
  let plan := gramCauchyDegreePlan d t
  let source := gaussianBinarySourceArray d plan.value.first input
  let execution := generalFloorPreparedTableGenerationRun d plan.value source.values
  let r := (plan, source, execution.previous.previous)
  let view := r.2.2.previous.previous.previous.previous
  let stages := view.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
  let out := gaussianBinaryExtract d r.1.value.k r.1.value.exponent stages.fourth.binary.run.values
  let sealed := gaussianBoundarySeal out.output
  let old := GaussianExpScalarExtension.mk (r, out, sealed) execution.previous.expScalarPeak
  GaussianPrimitiveLiveRun.mk old (input.precision.size + gaussianVectorFootprint input.coefficients + execution.peak)

/-- Read the six original fee components from this execution's returned record. -/
def tableGenerationRetainedRun (d t : ℕ) (input : GaussianDyadicArray d) :=
  let actual := gramCauchyDegreeTableGenerationRun d t input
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
  GaussianPrimitiveLiveRun.mk (⟨execution, ledger, entries⟩ : TableExpRetainedView _) actual.peak

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
