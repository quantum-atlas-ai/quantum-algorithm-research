import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBoundaryPipelineModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTLifetimeModel
import Qatlib.Papers.LatentPQCTran26.MainResults.ActualWarmRoute
open Qatlib.Papers.LatentPQCTran26.MainResults.ActualWarmRoute
set_option backward.isDefEq.respectTransparency false
/-! Four same-run lifetime interpreters feed the actual numeric pipeline.
fftVectorPeak is the maximum LOCAL vector-slot peak of these four calls,
not the full pipeline peak. Other live arrays, shared tables and scalar
scratch are external to that scope and must be accounted for separately. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

structure GaussianFFTLifetimeExtension (α : Type) where
  previous : α
  fftVectorPeak : ℕ

def generalFloorPreparedFFTLifetimeRun (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) : GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianSplitControlStages d p.k)))))))) :=
  let k := p.k
  let s := p.s
  let P := p.precisions
  let t1 := gaussianScanFFTStorage P.first k
  let t2 := gaussianScanFFTStorage P.log k
  let t3 := gaussianScanFFTStorage P.half k
  let t4 := gaussianScanFFTStorage P.last k
  let padding := gaussianBoundaryPad d (2 ^ k) source
  let padded := padding.values
  let first  := gaussianFFTLifetimePositive (2 ^ P.first) k t1.previous.previous padded
  let setup := gaussianBinaryDefectSetup P.first s
  let defects := first.previous.binary.run.values.map (gaussianBinaryDefectCore setup.scale setup.dc)
  let inputs := defects.map (fun z => gaussianScanIntToNat z.value)
  let us := inputs.map (fun z => z.value)
  let logs := gaussianScanLogArray (2 * P.first + s) P.log us
  let logValues := logs.values
  let inputCharge := (2 ^ k).size + 8 + (∑ j : Fin (2 ^ k),
    (inputs[j.val].charge + 8 * (j.val.size + defects[j.val].value.natAbs.size + us[j.val].size + 8)))
  let second  := gaussianFFTLifetime (2 ^ P.log) k t2.previous.previous logValues
  let bins := gaussianBinaryHalfBins k second.previous.binary.run.values
  let third  := gaussianFFTLifetimePositive (2 ^ P.half) k t3.previous.previous bins.values
  let samples := gaussianControlledSplitArray P.half (s + 2) P.last third.previous.binary.run.values
  let sampleValues := samples.previous.previous.previous.previous.previous.values
  let fourth  := gaussianFFTLifetime (2 ^ P.last) k t4.previous.previous sampleValues
  let output : GaussianDyadicInput d :=
    ⟨p.exponent, fun i => (fourth.previous.binary.run.values[(Fin.ofNat (2 ^ k) i.val).val]).1,
      fun i => (fourth.previous.binary.run.values[(Fin.ofNat (2 ^ k) i.val).val]).2⟩
  let prepare := P.first + P.log + P.half + P.last + 4 +
    (∑ j : Fin (2 ^ k), (gaussianFFTMoveCharge k padded[j.val] +
      gaussianFFTMoveCharge k logValues[j.val] + gaussianFFTMoveCharge k sampleValues[j.val]))
  let previous : GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianSplitControlStages d p.k))))))) := ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨first.previous, second.previous, third.previous, fourth.previous, output,
      setup.charge + (∑ j : Fin (2 ^ k), defects[j.val].charge) + bins.charge, prepare⟩,
      inputCharge + logs.charge⟩, samples.previous.previous.previous.previous.previous.charge⟩, samples.previous.previous.previous.previous.extraCharge⟩, t1.previous.piCharge + t2.previous.piCharge + t3.previous.piCharge + t4.previous.piCharge + samples.previous.previous.previous.piCharge⟩, samples.previous.previous.reductionCharge⟩, samples.previous.assemblyCharge⟩, samples.setupCharge⟩, t1.tableCharge + t2.tableCharge + t3.tableCharge + t4.tableCharge⟩, padding.charge⟩
  ⟨previous, max first.peak (max second.peak (max third.peak fourth.peak))⟩

def generalFloorParameterFFTLifetimeRun (d t : ℕ) (input : GaussianDyadicArray d) :
    GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianParameterExpFiniteRun d))))))) :=
  let plan := gaussianParameterScan d t
  let p := plan.value
  let source := gaussianBinarySourceArray d p.first input
  let r := generalFloorPreparedFFTLifetimeRun d p source.values
  let prior := r.previous.previous
  let old := prior.previous.previous.previous.previous.previous
  let erased := gaussianFFTControlErase old.previous.previous.stages
  let out := gaussianBinaryExtract d p.k p.exponent old.previous.previous.stages.fourth.binary.run.values
  let sealed :=  gaussianBoundarySeal out.output
  let previous : GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianParameterExpFiniteRun d)))))) := ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sealed.value, source.charge, erased.kernel.fftCharge, old.previous.previous.stages.pointCharge, out.charge⟩,
      gaussianFFTControlStageCharge old.previous.previous.stages⟩, old.previous.previous.logCharge⟩, old.previous.splitCharge⟩, old.extraCharge⟩, plan.charge⟩, prior.previous.previous.previous.previous.piCharge⟩, prior.previous.previous.previous.reductionCharge⟩, prior.previous.previous.assemblyCharge⟩, prior.previous.setupCharge⟩, prior.tableCharge⟩, r.previous.boundaryCharge + sealed.charge⟩
  ⟨previous, r.fftVectorPeak⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
