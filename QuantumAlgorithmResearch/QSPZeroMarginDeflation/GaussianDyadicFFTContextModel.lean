import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTLifetimePipelineModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicTableFootprintModel
import Qatlib.Papers.LatentPQCTran26.MainResults.ActualWarmRoute
open Qatlib.Papers.LatentPQCTran26.MainResults.ActualWarmRoute
set_option backward.isDefEq.respectTransparency false
/-! Numeric data residency during the four FFT calls, with their enclosing
buffers and shared tables. Completed top-level buffers remain live; aliases
may be counted twice. Integer data and length headers are counted, not fee
fields, counters, pointers, capacities, closures or scalar scratch. Nonlinear
kernel/table-generation phases are outside this FFT-phase measurement. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

def gaussianIntVectorFootprint {n : ℕ} (xs : Vector ℤ n) : ℕ :=
  n.size + 1 + ∑ j : Fin n, (xs[j.val].natAbs.size + 1)

def gaussianNatVectorFootprint {n : ℕ} (xs : Vector ℕ n) : ℕ :=
  n.size + 1 + ∑ j : Fin n, (xs[j.val].size + 1)

/-- Both natural-word slots (conversion records and the extracted vector)
are retained, conservatively, before the second and later transforms. -/
def gaussianFFTContextPeak (tables source padding first defects naturals logs
    second bins third samples p1 p2 p3 p4 : ℕ) : ℕ :=
  let c1 := tables + source + padding
  let c2 := c1 + first + defects + 2 * naturals + logs
  let c3 := c2 + second + bins
  let c4 := c3 + third + samples
  max (c1 + p1) (max (c2 + p2) (max (c3 + p3) (c4 + p4)))

structure GaussianFFTContextExtension (α : Type) where
  previous : α
  fftContextPeak : ℕ

def generalFloorPreparedFFTContextRun (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) : GaussianFFTContextExtension (GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianSplitControlStages d p.k))))))))) :=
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
  let wrapped : GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianSplitControlStages d p.k)))))))) := ⟨previous, max first.peak (max second.peak (max third.peak fourth.peak))⟩
  let tables := gaussianStoredTableFootprint t1.previous.previous +
    gaussianStoredTableFootprint t2.previous.previous + gaussianStoredTableFootprint t3.previous.previous +
    gaussianStoredTableFootprint t4.previous.previous
  let resident := gaussianFFTContextPeak tables (gaussianVectorFootprint source)
    (gaussianVectorFootprint padded) (gaussianVectorFootprint first.previous.binary.run.values)
    (gaussianIntVectorFootprint (defects.map (fun z => z.value))) (gaussianNatVectorFootprint us)
    (gaussianVectorFootprint logValues) (gaussianVectorFootprint second.previous.binary.run.values)
    (gaussianVectorFootprint bins.values) (gaussianVectorFootprint third.previous.binary.run.values)
    (gaussianVectorFootprint sampleValues) first.peak second.peak third.peak fourth.peak
  ⟨wrapped, resident⟩

def generalFloorParameterFFTContextRun (d t : ℕ) (input : GaussianDyadicArray d) :
    GaussianFFTContextExtension (GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianParameterExpFiniteRun d)))))))) :=
  let plan := gaussianParameterScan d t
  let p := plan.value
  let source := gaussianBinarySourceArray d p.first input
  let r := generalFloorPreparedFFTContextRun d p source.values
  let prior := r.previous.previous.previous
  let old := prior.previous.previous.previous.previous.previous
  let erased := gaussianFFTControlErase old.previous.previous.stages
  let out := gaussianBinaryExtract d p.k p.exponent old.previous.previous.stages.fourth.binary.run.values
  let sealed :=  gaussianBoundarySeal out.output
  let previous : GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianParameterExpFiniteRun d)))))) := ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sealed.value, source.charge, erased.kernel.fftCharge, old.previous.previous.stages.pointCharge, out.charge⟩,
      gaussianFFTControlStageCharge old.previous.previous.stages⟩, old.previous.previous.logCharge⟩, old.previous.splitCharge⟩, old.extraCharge⟩, plan.charge⟩, prior.previous.previous.previous.previous.piCharge⟩, prior.previous.previous.previous.reductionCharge⟩, prior.previous.previous.assemblyCharge⟩, prior.previous.setupCharge⟩, prior.tableCharge⟩, r.previous.previous.boundaryCharge + sealed.charge⟩
  let wrapped : GaussianFFTLifetimeExtension (GaussianBoundaryExtension (GaussianTableScanExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianParameterExpFiniteRun d))))))) := ⟨previous, r.previous.fftVectorPeak⟩
  ⟨wrapped, input.precision.size + gaussianVectorFootprint input.coefficients + r.fftContextPeak⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
