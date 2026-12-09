import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicParameterScanPipeline
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExtendedExpPipelineModel
set_option backward.isDefEq.respectTransparency false
/-! One shared charged parameter plan drives the full-exp FFT pipeline.
Neither older full producer is executed to recover its public records.
Pi, other split operations, tables and peak storage still have separate scope. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

/-- Preserve the expanded R34 record and the same plan's parameter fee. -/
structure GaussianParameterExpFiniteRun (d : ℕ) where
  previous : GaussianExpExtension (GaussianSplitControlFiniteRun d)
  parameterCharge : ℕ

/-- Projection only: recover the older parameter consumer's public fields. -/
def gaussianParameterExpErase {d : ℕ} (r : GaussianParameterExpFiniteRun d) :
    GaussianParameterControlFiniteRun d :=
  ⟨r.previous.previous.previous, r.parameterCharge⟩

/-- Materialized plan words control every precision and the output exponent. -/
def generalFloorPreparedParameterExpRun (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) : GaussianExpExtension (GaussianSplitControlStages d p.k) :=
  let k := p.k
  let s := p.s
  let P := p.precisions
  let t1 := gaussianFFTDirectStorage P.first k
  let t2 := gaussianFFTDirectStorage P.log k
  let t3 := gaussianFFTDirectStorage P.half k
  let t4 := gaussianFFTDirectStorage P.last k
  let padded := Vector.ofFn (fun j : Fin (2 ^ k) => if h : j.val < d + 1 then source[j.val] else (0, 0))
  let first := gaussianFFTControlPositive (2 ^ P.first) k t1 padded
  let setup := gaussianBinaryDefectSetup P.first s
  let defects := first.binary.run.values.map (gaussianBinaryDefectCore setup.scale setup.dc)
  let inputs := defects.map (fun z => gaussianScanIntToNat z.value)
  let us := inputs.map (fun z => z.value)
  let logs := gaussianScanLogArray (2 * P.first + s) P.log us
  let logValues := logs.values
  let inputCharge := (2 ^ k).size + 8 + (∑ j : Fin (2 ^ k),
    (inputs[j.val].charge + 8 * (j.val.size + defects[j.val].value.natAbs.size + us[j.val].size + 8)))
  let second := gaussianFFTControl (2 ^ P.log) k t2 logValues
  let bins := gaussianBinaryHalfBins k second.binary.run.values
  let third := gaussianFFTControlPositive (2 ^ P.half) k t3 bins.values
  let samples := gaussianExtendedSplitArray P.half (s + 2) P.last third.binary.run.values
  let sampleValues := samples.previous.values
  let fourth := gaussianFFTControl (2 ^ P.last) k t4 sampleValues
  let output : GaussianDyadicInput d :=
    ⟨p.exponent, fun i => (fourth.binary.run.values[(Fin.ofNat (2 ^ k) i.val).val]).1,
      fun i => (fourth.binary.run.values[(Fin.ofNat (2 ^ k) i.val).val]).2⟩
  let prepare := P.first + P.log + P.half + P.last + 4 +
    (∑ j : Fin (2 ^ k), (gaussianFFTMoveCharge k padded[j.val] +
      gaussianFFTMoveCharge k logValues[j.val] + gaussianFFTMoveCharge k sampleValues[j.val]))
  ⟨⟨⟨⟨first, second, third, fourth, output,
      setup.charge + (∑ j : Fin (2 ^ k), defects[j.val].charge) + bins.charge, prepare⟩,
      inputCharge + logs.charge⟩, samples.previous.charge⟩, samples.extraCharge⟩


/-- One plan, source, four FFTs and the paid local exponentials. -/
def generalFloorParameterExpFiniteRun (d t : ℕ) (input : GaussianDyadicArray d) :
    GaussianParameterExpFiniteRun d :=
  let plan := gaussianParameterScan d t
  let p := plan.value
  let source := gaussianBinarySourceArray d p.first input
  let r := generalFloorPreparedParameterExpRun d p source.values
  let erased := gaussianFFTControlErase r.previous.previous.stages
  let out := gaussianBinaryExtract d p.k p.exponent r.previous.previous.stages.fourth.binary.run.values
  ⟨⟨⟨⟨⟨⟨out.output, source.charge, erased.kernel.fftCharge, r.previous.previous.stages.pointCharge, out.charge⟩,
      gaussianFFTControlStageCharge r.previous.previous.stages⟩, r.previous.previous.logCharge⟩, r.previous.splitCharge⟩, r.extraCharge⟩, plan.charge⟩



end QuantumAlgorithmResearch.QSPZeroMarginDeflation
