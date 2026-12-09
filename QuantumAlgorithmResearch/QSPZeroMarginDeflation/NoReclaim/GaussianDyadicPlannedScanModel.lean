import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicNumericalScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicPlanScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicDriverScanModel
set_option backward.isDefEq.respectTransparency false
/-! One scanned public plan drives the numerical producer. Local call/return,
record/closure construction and outer map traversal have explicit additional
fees. Logical local handles are not flat global addresses; storage lifetime
and host runtime are outside this declared driver scan interpretation. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
open scoped BigOperators

structure GaussianPlannedScanStages (d k : ℕ) where
  previous : GaussianNumericalScanStages d k
  driverCharge : ℕ

/-- The body receives actual plan fields and never recomputes a selector.
Four explicit written denominators and all dispatched kernel values are shared.
Callback arithmetic and scalar copying retain their preceding R30 fees. -/
def generalFloorPlannedScanRun (d k s : ℕ) (P : GaussianFourierPrecisions) (E : ℕ)
    (source : Vector GaussianDyadicScalar (d + 1)) : GaussianPlannedScanStages d k :=
  let d1 := gaussianScanNatPow2 P.first
  let d2 := gaussianScanNatPow2 P.log
  let d3 := gaussianScanNatPow2 P.half
  let d4 := gaussianScanNatPow2 P.last
  let t1 := gaussianDriverCall k 2 [P.first, k] (gaussianScanDirectStorage P.first k)
  let t2 := gaussianDriverCall k 2 [P.log, k] (gaussianScanDirectStorage P.log k)
  let t3 := gaussianDriverCall k 2 [P.half, k] (gaussianScanDirectStorage P.half k)
  let t4 := gaussianDriverCall k 2 [P.last, k] (gaussianScanDirectStorage P.last k)
  let padded := gaussianDriverCall k 3 [d, k]
    (Vector.ofFn (fun j : Fin (2 ^ k) => if h : j.val < d + 1 then source[j.val] else (0, 0)))
  let first := gaussianDriverCall k 3 [d1.value, k]
    (gaussianFFTControlPositive d1.value k t1.value.table padded.value)
  let setup := gaussianDriverCall k 2 [P.first, s] (gaussianBinaryDefectSetup P.first s)
  let defects := gaussianDriverMap k first.value.binary.run.values
    (gaussianBinaryDefectCore setup.value.scale setup.value.dc)
  let us := gaussianDriverMap k defects.value (fun r => r.value.toNat)
  let logs := gaussianDriverCall k 3 [P.first, s, P.log, k]
    (gaussianControlLogArray P.first s P.log k us.value)
  let second := gaussianDriverCall k 3 [d2.value, k]
    (gaussianFFTControl d2.value k t2.value.table logs.value.values)
  let bins := gaussianDriverCall k 2 [k] (gaussianBinaryHalfBins k second.value.binary.run.values)
  let third := gaussianDriverCall k 3 [d3.value, k]
    (gaussianFFTControlPositive d3.value k t3.value.table bins.value.values)
  let bound := gaussianScanNatAdd s 2
  let samples := gaussianDriverMap k third.value.binary.run.values
    (fun z => gaussianScanSplitExp P.half z bound.value P.last)
  let sampleValues := gaussianDriverMap k samples.value (fun r => r.value)
  let fourth := gaussianDriverCall k 3 [d4.value, k]
    (gaussianFFTControl d4.value k t4.value.table sampleValues.value)
  let output := gaussianDriverCall k 4 [d, E, k] (show GaussianDyadicInput d from
    ⟨E, fun i => (fourth.value.binary.run.values[(Fin.ofNat (2 ^ k) i.val).val]).1,
      fun i => (fourth.value.binary.run.values[(Fin.ofNat (2 ^ k) i.val).val]).2⟩)
  let prepare := P.first + P.log + P.half + P.last + 4 +
    (∑ j : Fin (2 ^ k), (gaussianFFTMoveCharge k padded.value[j.val] +
      gaussianFFTMoveCharge k logs.value.values[j.val] + gaussianFFTMoveCharge k sampleValues.value[j.val]))
  let split := bound.charge + 8 * (k + P.half.size + P.last.size + bound.value.size + 16) +
    ∑ j : Fin (2 ^ k), (samples.value[j.val].charge + gaussianFFTMoveCharge k third.value.binary.run.values[j.val] +
      gaussianFFTMoveCharge k samples.value[j.val].value)
  let previous : GaussianNumericalScanStages d k :=
    ⟨⟨⟨first.value, second.value, third.value, fourth.value, output.value,
      setup.value.charge + (∑ j : Fin (2 ^ k), defects.value[j.val].charge) + bins.value.charge,
      prepare⟩, logs.value.charge⟩,
      split, t1.value.charge + t2.value.charge + t3.value.charge + t4.value.charge⟩
  let finish := gaussianDriverCall k 16 [d, k, s, E, P.first, P.log, P.half, P.last] previous
  ⟨finish.value, d1.charge + d2.charge + d3.charge + d4.charge +
    t1.charge + t2.charge + t3.charge + t4.charge + padded.charge + first.charge +
    setup.charge + defects.charge + us.charge + logs.charge + second.charge + bins.charge +
    third.charge + samples.charge + sampleValues.charge + fourth.charge + output.charge + finish.charge⟩

structure GaussianPlannedScanFiniteRun (d : ℕ) where
  previous : GaussianNumericalScanFiniteRun d
  planCharge : ℕ
  driverCharge : ℕ

/-- One plan supplies every runtime parameter, including both copies of E.
Only the actual output array and scalar fees survive the public boundary. -/
def generalFloorPlannedScanFiniteRun (d t : ℕ) (input : GaussianDyadicArray d) :
    GaussianPlannedScanFiniteRun d :=
  let plan := gaussianScanPublicPlan d t
  let p := plan.value
  let source := gaussianDriverCall p.k 2 [d, p.precisions.first, input.precision]
    (gaussianBinarySourceArray d p.precisions.first input)
  let r := generalFloorPlannedScanRun d p.k p.s p.precisions p.outputExponent source.value.values
  let stage := r.previous.previous.previous
  let erased := gaussianFFTControlErase stage
  let out := gaussianDriverCall p.k 3 [d, p.k, p.outputExponent]
    (gaussianBinaryExtract d p.k p.outputExponent stage.fourth.binary.run.values)
  let previous : GaussianNumericalScanFiniteRun d :=
    ⟨⟨⟨⟨out.value.output, source.value.charge, erased.kernel.fftCharge, stage.pointCharge, out.value.charge⟩,
      gaussianFFTControlStageCharge stage⟩, r.previous.previous.logCharge⟩,
      r.previous.splitCharge, r.previous.tableCharge⟩
  let finish := gaussianDriverCall p.k 16 [d, t, p.s, p.k, p.v, p.outputExponent] previous
  ⟨finish.value, plan.charge, source.charge + r.driverCharge + out.charge + finish.charge⟩

/-- R30 scans plus executed parameter selection and local driver transitions.
Logical local references remain distinct from a flat global-address machine. -/
def gaussianPlannedScanCharge {d : ℕ} (r : GaussianPlannedScanFiniteRun d) : ℕ :=
  gaussianNumericalSelectedCharge r.previous + r.planCharge + r.driverCharge

def gaussianPlannedScanOutput {d : ℕ} (r : GaussianPlannedScanFiniteRun d) : GaussianDyadicArray d :=
  gaussianNumericalScanOutput r.previous

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
