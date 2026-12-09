import QuantumAlgorithmResearch.QSPZeroMarginDeflation.PaidFiniteRatioPlanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRetainedModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpLoopLifetimeModel
set_option backward.isDefEq.respectTransparency false
/-! The actual strict zero-floor ratio producer owns its nineteen declared scans.
No canonical-complement ledger, ideal product, real selector, caller work budget
or reference-ratio evaluator supplies its numeric values. These fees exclude
observer/host evaluation, unlisted address/descriptor/allocator work and heap. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

/-- Execute the signed subtraction and copy the other component once. -/
def paidFiniteRatioNegConj (x : GaussianDyadicScalar) : GaussianScanResult GaussianDyadicScalar :=
  let re := gaussianScanIntSub 0 x.1
  ⟨(re.value,x.2),re.charge+x.2.natAbs.size+1⟩

structure PaidFiniteRatioView (d k : ℕ) where
  plan : GaussianScanResult GaussianParameterValues
  previous : StrictFiniteRatioRun d k
  output : GaussianDyadicArray d
  ledger : DegreeRetainedScanView (StrictFiniteRatioRun d k)
  entries : List ℕ

/-- This producer owns the first three stages, negative-conjugate inputs,
finite exponentials, exact binary complex products and fourth transform. -/
def paidFiniteRatioRun (d u t : ℕ) (input : GaussianDyadicArray d) :
    PaidFiniteRatioView d (paidFiniteRatioPlan d u t).value.k :=
  let plan := paidFiniteRatioPlan d u t
  let p := plan.value
  let k := p.k
  let count := (2:ℕ)^k
  let firstDen := (2:ℕ)^p.first
  let logDen := (2:ℕ)^p.log
  let halfDen := (2:ℕ)^p.half
  let sampleScale := gaussianScanNatAdd p.first p.last
  let lastDen := (2:ℕ)^sampleScale.value
  let logScale := gaussianScanNatAdd p.first p.first
  let splitBound := gaussianScanNatAdd p.s 2
  let dc := (2:ℤ)^logScale.value
  let setupCharge := (k+1)+(p.first+1)+(p.log+1)+(p.half+1)+(p.last+1)+(sampleScale.value+1)+
    (logScale.value+1)+logScale.charge+splitBound.charge+sampleScale.charge+32
  let source := gaussianBinarySourceArray d p.first input
  let table1 := gaussianTableExpStorage p.first k
  let table2 := gaussianTableExpStorage p.log k
  let table3 := gaussianTableExpStorage p.half k
  let table4 := gaussianTableExpStorage sampleScale.value k
  let padding := gaussianBoundaryPad d count source.values
  let first := gaussianFFTPrimitiveLivePositive firstDen k table1.previous.previous.previous padding.values
  let firstData := first.previous.previous.binary.run
  let defectRuns := firstData.values.map (gaussianDefectCoreLive 1 dc)
  let defects := defectRuns.map (fun x => x.previous)
  let copies := defects.map (fun x => gaussianScanIntToNat x.value)
  let us := copies.map (fun x => x.value)
  let logs := strictFiniteRetainedLogArray logScale.value p.log us
  let logValues := logs.2.previous.values
  let copyCharge := count.size+8+∑ j : Fin (2^k),
    (copies[j.val].charge+8*(j.val.size+defects[j.val].value.natAbs.size+us[j.val].size+8))
  let second := gaussianFFTPrimitiveLive logDen k table2.previous.previous.previous logValues
  let secondData := second.previous.previous.binary.run
  let bins := gaussianBinaryHalfBins k secondData.values
  let third := gaussianFFTPrimitiveLivePositive halfDen k table3.previous.previous.previous bins.values
  let thirdData := third.previous.previous.binary.run
  let negativeRuns := thirdData.values.map paidFiniteRatioNegConj
  let negativeValues := negativeRuns.map (fun x => x.value)
  let negativeCharge := count.size+8+∑ j : Fin (2^k),
    (negativeRuns[j.val].charge+8*(j.val.size+
      thirdData.values[j.val].1.natAbs.size+thirdData.values[j.val].2.natAbs.size+
      negativeValues[j.val].1.natAbs.size+negativeValues[j.val].2.natAbs.size+8))
  let samples := gaussianExpLiveSplitArray p.half splitBound.value p.last negativeValues
  let control := samples.previous
  let assembly := control.previous
  let reduction := assembly.previous
  let pi := reduction.previous
  let exp := pi.previous
  let split := exp.previous
  let productRuns := Vector.ofFn (fun j : Fin (2^k) =>
    gaussianScanComplexMulLive firstData.values[j.val] split.values[j.val])
  let productValues := productRuns.map (fun x => x.previous.value)
  let productCharge := count.size+8+∑ j : Fin (2^k),
    (productRuns[j.val].previous.charge+8*(j.val.size+
      firstData.values[j.val].1.natAbs.size+firstData.values[j.val].2.natAbs.size+
      split.values[j.val].1.natAbs.size+split.values[j.val].2.natAbs.size+
      productValues[j.val].1.natAbs.size+productValues[j.val].2.natAbs.size+8))
  let fourth := gaussianFFTPrimitiveLive lastDen k table4.previous.previous.previous productValues
  let fourthData := fourth.previous.previous.binary.run
  let extracted := gaussianBinaryExtract d k p.exponent fourthData.values
  let sealed := gaussianBoundarySeal extracted.output
  let logRun : StrictFiniteLogRun k := ⟨p.first,firstData,defects,logs.1,logValues⟩
  let halfRun : StrictFiniteHalfRun k := ⟨p.log,p.half,logRun,secondData,bins.values,thirdData⟩
  let previous : StrictFiniteRatioRun d k :=
    ⟨p.last,sampleScale.value,halfRun,split.values,productValues,fourthData,extracted.output⟩
  let fftCharge := first.previous.previous.binary.charge+second.previous.previous.binary.charge+
    third.previous.previous.binary.charge+fourth.previous.previous.binary.charge
  let fftControl := first.previous.previous.controlCharge+second.previous.previous.controlCharge+
    third.previous.previous.controlCharge+fourth.previous.previous.controlCharge
  let pointCharge := (∑ j : Fin (2^k),defects[j.val].charge)+bins.charge
  let moveCharge := p.first+p.log+p.half+sampleScale.value+4+∑ j : Fin (2^k),
    (gaussianFFTMoveCharge k padding.values[j.val]+gaussianFFTMoveCharge k logValues[j.val]+
      gaussianFFTMoveCharge k productValues[j.val])
  let boundaryCharge := padding.charge+copyCharge+moveCharge
  let logCharge := logs.2.previous.charge
  let piCharge := pi.piCharge+table1.previous.previous.piCharge+table2.previous.previous.piCharge+
    table3.previous.previous.piCharge+table4.previous.previous.piCharge
  let tableCharge := table1.previous.tableCharge+table2.previous.tableCharge+
    table3.previous.tableCharge+table4.previous.tableCharge
  let selected := plan.charge+source.charge+setupCharge+fftCharge+extracted.charge+sealed.charge
  let pointControl := pointCharge+negativeCharge+productCharge+fftControl+boundaryCharge
  let splitCharge := split.charge+exp.extraCharge
  let algebra := piCharge+reduction.reductionCharge+assembly.assemblyCharge+control.setupCharge
  let ledger : DegreeRetainedScanView _ :=
    ⟨previous,selected,pointControl,logCharge,splitCharge,algebra,tableCharge,
      selected+pointControl+logCharge+splitCharge+algebra+tableCharge⟩
  let entries := [plan.charge,source.charge,setupCharge,fftCharge,extracted.charge,sealed.charge,
    pointCharge,negativeCharge,productCharge,fftControl,boundaryCharge,logCharge,split.charge,exp.extraCharge,piCharge,
    reduction.reductionCharge,assembly.assemblyCharge,control.setupCharge,tableCharge]
  ⟨plan,previous,sealed.value,ledger,entries⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
