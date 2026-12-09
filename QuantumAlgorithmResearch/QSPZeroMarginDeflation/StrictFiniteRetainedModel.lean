import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRetainedPlanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableExpLifetimePipelineModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeRetainedScansModel
set_option backward.isDefEq.respectTransparency false
/-! One charged zero-floor execution supplies the actual finite array and all
seventeen declared scan fees. No old finite producer supplies values beside it.
Fees do not include evaluating the observer, host evaluation, arbitrary heap
addresses, allocator/GC or a complete machine-lifetime model. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

/-- Retain scalar logs as well as their array summary, without recomputing them. -/
def strictFiniteRetainedLogArray (e b : ℕ) {m : ℕ} (us : Vector ℕ m) :
    Vector (GaussianPrimitiveLiveRun (GaussianScanResult GaussianCountedLogResult)) m ×
      GaussianPrimitiveLiveRun (GaussianScanLogArrayRun m) :=
  let runs := us.map (fun u => gaussianIntegerLogLive e u b)
  let previous : GaussianScanLogArrayRun m :=
    ⟨runs.map (fun r => r.previous.value.value), e.size+b.size+m.size+8+
      ∑ j : Fin m, (runs[j.val].previous.charge+8*(j.val.size+e.size+b.size+us[j.val].size+
        runs[j.val].previous.value.value.1.natAbs.size+runs[j.val].previous.value.value.2.natAbs.size+8))⟩
  (runs,⟨previous,Finset.univ.sup (fun j : Fin m => runs[j.val].peak)⟩)

structure StrictFiniteRetainedView (d k : ℕ) where
  plan : GaussianScanResult GaussianParameterValues
  previous : StrictFiniteFourierRun d k
  output : GaussianDyadicArray d
  ledger : DegreeRetainedScanView (StrictFiniteFourierRun d k)
  entries : List ℕ

/-- All numeric stages are supplied by their own charged children. In particular,
DC is exactly 2^(2a), scale is one, and log exponent is exactly 2a. -/
def strictFiniteRetainedRun (d u t : ℕ) (input : GaussianDyadicArray d) :
    StrictFiniteRetainedView d (strictFiniteRetainedPlan d u t).value.k :=
  let plan := strictFiniteRetainedPlan d u t
  let p := plan.value
  let k := p.k
  let count := (2:ℕ)^k
  let firstDen := (2:ℕ)^p.first
  let logDen := (2:ℕ)^p.log
  let halfDen := (2:ℕ)^p.half
  let lastDen := (2:ℕ)^p.last
  let logScale := gaussianScanNatAdd p.first p.first
  let splitBound := gaussianScanNatAdd p.s 2
  let dc := (2:ℤ)^logScale.value
  let setupCharge := (k+1)+(p.first+1)+(p.log+1)+(p.half+1)+(p.last+1)+
    (logScale.value+1)+logScale.charge+splitBound.charge+32
  let source := gaussianBinarySourceArray d p.first input
  let table1 := gaussianTableExpStorage p.first k
  let table2 := gaussianTableExpStorage p.log k
  let table3 := gaussianTableExpStorage p.half k
  let table4 := gaussianTableExpStorage p.last k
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
  let samples := gaussianExpLiveSplitArray p.half splitBound.value p.last thirdData.values
  let control := samples.previous
  let assembly := control.previous
  let reduction := assembly.previous
  let pi := reduction.previous
  let exp := pi.previous
  let split := exp.previous
  let fourth := gaussianFFTPrimitiveLive lastDen k table4.previous.previous.previous split.values
  let fourthData := fourth.previous.previous.binary.run
  let extracted := gaussianBinaryExtract d k p.exponent fourthData.values
  let sealed := gaussianBoundarySeal extracted.output
  let logRun : StrictFiniteLogRun k := ⟨p.first,firstData,defects,logs.1,logValues⟩
  let halfRun : StrictFiniteHalfRun k := ⟨p.log,p.half,logRun,secondData,bins.values,thirdData⟩
  let previous : StrictFiniteFourierRun d k :=
    ⟨p.precisions,halfRun,split.values,fourthData,gaussianArrayInput extracted.output⟩
  let fftCharge := first.previous.previous.binary.charge+second.previous.previous.binary.charge+
    third.previous.previous.binary.charge+fourth.previous.previous.binary.charge
  let fftControl := first.previous.previous.controlCharge+second.previous.previous.controlCharge+
    third.previous.previous.controlCharge+fourth.previous.previous.controlCharge
  let pointCharge := (∑ j : Fin (2^k),defects[j.val].charge)+bins.charge
  let moveCharge := p.first+p.log+p.half+p.last+4+∑ j : Fin (2^k),
    (gaussianFFTMoveCharge k padding.values[j.val]+gaussianFFTMoveCharge k logValues[j.val]+
      gaussianFFTMoveCharge k split.values[j.val])
  let boundaryCharge := padding.charge+copyCharge+moveCharge
  let logCharge := logs.2.previous.charge
  let piCharge := pi.piCharge+table1.previous.previous.piCharge+table2.previous.previous.piCharge+
    table3.previous.previous.piCharge+table4.previous.previous.piCharge
  let tableCharge := table1.previous.tableCharge+table2.previous.tableCharge+
    table3.previous.tableCharge+table4.previous.tableCharge
  let selected := plan.charge+source.charge+setupCharge+fftCharge+extracted.charge+sealed.charge
  let pointControl := pointCharge+fftControl+boundaryCharge
  let splitCharge := split.charge+exp.extraCharge
  let algebra := piCharge+reduction.reductionCharge+assembly.assemblyCharge+control.setupCharge
  let ledger : DegreeRetainedScanView _ :=
    ⟨previous,selected,pointControl,logCharge,splitCharge,algebra,tableCharge,
      selected+pointControl+logCharge+splitCharge+algebra+tableCharge⟩
  let entries := [plan.charge,source.charge,setupCharge,fftCharge,extracted.charge,sealed.charge,
    pointCharge,fftControl,boundaryCharge,logCharge,split.charge,exp.extraCharge,piCharge,
    reduction.reductionCharge,assembly.assemblyCharge,control.setupCharge,tableCharge]
  ⟨plan,previous,sealed.value,ledger,entries⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
