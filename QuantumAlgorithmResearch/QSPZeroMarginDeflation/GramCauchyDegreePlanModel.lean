import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyDegreeGridModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicParameterScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSetupLiveModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOuterSetupLifetimeModel
set_option backward.isDefEq.respectTransparency false
/-! Actual paid integer parameters drive one complete prepared numerical run.
The reference eight words never execute alongside the paid plan. The selected
fee explicitly omits other retained nonlinear/control fees and is not total time. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

def gramCauchyDegreePlanValues (d t : ℕ) : GaussianParameterValues :=
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let p := gaussianOptimizedPrecisions k s v
  ⟨s, k, v, p.first, p.log, p.half, p.last, p.last + k⟩


def gramCauchyDegreePlanTrace (d t : ℕ) : GaussianParameterScanTrace :=
  let d1 := gaussianScanNatAdd d 1
  let m := gaussianScanNatSize d1.value
  let s := gaussianScanNatAdd t 5
  let mm := gaussianScanNatAdd m.value m.value
  let mmm := gaussianScanNatAdd mm.value m.value
  let c0 := gaussianScanNatAdd mmm.value s.value
  let c := gaussianScanNatAdd c0.value 4
  let cs := gaussianScanNatSize c.value
  let s1 := gaussianScanNatAdd s.value 1
  let ceiling := gaussianScanNatHalf s1.value
  let k0 := gaussianScanNatAdd 18 m.value
  let k1 := gaussianScanNatAdd k0.value ceiling.value
  let k := gaussianScanNatAdd k1.value cs.value
  let v0 := gaussianScanNatAdd s.value m.value
  let v := gaussianScanNatAdd v0.value 2
  let kk := gaussianScanNatAdd k.value k.value
  let kp1 := gaussianScanNatAdd k.value 1
  let ks := gaussianScanNatSize kp1.value
  let ss := gaussianScanNatAdd s1.value s1.value
  let b0 := gaussianScanNatAdd kk.value v.value
  let b1 := gaussianScanNatAdd b0.value ks.value
  let b2 := gaussianScanNatAdd b1.value ss.value
  let b := gaussianScanNatAdd b2.value 4
  let u0 := gaussianScanNatAdd b.value ss.value
  let u := gaussianScanNatAdd u0.value 3
  let sp2 := gaussianScanNatAdd s1.value 1
  let bs := gaussianScanNatSize sp2.value
  let r0 := gaussianScanNatAdd kk.value u.value
  let r1 := gaussianScanNatAdd r0.value ks.value
  let r2 := gaussianScanNatAdd r1.value bs.value
  let r := gaussianScanNatAdd r2.value 2
  let q0 := gaussianScanNatAdd kk.value r.value
  let q1 := gaussianScanNatAdd q0.value ks.value
  let q2 := gaussianScanNatAdd q1.value bs.value
  let q := gaussianScanNatAdd q2.value 2
  let w0 := gaussianScanNatAdd s.value q.value
  let w := gaussianScanNatAdd w0.value 6
  let a0 := gaussianScanNatAdd kk.value w.value
  let a1 := gaussianScanNatAdd a0.value ks.value
  let a := gaussianScanNatAdd a1.value 4
  let h0 := gaussianScanNatAdd q.value k.value
  let h := gaussianScanNatAdd h0.value 1
  let e := gaussianScanNatAdd b.value k.value
  ⟨⟨s.value, k.value, v.value, a.value, q.value, h.value, b.value, e.value⟩,
    [d1, m, s, mm, mmm, c0, c, cs, s1, ceiling, k0, k1, k, v0, v,
     kk, kp1, ks, ss, b0, b1, b2, b, u0, u, sp2, bs, r0, r1, r2, r,
     q0, q1, q2, q, w0, w, a0, a1, a, h0, h, e]⟩


def gramCauchyDegreePlan (d t : ℕ) : GaussianScanResult GaussianParameterValues :=
  let r := gramCauchyDegreePlanTrace d t
  ⟨r.value, (r.steps.map GaussianScanResult.charge).sum +
    4 * r.steps.length + 32 + gaussianParameterCopyCharge r.value⟩

/-- The actual charged plan, one paid source conversion and the full prepared
consumer, retaining every previous field. No old producer supplies values. -/
def gramCauchyDegreePreparedRun (d t : ℕ) (input : GaussianDyadicArray d) :=
  let plan := gramCauchyDegreePlan d t
  let source := gaussianBinarySourceArray d plan.value.first input
  let run := generalFloorPreparedSetupLiveRun d plan.value source.values
  (plan, source, run)

/-- Structural projection of all four actual FFT/control records. Its index is
the paid plan's actual k, not an unproved replacement by the reference k. -/
def gramCauchyDegreePreparedStages (d t : ℕ) (input : GaussianDyadicArray d) :
    GaussianFFTControlStages d (gramCauchyDegreePlan d t).value.k :=
  let r := gramCauchyDegreePreparedRun d t input
  r.2.2.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages

/-- Add exactly the paid parameter plan, source, outer setup and these four
binary FFT fees; other retained charges and all-stage peak remain outside. -/
def gramCauchyDegreePreparedSelectedCharge (d t : ℕ) (input : GaussianDyadicArray d) : ℕ :=
  let r := gramCauchyDegreePreparedRun d t input
  r.1.charge + r.2.1.charge + r.2.2.setupCharge +
    (gaussianFFTControlErase (gramCauchyDegreePreparedStages d t input)).kernel.fftCharge

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
