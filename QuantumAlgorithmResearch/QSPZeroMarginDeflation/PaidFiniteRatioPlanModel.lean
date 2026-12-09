import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicParameterScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRatioModel
set_option backward.isDefEq.respectTransparency false
/-! An actual paid natural selector for the existing strict finite ratio.
Every selected parameter is supplied by a charged add/size/half child. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

def paidFiniteRatioPlanReference (d u t : ℕ) : GaussianParameterValues :=
  let k := strictFiniteRatioGrid d u t
  let w := (t+2)+2*(u+1)+4
  let P := gaussianOptimizedPrecisions k u w
  ⟨u,k,w,P.first,P.log,P.half,P.last,P.first+P.last+k⟩

def paidFiniteRatioPlanTrace (d u t : ℕ) : GaussianParameterScanTrace :=
  let d1 := gaussianScanNatAdd d 1
  let m := gaussianScanNatSize d1.value
  let mm := gaussianScanNatAdd m.value m.value
  let m3 := gaussianScanNatAdd mm.value m.value
  let utwice := gaussianScanNatAdd u u
  let c0 := gaussianScanNatAdd m3.value utwice.value
  let c1 := gaussianScanNatAdd c0.value t
  let cc := gaussianScanNatAdd c1.value 15
  let cs := gaussianScanNatSize cc.value
  let u2 := gaussianScanNatAdd u 2
  let midpoint := gaussianScanNatHalf u2.value
  let k0 := gaussianScanNatAdd 18 m.value
  let k1 := gaussianScanNatAdd k0.value midpoint.value
  let k := gaussianScanNatAdd k1.value cs.value
  let u1 := gaussianScanNatAdd u 1
  let uu := gaussianScanNatAdd u1.value u1.value
  let v0 := gaussianScanNatAdd t 2
  let v1 := gaussianScanNatAdd v0.value uu.value
  let v := gaussianScanNatAdd v1.value 4
  let kk := gaussianScanNatAdd k.value k.value
  let kp1 := gaussianScanNatAdd k.value 1
  let ks := gaussianScanNatSize kp1.value
  let b0 := gaussianScanNatAdd kk.value v.value
  let b1 := gaussianScanNatAdd b0.value ks.value
  let b2 := gaussianScanNatAdd b1.value uu.value
  let b := gaussianScanNatAdd b2.value 4
  let h0 := gaussianScanNatAdd b.value uu.value
  let halfTarget := gaussianScanNatAdd h0.value 3
  let up2 := gaussianScanNatAdd u1.value 1
  let us := gaussianScanNatSize up2.value
  let r0 := gaussianScanNatAdd kk.value halfTarget.value
  let r1 := gaussianScanNatAdd r0.value ks.value
  let r2 := gaussianScanNatAdd r1.value us.value
  let r := gaussianScanNatAdd r2.value 2
  let q0 := gaussianScanNatAdd kk.value r.value
  let q1 := gaussianScanNatAdd q0.value ks.value
  let q2 := gaussianScanNatAdd q1.value us.value
  let q := gaussianScanNatAdd q2.value 2
  let w0 := gaussianScanNatAdd u q.value
  let w := gaussianScanNatAdd w0.value 6
  let a0 := gaussianScanNatAdd kk.value w.value
  let a1 := gaussianScanNatAdd a0.value ks.value
  let a := gaussianScanNatAdd a1.value 4
  let hc0 := gaussianScanNatAdd q.value k.value
  let hc := gaussianScanNatAdd hc0.value 1
  let sample := gaussianScanNatAdd a.value b.value
  let exponent := gaussianScanNatAdd sample.value k.value
  ⟨⟨u,k.value,v.value,a.value,q.value,hc.value,b.value,exponent.value⟩,
    [d1,m,mm,m3,utwice,c0,c1,cc,cs,u2,midpoint,k0,k1,k,u1,uu,v0,v1,v,kk,kp1,ks,
      b0,b1,b2,b,h0,halfTarget,up2,us,r0,r1,r2,r,q0,q1,q2,q,w0,w,a0,a1,a,hc0,hc,sample,exponent]⟩

def paidFiniteRatioPlan (d u t : ℕ) : GaussianScanResult GaussianParameterValues :=
  let r := paidFiniteRatioPlanTrace d u t
  ⟨r.value,(r.steps.map GaussianScanResult.charge).sum+4*r.steps.length+32+gaussianParameterCopyCharge r.value⟩

def paidFiniteRatioA (d u t : ℕ) : ℕ := 8*(strictFiniteRatioGrid d u t+u+t+18)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
