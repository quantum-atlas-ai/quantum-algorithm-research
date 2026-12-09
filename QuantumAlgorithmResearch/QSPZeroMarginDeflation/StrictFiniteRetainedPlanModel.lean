module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteFourierModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicParameterScanModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Actual charged natural selector for the strict zero-floor finite run.
No real logarithm, square root, coefficient mass or FFT-length array executes.
The returned scalar values are constructed by these same scan primitives. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

def strictFiniteRetainedPlanReference (d u t : ℕ) : GaussianParameterValues :=
  let k := strictGramUniformGrid d u (t+2)
  let v := t+(d+1).size+4
  let P := gaussianOptimizedPrecisions k u v
  ⟨u,k,v,P.first,P.log,P.half,P.last,P.last+k⟩

def strictFiniteRetainedPlanTrace (d u t : ℕ) : GaussianParameterScanTrace :=
  let d1 := gaussianScanNatAdd d 1
  let m := gaussianScanNatSize d1.value
  let mm := gaussianScanNatAdd m.value m.value
  let m4 := gaussianScanNatAdd mm.value mm.value
  let c0 := gaussianScanNatAdd m4.value u
  let c1 := gaussianScanNatAdd c0.value t
  let c := gaussianScanNatAdd c1.value 9
  let cs := gaussianScanNatSize c.value
  let u2 := gaussianScanNatAdd u 2
  let midpoint := gaussianScanNatHalf u2.value
  let k0 := gaussianScanNatAdd 18 m.value
  let k1 := gaussianScanNatAdd k0.value midpoint.value
  let k := gaussianScanNatAdd k1.value cs.value
  let v0 := gaussianScanNatAdd t m.value
  let v := gaussianScanNatAdd v0.value 4
  let u1 := gaussianScanNatAdd u 1
  let kk := gaussianScanNatAdd k.value k.value
  let kp1 := gaussianScanNatAdd k.value 1
  let ks := gaussianScanNatSize kp1.value
  let uu := gaussianScanNatAdd u1.value u1.value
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
  let e := gaussianScanNatAdd b.value k.value
  ⟨⟨u,k.value,v.value,a.value,q.value,hc.value,b.value,e.value⟩,
    [d1,m,mm,m4,c0,c1,c,cs,u2,midpoint,k0,k1,k,v0,v,u1,
      kk,kp1,ks,uu,b0,b1,b2,b,h0,halfTarget,up2,us,r0,r1,r2,r,
      q0,q1,q2,q,w0,w,a0,a1,a,hc0,hc,e]⟩

/-- Static scalar control and eight returned-word copies are paid separately. -/
def strictFiniteRetainedPlan (d u t : ℕ) : GaussianScanResult GaussianParameterValues :=
  let r := strictFiniteRetainedPlanTrace d u t
  ⟨r.value,(r.steps.map GaussianScanResult.charge).sum +
    4*r.steps.length+32+gaussianParameterCopyCharge r.value⟩

def strictFiniteRetainedA (d u t : ℕ) : ℕ :=
  strictGramUniformGrid d u (t+2)+u+(t+(d+1).size+4)+16

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
