module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmeticModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Executed public parameter selection. Fees describe declared binary scans;
the fee interpreter and the host runtime are outside the production semantics.
No table, power of two, or FFT array is constructed here. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

/-- A declared one-bit right shift, reading and writing the binary operand. -/
def gaussianScanNatHalf (x : ℕ) : GaussianScanResult ℕ :=
  ⟨x >>> 1, x.size + 1⟩

/-- Shared pieces of FFT precision selection; every addition is scanned. -/
def gaussianScanPlanFFT (twiceK kSize boundSize target : ℕ) : GaussianScanResult ℕ :=
  let a := gaussianScanNatAdd twiceK target
  let b := gaussianScanNatAdd a.value kSize
  let c := gaussianScanNatAdd b.value boundSize
  let e := gaussianScanNatAdd c.value 2
  ⟨e.value, a.charge + b.charge + c.charge + e.charge⟩

/-- Shared scanned arithmetic supplies all four actual precision fields. -/
def gaussianScanOptimizedPrecisions (k s v : ℕ) : GaussianScanResult GaussianFourierPrecisions :=
  let kk := gaussianScanNatAdd k k
  let k1 := gaussianScanNatAdd k 1
  let ks := gaussianScanNatSize k1.value
  let s1 := gaussianScanNatAdd s 1
  let ss := gaussianScanNatAdd s1.value s1.value
  let s2 := gaussianScanNatAdd s1.value 1
  let sz := gaussianScanNatSize s2.value
  let a := gaussianScanNatAdd kk.value v
  let c := gaussianScanNatAdd a.value ks.value
  let e := gaussianScanNatAdd c.value ss.value
  let b := gaussianScanNatAdd e.value 4
  let u0 := gaussianScanNatAdd b.value ss.value
  let u := gaussianScanNatAdd u0.value 3
  let r := gaussianScanPlanFFT kk.value ks.value sz.value u.value
  let q := gaussianScanPlanFFT kk.value ks.value sz.value r.value
  let f0 := gaussianScanNatAdd s q.value
  let f1 := gaussianScanNatAdd f0.value 6
  let first := gaussianScanPlanFFT kk.value ks.value 2 f1.value
  let h0 := gaussianScanNatAdd q.value k
  let half := gaussianScanNatAdd h0.value 1
  ⟨⟨first.value, q.value, half.value, b.value⟩,
    kk.charge + k1.charge + ks.charge + s1.charge + ss.charge + s2.charge + sz.charge +
    a.charge + c.charge + e.charge + b.charge + u0.charge + u.charge + r.charge +
    q.charge + f0.charge + f1.charge + first.charge + h0.charge + half.charge⟩

/-- Actual fields consumed by the subsequent generic numerical body. -/
structure GaussianPublicPlan where
  s : ℕ
  k : ℕ
  v : ℕ
  precisions : GaussianFourierPrecisions
  outputExponent : ℕ

/-- Select the public grid and precisions once, exclusively from scan outputs. -/
def gaussianScanPublicPlan (d t : ℕ) : GaussianScanResult GaussianPublicPlan :=
  let s := gaussianScanNatAdd t 5
  let d1 := gaussianScanNatAdd d 1
  let m := gaussianScanNatSize d1.value
  let mm := gaussianScanNatAdd m.value m.value
  let mmm := gaussianScanNatAdd mm.value m.value
  let s1 := gaussianScanNatAdd s.value 1
  let half := gaussianScanNatHalf s1.value
  let z0 := gaussianScanNatAdd mmm.value s.value
  let z1 := gaussianScanNatAdd z0.value 4
  let z := gaussianScanNatSize z1.value
  let k0 := gaussianScanNatAdd 18 mm.value
  let k1 := gaussianScanNatAdd k0.value half.value
  let k := gaussianScanNatAdd k1.value z.value
  let v0 := gaussianScanNatAdd s.value m.value
  let v := gaussianScanNatAdd v0.value 2
  let p := gaussianScanOptimizedPrecisions k.value s.value v.value
  let out := gaussianScanNatAdd p.value.last k.value
  ⟨⟨s.value, k.value, v.value, p.value, out.value⟩,
    s.charge + d1.charge + m.charge + mm.charge + mmm.charge + s1.charge + half.charge +
    z0.charge + z1.charge + z.charge + k0.charge + k1.charge + k.charge +
    v0.charge + v.charge + p.charge + out.charge⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
