module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmeticModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! A shared, charged finite-output parameter selector. The trace records the
43 actual primitive results used to construct all eight output words. Fees
interpret this selected scan program, not the host evaluator or interpreter.
No FFT-length power or coefficient array is constructed by this selector. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure GaussianParameterValues where
  s : ℕ
  k : ℕ
  v : ℕ
  first : ℕ
  log : ℕ
  half : ℕ
  last : ℕ
  exponent : ℕ
  deriving Repr, DecidableEq

def GaussianParameterValues.precisions (p : GaussianParameterValues) : GaussianFourierPrecisions :=
  ⟨p.first, p.log, p.half, p.last⟩

/-- The literal old selectors and every returned field, including the exponent. -/
def gaussianParameterReference (d t : ℕ) : GaussianParameterValues :=
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let p := gaussianOptimizedPrecisions k s v
  ⟨s, k, v, p.first, p.log, p.half, p.last, p.last + k⟩

/-- Read the binary word and shift right once, retaining the copied result.
This is a declared scan primitive, not a claim about the host Nat library. -/
def gaussianScanNatHalf (x : ℕ) : GaussianScanResult ℕ :=
  ⟨Nat.shiftRight x 1, 2 * (x.size + 1)⟩

structure GaussianParameterScanTrace where
  value : GaussianParameterValues
  steps : List (GaussianScanResult ℕ)

/-- A static 43-call program. Doubles/triples reuse charged sums, and repeated
FFT-precision subexpressions reuse the same stored scalar results. The trace
is an execution/fee interpretation, not a second reference-selector run. -/
def gaussianParameterScanTrace (d t : ℕ) : GaussianParameterScanTrace :=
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
  let k0 := gaussianScanNatAdd 18 mm.value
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

def gaussianParameterCopyCharge (p : GaussianParameterValues) : ℕ :=
  8 * (p.s.size + p.k.size + p.v.size + p.first.size + p.log.size +
    p.half.size + p.last.size + p.exponent.size + 8)

/-- Only the same primitive trace supplies the returned value and fee. Static
control and copying all eight returned words are explicitly additional. -/
def gaussianParameterScan (d t : ℕ) : GaussianScanResult GaussianParameterValues :=
  let r := gaussianParameterScanTrace d t
  ⟨r.value, (r.steps.map GaussianScanResult.charge).sum +
    4 * r.steps.length + 32 + gaussianParameterCopyCharge r.value⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
