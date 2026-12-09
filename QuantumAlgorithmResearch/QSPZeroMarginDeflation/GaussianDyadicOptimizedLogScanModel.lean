module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmeticModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Actual fraction-free logarithms evaluated through the shared scan API.
The original production counters, loop control, initialization and value-copy
allowances are charged. Fee instrumentation, allocator/GC and peak lifetime
are separate; no old log is executed alongside this interpretation. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

/-- Inspect/control and copy the actual input/output records. Eight scans
allow scheduling, index tests and reads/writes; all six old fields are present. -/
def gaussianScanLogStepCopy (A D j : ℕ) (r out : GaussianLogIntegerState) : ℕ :=
  8 * (A.size + D.size + j.size +
    r.power.size + r.factorial.size + r.denominator.size + r.numerator.size +
    r.multiplications.size + r.additions.size +
    out.power.size + out.factorial.size + out.denominator.size + out.numerator.size +
    out.multiplications.size + out.additions.size + 8)

/-- Six genuine binary products and four paid additions execute each step.
No product is evaluated separately to determine the returned data or fee. -/
def gaussianScanLogLoop (A D : ℕ) : ℕ → GaussianScanResult GaussianLogIntegerState
  | 0 => ⟨⟨1, 1, 1, 0, 0, 0⟩, A.size + D.size + 8⟩
  | n + 1 =>
    let r := gaussianScanLogLoop A D n
    let index := gaussianScanNatAdd n 1
    let power := gaussianScanNatMul r.value.power A
    let factorial := gaussianScanNatMul index.value r.value.factorial
    let scale := gaussianScanNatMul index.value D
    let denominator := gaussianScanNatMul scale.value r.value.denominator
    let term := gaussianScanNatMul r.value.factorial power.value
    let scaled := gaussianScanNatMul scale.value r.value.numerator
    let numerator := gaussianScanNatAdd scaled.value term.value
    let muls := gaussianScanNatAdd r.value.multiplications 6
    let adds := gaussianScanNatAdd r.value.additions 1
    let out : GaussianLogIntegerState :=
      ⟨power.value, factorial.value, denominator.value, numerator.value, muls.value, adds.value⟩
    ⟨out, r.charge + index.charge + power.charge + factorial.charge + scale.charge +
      denominator.charge + term.charge + scaled.charge + numerator.charge + muls.charge + adds.charge +
      gaussianScanLogStepCopy A D index.value r.value out⟩

/-- Both loops, cutoff/scale generation, signed combination and final binary
division are interpreted using the same primitive interface. -/
def gaussianScanIntegerLog (e u b : ℕ) : GaussianScanResult GaussianCountedLogResult :=
  let m := gaussianScanNatSize u
  let me := gaussianScanNatAdd m.value e
  let me1 := gaussianScanNatAdd me.value 1
  let h := gaussianScanNatSize me1.value
  let s := gaussianScanNatAdd b 2
  let nh := gaussianScanNatAdd s.value h.value
  let n := gaussianScanNatAdd nh.value 2
  let D := gaussianScanNatPow2 m.value
  let A := gaussianScanNatSub D.value u
  let a := gaussianScanLogLoop A.value D.value n.value
  let c := gaussianScanLogLoop 1 2 n.value
  let mc := gaussianScanNatCast m.value
  let ec := gaussianScanNatCast e
  let w := gaussianScanIntSub mc.value ec.value
  let an := gaussianScanNatCast a.value.numerator
  let ad := gaussianScanNatCast a.value.denominator
  let cn := gaussianScanNatCast c.value.numerator
  let cd := gaussianScanNatCast c.value.denominator
  let ac := gaussianScanIntMul an.value cd.value
  let wc := gaussianScanIntMul w.value cn.value
  let wca := gaussianScanIntMul wc.value ad.value
  let neg := gaussianScanIntNeg ac.value
  let numerator := gaussianScanIntAdd neg.value wca.value
  let denominator := gaussianScanNatMul a.value.denominator c.value.denominator
  let scale := gaussianScanNatPow2 b
  let scaleCast := gaussianScanNatCast scale.value
  let scaled := gaussianScanIntMul scaleCast.value numerator.value
  let quotient := gaussianScanIntDiv scaled.value denominator.value
  let lm := gaussianScanNatAdd a.value.multiplications c.value.multiplications
  let muls := gaussianScanNatAdd lm.value 5
  let la := gaussianScanNatAdd a.value.additions c.value.additions
  let adds := gaussianScanNatAdd la.value 2
  let copy := 8 * (e.size + u.size + b.size + n.value.size +
    quotient.value.natAbs.size + muls.value.size + adds.value.size + 8)
  ⟨⟨(quotient.value, 0), n.value, ⟨muls.value, adds.value, 1⟩⟩,
    m.charge + me.charge + me1.charge + h.charge + s.charge + nh.charge + n.charge + D.charge + A.charge +
    a.charge + c.charge + mc.charge + ec.charge + w.charge + an.charge + ad.charge + cn.charge + cd.charge +
    ac.charge + wc.charge + wca.charge + neg.charge + numerator.charge + denominator.charge +
    scale.charge + scaleCast.charge + scaled.charge + quotient.charge + lm.charge + muls.charge +
    la.charge + adds.charge + copy⟩

structure GaussianScanLogArrayRun (m : ℕ) where
  values : Vector GaussianDyadicScalar m
  charge : ℕ

/-- Each scalar log is computed once. Array headers, explicit index/read/write
and input/output word scans are additional fees, not free coefficient lookup. -/
def gaussianScanLogArray (e b : ℕ) {m : ℕ} (us : Vector ℕ m) : GaussianScanLogArrayRun m :=
  let runs := us.map (fun u => gaussianScanIntegerLog e u b)
  ⟨runs.map (fun r => r.value.value), e.size + b.size + m.size + 8 +
    ∑ j : Fin m, (runs[j.val].charge + 8 * (j.val.size + e.size + b.size + us[j.val].size +
      runs[j.val].value.value.1.natAbs.size + runs[j.val].value.value.2.natAbs.size + 8))⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
