module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicLogLoopLifetimeModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! A complete scalar logarithm using live loops and live final radix calls.
Sequence nodes retain completed numerical result slots, not future results.
The same values build the old scan record. Numerical state/counter slots and
radix frames are counted; fee/peak instrumentation, global pointers/capacity
and declared scan-internal scratch remain outside the measured scope. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- The old signed product and its copied output use the one live radix call. -/
def gaussianScanIntMulLive (x y : ℤ) : GaussianPrimitiveLiveRun (GaussianScanResult ℤ) :=
  let r := gaussianSignedMulLive x y
  let out : GaussianScanResult ℤ := ⟨r.previous.value, r.previous.charge + r.previous.value.natAbs.size + 1⟩
  ⟨out, max r.peak (r.previous.value.natAbs.size + out.value.natAbs.size + 2)⟩

def gaussianScanIntDivLive (x : ℤ) (D : ℕ) : GaussianPrimitiveLiveRun (GaussianScanResult ℤ) :=
  let r := gaussianSignedDivisionLive x D
  let out : GaussianScanResult ℤ :=
    ⟨r.previous.value.quotient, r.previous.charge + r.previous.value.quotient.natAbs.size + 1⟩
  ⟨out, max r.peak (r.previous.value.quotient.natAbs.size + out.value.natAbs.size + 2)⟩

/-- A pair gives the completed result's retained slots and its local peak. -/
def gaussianNumericSequencePeak : List (ℕ × ℕ) → ℕ
  | [] => 0
  | x :: xs => max x.2 (x.1 + gaussianNumericSequencePeak xs)

def gaussianLogResultWords (r : GaussianCountedLogResult) : ℕ :=
  r.value.1.natAbs.size + r.value.2.natAbs.size + r.terms.size +
    r.arithmetic.multiplications.size + r.arithmetic.additions.size + r.arithmetic.divisions.size + 6

def gaussianIntegerLogLive (e u b : ℕ) : GaussianPrimitiveLiveRun (GaussianScanResult GaussianCountedLogResult) :=
  let m := gaussianScanNatSize u
  let me := gaussianScanNatAdd m.value e
  let me1 := gaussianScanNatAdd me.value 1
  let h := gaussianScanNatSize me1.value
  let s := gaussianScanNatAdd b 2
  let nh := gaussianScanNatAdd s.value h.value
  let n := gaussianScanNatAdd nh.value 2
  let D := gaussianScanNatPow2 m.value
  let A := gaussianScanNatSub D.value u
  let a := gaussianLogLoopLive A.value D.value n.value
  let c := gaussianLogLoopLive 1 2 n.value
  let mc := gaussianScanNatCast m.value
  let ec := gaussianScanNatCast e
  let w := gaussianScanIntSub mc.value ec.value
  let an := gaussianScanNatCast a.previous.value.numerator
  let ad := gaussianScanNatCast a.previous.value.denominator
  let cn := gaussianScanNatCast c.previous.value.numerator
  let cd := gaussianScanNatCast c.previous.value.denominator
  let ac := gaussianScanIntMulLive an.value cd.value
  let wc := gaussianScanIntMulLive w.value cn.value
  let wca := gaussianScanIntMulLive wc.previous.value ad.value
  let neg := gaussianScanIntNeg ac.previous.value
  let numerator := gaussianScanIntAdd neg.value wca.previous.value
  let denominator := gaussianScanNatMulLive a.previous.value.denominator c.previous.value.denominator
  let scale := gaussianScanNatPow2 b
  let scaleCast := gaussianScanNatCast scale.value
  let scaled := gaussianScanIntMulLive scaleCast.value numerator.value
  let quotient := gaussianScanIntDivLive scaled.previous.value denominator.previous.value
  let lm := gaussianScanNatAdd a.previous.value.multiplications c.previous.value.multiplications
  let muls := gaussianScanNatAdd lm.value 5
  let la := gaussianScanNatAdd a.previous.value.additions c.previous.value.additions
  let adds := gaussianScanNatAdd la.value 2
  let copy := 8 * (e.size + u.size + b.size + n.value.size +
    quotient.previous.value.natAbs.size + muls.value.size + adds.value.size + 8)
  let previous : GaussianScanResult GaussianCountedLogResult := ⟨⟨(quotient.previous.value, 0), n.value, ⟨muls.value, adds.value, 1⟩⟩,
    m.charge + me.charge + me1.charge + h.charge + s.charge + nh.charge + n.charge + D.charge + A.charge +
    a.previous.charge + c.previous.charge + mc.charge + ec.charge + w.charge + an.charge + ad.charge + cn.charge + cd.charge +
    ac.previous.charge + wc.previous.charge + wca.previous.charge + neg.charge + numerator.charge + denominator.previous.charge +
    scale.charge + scaleCast.charge + scaled.previous.charge + quotient.previous.charge + lm.charge + muls.charge +
    la.charge + adds.charge + copy⟩
  let nodes := [
    (m.value.size + 1, m.value.size + 1),
    (me.value.size + 1, me.value.size + 1),
    (me1.value.size + 1, me1.value.size + 1),
    (h.value.size + 1, h.value.size + 1),
    (s.value.size + 1, s.value.size + 1),
    (nh.value.size + 1, nh.value.size + 1),
    (n.value.size + 1, n.value.size + 1),
    (D.value.size + 1, D.value.size + 1),
    (A.value.size + 1, A.value.size + 1),
    (gaussianLogStateWords a.previous.value, a.peak),
    (gaussianLogStateWords c.previous.value, c.peak),
    (mc.value.natAbs.size + 1, mc.value.natAbs.size + 1),
    (ec.value.natAbs.size + 1, ec.value.natAbs.size + 1),
    (w.value.natAbs.size + 1, w.value.natAbs.size + 1),
    (an.value.natAbs.size + 1, an.value.natAbs.size + 1),
    (ad.value.natAbs.size + 1, ad.value.natAbs.size + 1),
    (cn.value.natAbs.size + 1, cn.value.natAbs.size + 1),
    (cd.value.natAbs.size + 1, cd.value.natAbs.size + 1),
    (ac.previous.value.natAbs.size + 1, ac.peak),
    (wc.previous.value.natAbs.size + 1, wc.peak),
    (wca.previous.value.natAbs.size + 1, wca.peak),
    (neg.value.natAbs.size + 1, neg.value.natAbs.size + 1),
    (numerator.value.natAbs.size + 1, numerator.value.natAbs.size + 1),
    (denominator.previous.value.size + 1, denominator.peak),
    (scale.value.size + 1, scale.value.size + 1),
    (scaleCast.value.natAbs.size + 1, scaleCast.value.natAbs.size + 1),
    (scaled.previous.value.natAbs.size + 1, scaled.peak),
    (quotient.previous.value.natAbs.size + 1, quotient.peak),
    (lm.value.size + 1, lm.value.size + 1),
    (muls.value.size + 1, muls.value.size + 1),
    (la.value.size + 1, la.value.size + 1),
    (adds.value.size + 1, adds.value.size + 1)]
  let returned := gaussianLogResultWords previous.value
  ⟨previous, e.size + u.size + b.size + 3 +
    gaussianNumericSequencePeak (nodes ++ [(returned, returned)])⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
