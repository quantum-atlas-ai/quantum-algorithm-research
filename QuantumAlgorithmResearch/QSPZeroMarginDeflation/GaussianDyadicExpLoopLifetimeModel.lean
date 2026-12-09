module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicLogLifetimeModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpScanModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Division-free live complex products and the actual Taylor recurrence.
Retained numerical results and parent frames are distinct from one active
primitive workspace. Observer fields, addresses/capacities and scan-internal
scratch remain outside this numerical-slot interpretation. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

def gaussianExpPairWords (x : GaussianDyadicScalar) : ℕ :=
  x.1.natAbs.size + x.2.natAbs.size + 2

/-- Four products and two sums, with no division added to the old scan API. -/
def gaussianScanComplexMulLive (x y : GaussianDyadicScalar) :
    GaussianPrimitiveLiveRun (GaussianScanResult GaussianDyadicScalar) :=
  let rr := gaussianScanIntMulLive x.1 y.1
  let ii := gaussianScanIntMulLive x.2 y.2
  let ri := gaussianScanIntMulLive x.1 y.2
  let ir := gaussianScanIntMulLive x.2 y.1
  let re := gaussianScanIntSub rr.previous.value ii.previous.value
  let im := gaussianScanIntAdd ri.previous.value ir.previous.value
  let previous : GaussianScanResult GaussianDyadicScalar :=
    ⟨(re.value, im.value), rr.previous.charge + ii.previous.charge + ri.previous.charge +
      ir.previous.charge + re.charge + im.charge⟩
  let nodes := [(rr.previous.value.natAbs.size + 1, rr.peak),
    (ii.previous.value.natAbs.size + 1, ii.peak), (ri.previous.value.natAbs.size + 1, ri.peak),
    (ir.previous.value.natAbs.size + 1, ir.peak),
    (re.value.natAbs.size + 1, re.value.natAbs.size + 1),
    (im.value.natAbs.size + 1, im.value.natAbs.size + 1),
    (gaussianExpPairWords previous.value, gaussianExpPairWords previous.value)]
  ⟨previous, gaussianExpPairWords x + gaussianExpPairWords y + gaussianNumericSequencePeak nodes⟩

def gaussianExpStateWords (r : GaussianExpIntegerState) : ℕ := gaussianExpStateScan r + 7

/-- Each new radix result supplies the next Taylor state and the complete old fee. -/
def gaussianExpLoopLiveStep (x : GaussianDyadicScalar) (D n : ℕ)
    (r : GaussianPrimitiveLiveRun (GaussianScanResult GaussianExpIntegerState)) :
    GaussianPrimitiveLiveRun (GaussianScanResult GaussianExpIntegerState) :=
  let j := gaussianScanNatAdd n 1
  let scale := gaussianScanNatMulLive j.value D
  let cast := gaussianScanNatCast scale.previous.value
  let power := gaussianScanComplexMulLive r.previous.value.power x
  let re := gaussianScanIntAdd r.previous.value.numerator.1 r.previous.value.power.1
  let im := gaussianScanIntAdd r.previous.value.numerator.2 r.previous.value.power.2
  let nr := gaussianScanIntMulLive cast.value re.value
  let ni := gaussianScanIntMulLive cast.value im.value
  let den := gaussianScanNatMulLive scale.previous.value r.previous.value.denominator
  let muls := gaussianScanNatAdd r.previous.value.multiplications 8
  let adds := gaussianScanNatAdd r.previous.value.additions 4
  let out : GaussianExpIntegerState :=
    ⟨power.previous.value, (nr.previous.value, ni.previous.value), den.previous.value, muls.value, adds.value⟩
  let previous : GaussianScanResult GaussianExpIntegerState :=
    ⟨out, r.previous.charge + j.charge + scale.previous.charge + cast.charge + power.previous.charge + re.charge +
      im.charge + nr.previous.charge + ni.previous.charge + den.previous.charge + muls.charge + adds.charge +
      8 * (x.1.natAbs.size + x.2.natAbs.size + D.size + j.value.size +
        gaussianExpStateScan r.previous.value + gaussianExpStateScan out + 8)⟩
  let nodes := [(j.value.size + 1, j.value.size + 1),
    (scale.previous.value.size + 1, scale.peak), (cast.value.natAbs.size + 1, cast.value.natAbs.size + 1),
    (gaussianExpPairWords power.previous.value, power.peak),
    (re.value.natAbs.size + 1, re.value.natAbs.size + 1), (im.value.natAbs.size + 1, im.value.natAbs.size + 1),
    (nr.previous.value.natAbs.size + 1, nr.peak), (ni.previous.value.natAbs.size + 1, ni.peak),
    (den.previous.value.size + 1, den.peak),
    (muls.value.size + 1, muls.value.size + 1), (adds.value.size + 1, adds.value.size + 1),
    (gaussianExpStateWords out, gaussianExpStateWords out)]
  let inputs := x.1.natAbs.size + x.2.natAbs.size + D.size + n.size + (n + 1).size + 8
  let step := inputs + gaussianExpStateWords r.previous.value + gaussianNumericSequencePeak nodes
  ⟨previous, max (x.1.natAbs.size + x.2.natAbs.size + D.size + n.size + 6 + r.peak) step⟩

def gaussianExpLoopLive (x : GaussianDyadicScalar) (D : ℕ) :
    ℕ → GaussianPrimitiveLiveRun (GaussianScanResult GaussianExpIntegerState)
  | 0 => ⟨⟨⟨(1, 0), (0, 0), 1, 0, 0⟩, x.1.natAbs.size + x.2.natAbs.size + D.size + 8⟩,
      x.1.natAbs.size + x.2.natAbs.size + D.size + 12⟩
  | n + 1 => gaussianExpLoopLiveStep x D n (gaussianExpLoopLive x D n)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
