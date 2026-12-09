module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicExpCallModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicPhaseScanModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! A complete scanned split exponential. Its real and phase exponentials,
Machin angle reduction, precision drops, clipping and final complex product
execute once each. These are declared scans, not host or peak-memory claims. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

/-- A three-bit downward conversion followed by the old coordinate clamp.
The power is written once and both comparison/copy branches are paid. -/
def gaussianScanSplitPhaseFinish (b : ℕ) (x : GaussianDyadicScalar) :
    GaussianScanResult GaussianDyadicScalar :=
  let re := gaussianScanIntDiv x.1 8
  let im := gaussianScanIntDiv x.2 8
  let pow := gaussianScanNatPow2 b
  let top := gaussianScanNatCast pow.value
  let bot := gaussianScanIntNeg top.value
  let out := (max bot.value (min top.value re.value), max bot.value (min top.value im.value))
  let copy := 16 * (b.size + x.1.natAbs.size + x.2.natAbs.size +
    top.value.natAbs.size + re.value.natAbs.size + im.value.natAbs.size +
    out.1.natAbs.size + out.2.natAbs.size + 16)
  ⟨out, re.charge + im.charge + pow.charge + top.charge + bot.charge + copy⟩

/-- Exact complex multiplication followed by a paid downward precision drop.
The value theorem uses b≤2p, supplied by the split precision selector. -/
def gaussianScanSplitProduct (p b : ℕ) (x y : GaussianDyadicScalar) :
    GaussianScanResult GaussianDyadicScalar :=
  let ac := gaussianScanIntMul x.1 y.1
  let bd := gaussianScanIntMul x.2 y.2
  let ad := gaussianScanIntMul x.1 y.2
  let bc := gaussianScanIntMul x.2 y.1
  let re := gaussianScanIntSub ac.value bd.value
  let im := gaussianScanIntAdd ad.value bc.value
  let twice := gaussianScanNatAdd p p
  let delta := gaussianScanNatSub twice.value b
  let D := gaussianScanNatPow2 delta.value
  let left := gaussianScanIntDiv re.value D.value
  let right := gaussianScanIntDiv im.value D.value
  let copy := 8 * (p.size + b.size + x.1.natAbs.size + x.2.natAbs.size +
    y.1.natAbs.size + y.2.natAbs.size + re.value.natAbs.size + im.value.natAbs.size +
    left.value.natAbs.size + right.value.natAbs.size + 16)
  ⟨(left.value, right.value), ac.charge + bd.charge + ad.charge + bc.charge +
    re.charge + im.charge + twice.charge + delta.charge + D.charge + left.charge + right.charge + copy⟩

/-- Same split result as the old numerical producer, now with paid subcalls. -/
def gaussianScanSplitExp (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) :
    GaussianScanResult GaussianDyadicScalar :=
  let twiceB := gaussianScanNatAdd B B
  let bp := gaussianScanNatAdd b twiceB.value
  let p := gaussianScanNatAdd bp.value 4
  let realExp := gaussianScanIntegerExp a (x.1, 0) B p.value
  let angle := gaussianScanReducedAngle a x.2 p.value
  let phasePrecision := gaussianScanNatAdd p.value 3
  let phaseExp := gaussianScanIntegerExp phasePrecision.value (0, angle.value) 8 phasePrecision.value
  let phase := gaussianScanSplitPhaseFinish p.value phaseExp.value.value
  let product := gaussianScanSplitProduct p.value b realExp.value.value phase.value
  let copy := 8 * (a.size + B.size + b.size + x.1.natAbs.size + x.2.natAbs.size +
    p.value.size + phasePrecision.value.size + product.value.1.natAbs.size + product.value.2.natAbs.size + 16)
  ⟨product.value, twiceB.charge + bp.charge + p.charge + realExp.charge + angle.charge +
    phasePrecision.charge + phaseExp.charge + phase.charge + product.charge + copy⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
