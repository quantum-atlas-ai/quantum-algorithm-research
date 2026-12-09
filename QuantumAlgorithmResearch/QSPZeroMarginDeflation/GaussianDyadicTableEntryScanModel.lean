module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFullExpScanModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAssemblyScanModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Full paid phase entries use one supplied shared pi fraction.
The entry does not regenerate pi; table allocation and fee instrumentation are separate. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Actual products, power writing and signed quotient form the table angle. -/
def gaussianScanPhaseAngle (pi : GaussianLogFraction) (p level j : ℕ) : GaussianScanResult ℤ :=
  let index := gaussianScanNatAdd level 1
  let low := gaussianScanNatPow2 index.value
  let high := gaussianScanNatPow2 p
  let den := gaussianScanNatMul pi.denominator low.value
  let jc := gaussianScanNatCast j
  let hc := gaussianScanNatCast high.value
  let twice := gaussianScanIntMul (-2) pi.numerator
  let num := gaussianScanIntMul twice.value jc.value
  let scaled := gaussianScanIntMul hc.value num.value
  let quotient := gaussianScanIntDiv scaled.value den.value
  ⟨quotient.value, index.charge + low.charge + high.charge + den.charge + jc.charge + hc.charge +
    twice.charge + num.charge + scaled.charge + quotient.charge +
    8 * (p.size + level.size + j.size + pi.numerator.natAbs.size + pi.denominator.size + quotient.value.natAbs.size + 8)⟩

/-- One precision setup, paid angle, full exp and paid phase finish.
Every returned component comes from this numerical path. -/
def gaussianScanDirectTwiddle (pi : GaussianLogFraction) (b level j : ℕ) : GaussianScanResult GaussianDyadicScalar :=
  let p := gaussianScanNatAdd b 4
  let angle := gaussianScanPhaseAngle pi p.value level j
  let exp := gaussianScanIntegerExp p.value (0, angle.value) 8 p.value
  let finish := gaussianScanPhaseFinish p.value b exp.value.value
  ⟨finish.value, p.charge + angle.charge + exp.charge + finish.charge +
    8 * (b.size + level.size + j.size + finish.value.1.natAbs.size + finish.value.2.natAbs.size + 8)⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
