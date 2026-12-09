module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExtendedExpModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSquareLoopLifetimeModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! One actual setup, live Taylor, live restoration and live finish. Previous
retains the separate old loop and setup/finish ledgers. Sequence peaks count
completed numerical slots and only active radix scratch, not interpreter
metadata, primitive scan-internal scratch, addresses or host capacity. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

def gaussianExpSetupWords (p : GaussianExpScanSetup) : ℕ :=
  p.terms.size + p.squarings.size + p.denominator.size + 3

def gaussianExpResultWords (r : GaussianCountedExpResult) : ℕ :=
  r.value.1.natAbs.size + r.value.2.natAbs.size + r.terms.size + r.squarings.size +
    r.arithmetic.multiplications.size + r.arithmetic.additions.size + r.arithmetic.divisions.size + 7

def gaussianExpSetupLive (a B b : ℕ) : GaussianPrimitiveLiveRun (GaussianScanResult GaussianExpScanSetup) :=
  let B1 := gaussianScanNatAdd B 1
  let bits := gaussianScanNatSize B1.value
  let h := gaussianScanNatAdd bits.value 1
  let power := gaussianScanNatPow2 h.value
  let twice := gaussianScanNatAdd power.value power.value
  let precision := gaussianScanNatAdd b 2
  let n0 := gaussianScanNatAdd precision.value twice.value
  let n1 := gaussianScanNatAdd n0.value h.value
  let n := gaussianScanNatAdd n1.value 3
  let ah := gaussianScanNatAdd a h.value
  let denominator := gaussianScanNatPow2 ah.value
  let copy := 8 * (a.size + B.size + b.size + n.value.size + h.value.size + denominator.value.size + 8)
  let previous : GaussianScanResult GaussianExpScanSetup := ⟨⟨n.value, h.value, denominator.value⟩,
    B1.charge + bits.charge + h.charge + power.charge + twice.charge + precision.charge +
      n0.charge + n1.charge + n.charge + ah.charge + denominator.charge + copy⟩
  let nodes := [(B1.value.size + 1, B1.value.size + 1),
    (bits.value.size + 1, bits.value.size + 1),
    (h.value.size + 1, h.value.size + 1),
    (power.value.size + 1, power.value.size + 1),
    (twice.value.size + 1, twice.value.size + 1),
    (precision.value.size + 1, precision.value.size + 1),
    (n0.value.size + 1, n0.value.size + 1),
    (n1.value.size + 1, n1.value.size + 1),
    (n.value.size + 1, n.value.size + 1),
    (ah.value.size + 1, ah.value.size + 1),
    (denominator.value.size + 1, denominator.value.size + 1)]
  let out := gaussianExpSetupWords previous.value
  ⟨previous, a.size + B.size + b.size + 8 + gaussianNumericSequencePeak (nodes ++ [(out, out)])⟩

def gaussianExpFinishLive (b n h : ℕ) (r : GaussianExpIntegerState)
    (q : GaussianIntegerSquareResult) : GaussianPrimitiveLiveRun (GaussianScanResult GaussianCountedExpResult) :=
  let scale := gaussianScanNatPow2 b
  let cast := gaussianScanNatCast scale.value
  let re := gaussianScanIntMulLive cast.value q.value.numerator.1
  let im := gaussianScanIntMulLive cast.value q.value.numerator.2
  let qr := gaussianScanIntDivLive re.previous.value q.value.denominator
  let qi := gaussianScanIntDivLive im.previous.value q.value.denominator
  let m0 := gaussianScanNatAdd r.multiplications q.multiplications
  let muls := gaussianScanNatAdd m0.value 2
  let adds := gaussianScanNatAdd r.additions q.additions
  let copy := 8 * (b.size + n.size + h.size + q.value.numerator.1.natAbs.size +
    q.value.numerator.2.natAbs.size + q.value.denominator.size + r.multiplications.size +
    r.additions.size + q.multiplications.size + q.additions.size +
    qr.previous.value.natAbs.size + qi.previous.value.natAbs.size + muls.value.size + adds.value.size + 16)
  let previous : GaussianScanResult GaussianCountedExpResult := ⟨⟨(qr.previous.value, qi.previous.value), n, h, ⟨muls.value, adds.value, 2⟩⟩,
    scale.charge + cast.charge + re.previous.charge + im.previous.charge + qr.previous.charge + qi.previous.charge +
      m0.charge + muls.charge + adds.charge + copy⟩
  let nodes := [(scale.value.size + 1, scale.value.size + 1),
    (cast.value.natAbs.size + 1, cast.value.natAbs.size + 1),
    (re.previous.value.natAbs.size + 1, re.peak),
    (im.previous.value.natAbs.size + 1, im.peak),
    (qr.previous.value.natAbs.size + 1, qr.peak),
    (qi.previous.value.natAbs.size + 1, qi.peak),
    (m0.value.size + 1, m0.value.size + 1),
    (muls.value.size + 1, muls.value.size + 1),
    (adds.value.size + 1, adds.value.size + 1)]
  let out := gaussianExpResultWords previous.value
  ⟨previous, b.size + n.size + h.size + gaussianExpStateWords r + gaussianSquareStateWords q + 8 +
    gaussianNumericSequencePeak (nodes ++ [(out, out)])⟩

def gaussianIntegerExpLive (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) :
    GaussianPrimitiveLiveRun (GaussianExpExtension (GaussianScanResult GaussianCountedExpResult)) :=
  let setup := gaussianExpSetupLive a B b
  let r := gaussianExpLoopLive x setup.previous.value.denominator setup.previous.value.terms
  let q := gaussianSquareLoopLive ⟨r.previous.value.numerator, r.previous.value.denominator⟩ setup.previous.value.squarings
  let finish := gaussianExpFinishLive b setup.previous.value.terms setup.previous.value.squarings r.previous.value q.previous.value
  let previous : GaussianExpExtension (GaussianScanResult GaussianCountedExpResult) :=
    ⟨⟨finish.previous.value, r.previous.charge + q.previous.charge⟩, setup.previous.charge + finish.previous.charge⟩
  let out := gaussianExpResultWords previous.previous.value
  let nodes := [(gaussianExpSetupWords setup.previous.value, setup.peak),
    (gaussianExpStateWords r.previous.value, r.peak), (gaussianSquareStateWords q.previous.value, q.peak),
    (gaussianExpResultWords finish.previous.value, finish.peak), (out, out)]
  ⟨previous, a.size + x.1.natAbs.size + x.2.natAbs.size + B.size + b.size + 8 + gaussianNumericSequencePeak nodes⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
