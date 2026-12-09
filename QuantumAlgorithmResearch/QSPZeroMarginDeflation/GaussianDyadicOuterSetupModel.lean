import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicParameterScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmetic
set_option backward.isDefEq.respectTransparency false
/-! R45: one paid outer setup supplies the grid word, four FFT denominators,
and both local call parameters. Existing prepare allowances are retained;
this additional declared fee is not host time or peak storage. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- The shape proof is erased; the actual written count controls vector creation. -/
structure GaussianOuterSetupValues (k : ℕ) where
  count : ℕ
  firstDen : ℕ
  logDen : ℕ
  halfDen : ℕ
  lastDen : ℕ
  logScale : ℕ
  splitBound : ℕ
  count_eq : count = 2 ^ k

/-- Mathematical reference only, not a second producer executed for values. -/
def gaussianOuterSetupReference (p : GaussianParameterValues) : GaussianOuterSetupValues p.k :=
  ⟨2 ^ p.k, 2 ^ p.first, 2 ^ p.log, 2 ^ p.half, 2 ^ p.last,
    2 * p.first + p.s, p.s + 2, rfl⟩

/-- Copy the seven returned words and read all six input words; no proof bits. -/
def gaussianOuterSetupCopyCharge (p : GaussianParameterValues) (v : GaussianOuterSetupValues p.k) : ℕ :=
  8 * (p.k.size + p.s.size + p.first.size + p.log.size + p.half.size + p.last.size +
    v.count.size + v.firstDen.size + v.logDen.size + v.halfDen.size + v.lastDen.size +
    v.logScale.size + v.splitBound.size + 16)

/-- Five actual power writers and three actual additions, with fixed control
and the complete record copy. Every numerical output is a charged result. -/
def gaussianOuterSetupScan (p : GaussianParameterValues) : GaussianScanResult (GaussianOuterSetupValues p.k) :=
  let n := gaussianScanNatPow2 p.k
  let first := gaussianScanNatPow2 p.first
  let log := gaussianScanNatPow2 p.log
  let half := gaussianScanNatPow2 p.half
  let last := gaussianScanNatPow2 p.last
  let twice := gaussianScanNatAdd p.first p.first
  let scale := gaussianScanNatAdd twice.value p.s
  let bound := gaussianScanNatAdd p.s 2
  let out : GaussianOuterSetupValues p.k :=
    ⟨n.value, first.value, log.value, half.value, last.value, scale.value, bound.value,
      gaussian_scan_pow2_value p.k⟩
  ⟨out, n.charge + first.charge + log.charge + half.charge + last.charge + twice.charge +
    scale.charge + bound.charge + 4 * 8 + 32 + gaussianOuterSetupCopyCharge p out⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
