module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpLoopLifetimeModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Actual restoration squares with live division-free products. Numerical
parent frames, retained old state and current result prefixes are measured;
observer metadata, host capacities and scan-internal scratch remain separate. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

def gaussianSquareStateWords (r : GaussianIntegerSquareResult) : ℕ := gaussianSquareStateScan r + 5

def gaussianSquareLoopLiveStep (x : GaussianIntegerFraction) (h : ℕ)
    (r : GaussianPrimitiveLiveRun (GaussianScanResult GaussianIntegerSquareResult)) :
    GaussianPrimitiveLiveRun (GaussianScanResult GaussianIntegerSquareResult) :=
  let index := gaussianScanNatAdd h 1
  let num := gaussianScanComplexMulLive r.previous.value.value.numerator r.previous.value.value.numerator
  let den := gaussianScanNatMulLive r.previous.value.value.denominator r.previous.value.value.denominator
  let muls := gaussianScanNatAdd r.previous.value.multiplications 5
  let adds := gaussianScanNatAdd r.previous.value.additions 2
  let out : GaussianIntegerSquareResult := ⟨⟨num.previous.value, den.previous.value⟩, muls.value, adds.value⟩
  let previous : GaussianScanResult GaussianIntegerSquareResult :=
    ⟨out, r.previous.charge + index.charge + num.previous.charge + den.previous.charge + muls.charge + adds.charge +
      8 * (index.value.size + gaussianSquareStateScan r.previous.value + gaussianSquareStateScan out + 8)⟩
  let nodes := [(index.value.size + 1, index.value.size + 1),
    (gaussianExpPairWords num.previous.value, num.peak), (den.previous.value.size + 1, den.peak),
    (muls.value.size + 1, muls.value.size + 1), (adds.value.size + 1, adds.value.size + 1),
    (gaussianSquareStateWords out, gaussianSquareStateWords out)]
  let original := x.numerator.1.natAbs.size + x.numerator.2.natAbs.size + x.denominator.size
  let step := original + h.size + (h + 1).size + 8 + gaussianSquareStateWords r.previous.value +
    gaussianNumericSequencePeak nodes
  ⟨previous, max (original + h.size + 5 + r.peak) step⟩

def gaussianSquareLoopLive (x : GaussianIntegerFraction) :
    ℕ → GaussianPrimitiveLiveRun (GaussianScanResult GaussianIntegerSquareResult)
  | 0 => ⟨⟨⟨x, 0, 0⟩, x.numerator.1.natAbs.size + x.numerator.2.natAbs.size + x.denominator.size + 8⟩,
      x.numerator.1.natAbs.size + x.numerator.2.natAbs.size + x.denominator.size + 10⟩
  | h + 1 => gaussianSquareLoopLiveStep x h (gaussianSquareLoopLive x h)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
