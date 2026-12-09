module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedLogScanModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicPrimitiveLifetimeModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Actual live binary products in the fraction-free logarithm loop.
Parent recursion frames retain A, D and the index; child temporaries are
released on return. Completed step values remain live until the new state
is assembled. Numerical slots, production counters and fixed tags are counted;
fee/peak metadata, addresses, allocator capacity and declared scan-internal
scratch are not. This is a numerical-slot model, not a host-memory bound. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Same signed radix product, casts and copied natural magnitude as the scan API. -/
def gaussianScanNatMulLive (x y : ℕ) : GaussianPrimitiveLiveRun (GaussianScanResult ℕ) :=
  let r := gaussianSignedMulLive (x : ℤ) (y : ℤ)
  let out : GaussianScanResult ℕ :=
    ⟨r.previous.value.natAbs, r.previous.charge + x.size + y.size + r.previous.value.natAbs.size + 3⟩
  let inputs := x.size + y.size + 4
  ⟨out, inputs + max r.peak (r.previous.value.natAbs.size + out.value.size + 4)⟩

def gaussianLogStateWords (r : GaussianLogIntegerState) : ℕ :=
  r.power.size + r.factorial.size + r.denominator.size + r.numerator.size +
    r.multiplications.size + r.additions.size + 6

def gaussianLogLoopStepPeak (inputs state index power factorial scale denominator term scaled
    numerator muls adds output p1 p2 p3 p4 p5 p6 : ℕ) : ℕ :=
  let c := inputs + state + index
  max (c + p1) (max (c + power + p2) (max (c + power + factorial + p3)
    (max (c + power + factorial + scale + p4)
      (max (c + power + factorial + scale + denominator + p5)
        (max (c + power + factorial + scale + denominator + term + p6)
          (c + power + factorial + scale + denominator + term + scaled + numerator + muls + adds + output))))))

/-- Six live multiplications supply the step, not a reference step execution. -/
def gaussianLogLoopLiveStep (A D n : ℕ)
    (r : GaussianPrimitiveLiveRun (GaussianScanResult GaussianLogIntegerState)) :
    GaussianPrimitiveLiveRun (GaussianScanResult GaussianLogIntegerState) :=
  let index := gaussianScanNatAdd n 1
  let power := gaussianScanNatMulLive r.previous.value.power A
  let factorial := gaussianScanNatMulLive index.value r.previous.value.factorial
  let scale := gaussianScanNatMulLive index.value D
  let denominator := gaussianScanNatMulLive scale.previous.value r.previous.value.denominator
  let term := gaussianScanNatMulLive r.previous.value.factorial power.previous.value
  let scaled := gaussianScanNatMulLive scale.previous.value r.previous.value.numerator
  let numerator := gaussianScanNatAdd scaled.previous.value term.previous.value
  let muls := gaussianScanNatAdd r.previous.value.multiplications 6
  let adds := gaussianScanNatAdd r.previous.value.additions 1
  let out : GaussianLogIntegerState :=
    ⟨power.previous.value, factorial.previous.value, denominator.previous.value,
      numerator.value, muls.value, adds.value⟩
  let previous : GaussianScanResult GaussianLogIntegerState :=
    ⟨out, r.previous.charge + index.charge + power.previous.charge + factorial.previous.charge +
      scale.previous.charge + denominator.previous.charge + term.previous.charge + scaled.previous.charge +
      numerator.charge + muls.charge + adds.charge + gaussianScanLogStepCopy A D index.value r.previous.value out⟩
  let inputs := A.size + D.size + n.size + (n + 1).size + 6
  let step := gaussianLogLoopStepPeak inputs (gaussianLogStateWords r.previous.value) (index.value.size + 1)
    (power.previous.value.size + 1) (factorial.previous.value.size + 1) (scale.previous.value.size + 1)
    (denominator.previous.value.size + 1) (term.previous.value.size + 1) (scaled.previous.value.size + 1)
    (numerator.value.size + 1) (muls.value.size + 1) (adds.value.size + 1) (gaussianLogStateWords out)
    power.peak factorial.peak scale.peak denominator.peak term.peak scaled.peak
  ⟨previous, max (A.size + D.size + n.size + 4 + r.peak) step⟩

def gaussianLogLoopLive (A D : ℕ) : ℕ → GaussianPrimitiveLiveRun (GaussianScanResult GaussianLogIntegerState)
  | 0 => ⟨⟨⟨1, 1, 1, 0, 0, 0⟩, A.size + D.size + 8⟩, A.size + D.size + 12⟩
  | n + 1 => gaussianLogLoopLiveStep A D n (gaussianLogLoopLive A D n)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
