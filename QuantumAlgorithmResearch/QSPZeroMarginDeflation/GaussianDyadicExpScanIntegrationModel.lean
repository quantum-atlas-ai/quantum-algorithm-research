module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpScanModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedResourceModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Both paid exp loops actually feed real/phase split assembly.
Only their loop scans are charged: pi, local parameters, exp tails, reduction,
clamping, products and precision drops are still separate obligations. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Proof-side count of the four loops plus their four initial records. -/
def gaussianSplitExpLoopSteps (B b : ℕ) : ℕ :=
  let p := gaussianSplitPrecision B b
  gaussianExpTerms B (p + 2) + gaussianExpScale B +
    gaussianExpTerms 8 (p + 3 + 2) + gaussianExpScale 8 + 4

/-- New loop outputs, not a parallel reference run, supply both local exp
values, their arithmetic counters, the final product and all returned fields. -/
def gaussianLoopScanSplitCore (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) :
    GaussianScanResult GaussianOptimizedSplitCoreRun :=
  let p := gaussianSplitPrecision B b
  let realExp := gaussianLoopScanIntegerExp a (x.1, 0) B p
  let pi := gaussianCountedPi (p + x.2.natAbs.size + 2)
  let r := gaussianPhaseReduction a x.2 pi.value
  let angle := ((2 : ℤ) ^ (p + 3) * r.remainder) / r.denominator
  let phaseExp := gaussianLoopScanIntegerExp (p + 3) (0, angle) 8 (p + 3)
  let phase := gaussianClampPair p
    (gaussianShiftScalar (p + 3) p phaseExp.value.value.1,
      gaussianShiftScalar (p + 3) p phaseExp.value.value.2)
  let product := gaussianIntegerMul realExp.value.value phase
  ⟨⟨(gaussianShiftScalar (p + p) b product.1, gaussianShiftScalar (p + p) b product.2),
      gaussianAddArithmetic (gaussianAddArithmetic realExp.value.arithmetic
        (gaussianAddArithmetic phaseExp.value.arithmetic pi.arithmetic)) ⟨8, 2, 6⟩,
      realExp.value.terms, phaseExp.value.terms, pi.arithmetic.additions - 1, r, 1⟩,
    realExp.charge + phaseExp.charge⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
