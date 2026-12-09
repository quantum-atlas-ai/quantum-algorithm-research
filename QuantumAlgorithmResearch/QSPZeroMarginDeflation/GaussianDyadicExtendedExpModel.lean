module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFullExpScanModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpScanIntegrationModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Same-run fee extension: retain the old loop ledger and expose the new
setup/finish scans without executing an old exp alongside the new one.
Fee instrumentation, host runtime and peak storage are outside this model. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Extra fee metadata does not change the previously exposed record. -/
structure GaussianExpExtension (α : Type) where
  previous : α
  extraCharge : ℕ

/-- One paid setup, Taylor, restoration and finish. The old loop fee is
retained from these very calls; the new value comes from the paid finish. -/
def gaussianExtendedIntegerExp (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) :
    GaussianExpExtension (GaussianScanResult GaussianCountedExpResult) :=
  let setup := gaussianScanExpSetup a B b
  let r := gaussianScanExpLoop x setup.value.denominator setup.value.terms
  let q := gaussianScanSquareLoop ⟨r.value.numerator, r.value.denominator⟩ setup.value.squarings
  let finish := gaussianScanExpFinish b setup.value.terms setup.value.squarings r.value q.value
  ⟨⟨finish.value, r.charge + q.charge⟩, setup.charge + finish.charge⟩

/-- Both local exp calls use paid setup/finish. Pi, reduction, clamping,
complex assembly and precision drops retain their old, separate scope. -/
def gaussianExtendedSplitCore (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) :
    GaussianExpExtension (GaussianScanResult GaussianOptimizedSplitCoreRun) :=
  let p := gaussianSplitPrecision B b
  let realExp := gaussianExtendedIntegerExp a (x.1, 0) B p
  let pi := gaussianCountedPi (p + x.2.natAbs.size + 2)
  let r := gaussianPhaseReduction a x.2 pi.value
  let angle := ((2 : ℤ) ^ (p + 3) * r.remainder) / r.denominator
  let phaseExp := gaussianExtendedIntegerExp (p + 3) (0, angle) 8 (p + 3)
  let phase := gaussianClampPair p
    (gaussianShiftScalar (p + 3) p phaseExp.previous.value.value.1,
      gaussianShiftScalar (p + 3) p phaseExp.previous.value.value.2)
  let product := gaussianIntegerMul realExp.previous.value.value phase
  ⟨⟨⟨(gaussianShiftScalar (p + p) b product.1, gaussianShiftScalar (p + p) b product.2),
      gaussianAddArithmetic (gaussianAddArithmetic realExp.previous.value.arithmetic
        (gaussianAddArithmetic phaseExp.previous.value.arithmetic pi.arithmetic)) ⟨8, 2, 6⟩,
      realExp.previous.value.terms, phaseExp.previous.value.terms, pi.arithmetic.additions - 1, r, 1⟩,
    realExp.previous.charge + phaseExp.previous.charge⟩, realExp.extraCharge + phaseExp.extraCharge⟩


end QuantumAlgorithmResearch.QSPZeroMarginDeflation
