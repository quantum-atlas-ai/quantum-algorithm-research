import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicReductionScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicPiIntegrationModel
set_option backward.isDefEq.respectTransparency false
/-! One paid pi supplies the preserved pi record, reduction and angle.
The separate fields retain executed fees; no old producer is rerun.
Remaining split assembly, table work and storage are outside this scope. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

structure GaussianReductionExtension (α : Type) where
  previous : α
  reductionCharge : ℕ

structure GaussianExtendedAngleRun where
  pi : GaussianCountedPi
  reduction : GaussianPhaseReduction
  value : ℤ
  piCharge : ℕ
  reductionCharge : ℕ

def gaussianExtendedReducedAngle (a : ℕ) (y : ℤ) (b : ℕ) : GaussianExtendedAngleRun :=
  let m := gaussianScanNatSize y.natAbs
  let bm := gaussianScanNatAdd b m.value
  let K := gaussianScanNatAdd bm.value 2
  let pi := gaussianScanPi K.value
  let reduction := gaussianScanPhaseReduction a y pi.value.value
  let p := gaussianScanNatAdd b 3
  let scale := gaussianScanNatPow2 p.value
  let sc := gaussianScanNatCast scale.value
  let numerator := gaussianScanIntMul sc.value reduction.value.remainder
  let angle := gaussianScanIntDiv numerator.value reduction.value.denominator
  ⟨pi.value, reduction.value, angle.value, pi.charge, m.charge + bm.charge + K.charge + reduction.charge + p.charge +
    scale.charge + sc.charge + numerator.charge + angle.charge +
    8 * (a.size + b.size + y.natAbs.size + angle.value.natAbs.size + 8)⟩

def gaussianReductionSplitCore (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) :
    GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianScanResult GaussianOptimizedSplitCoreRun))) :=
  let p := gaussianSplitPrecision B b
  let realExp := gaussianExtendedIntegerExp a (x.1, 0) B p
  let paid := gaussianExtendedReducedAngle a x.2 p
  let pi := paid.pi
  let r := paid.reduction
  let angle := paid.value
  let phaseExp := gaussianExtendedIntegerExp (p + 3) (0, angle) 8 (p + 3)
  let phase := gaussianClampPair p
    (gaussianShiftScalar (p + 3) p phaseExp.previous.value.value.1,
      gaussianShiftScalar (p + 3) p phaseExp.previous.value.value.2)
  let product := gaussianIntegerMul realExp.previous.value.value phase
  ⟨⟨⟨⟨⟨(gaussianShiftScalar (p + p) b product.1, gaussianShiftScalar (p + p) b product.2),
      gaussianAddArithmetic (gaussianAddArithmetic realExp.previous.value.arithmetic
        (gaussianAddArithmetic phaseExp.previous.value.arithmetic pi.arithmetic)) ⟨8, 2, 6⟩,
      realExp.previous.value.terms, phaseExp.previous.value.terms, pi.arithmetic.additions - 1, r, 1⟩,
    realExp.previous.charge + phaseExp.previous.charge⟩, realExp.extraCharge + phaseExp.extraCharge⟩, paid.piCharge⟩, paid.reductionCharge⟩

def gaussianReductionSplitArray (a B b : ℕ) {m : ℕ} (xs : Vector GaussianDyadicScalar m) :
    GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianScanLogArrayRun m))) :=
  let runs := xs.map (fun x => gaussianReductionSplitCore a x B b)
  ⟨⟨⟨⟨runs.map (fun r => r.previous.previous.previous.value.value), a.size + B.size + b.size + m.size + 8 +
    ∑ j : Fin m, (runs[j.val].previous.previous.previous.charge + 8 * (j.val.size + a.size + B.size + b.size +
      xs[j.val].1.natAbs.size + xs[j.val].2.natAbs.size +
      runs[j.val].previous.previous.previous.value.value.1.natAbs.size +
      runs[j.val].previous.previous.previous.value.value.2.natAbs.size + 8))⟩,
    ∑ j : Fin m, runs[j.val].previous.previous.extraCharge⟩, ∑ j : Fin m, runs[j.val].previous.piCharge⟩, ∑ j : Fin m, runs[j.val].reductionCharge⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
