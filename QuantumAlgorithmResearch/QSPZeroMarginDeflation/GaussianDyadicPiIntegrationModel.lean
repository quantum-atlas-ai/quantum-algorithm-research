import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicPiScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicParameterExpPipelineModel
set_option backward.isDefEq.respectTransparency false
/-! Actual pi substitution in split and stored tables. The old data and
fee fields come from these runs. Only the pi calls are newly charged;
argument selection, remaining split/table kernels and peak storage are separate. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

structure GaussianPiExtension (α : Type) where
  previous : α
  piCharge : ℕ

/-- The one paid pi fraction supplies reduction and the old pi counters. -/
def gaussianPiSplitCore (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) :
    GaussianPiExtension (GaussianExpExtension (GaussianScanResult GaussianOptimizedSplitCoreRun)) :=
  let p := gaussianSplitPrecision B b
  let realExp := gaussianExtendedIntegerExp a (x.1, 0) B p
  let pi := gaussianScanPi (p + x.2.natAbs.size + 2)
  let r := gaussianPhaseReduction a x.2 pi.value.value
  let angle := ((2 : ℤ) ^ (p + 3) * r.remainder) / r.denominator
  let phaseExp := gaussianExtendedIntegerExp (p + 3) (0, angle) 8 (p + 3)
  let phase := gaussianClampPair p
    (gaussianShiftScalar (p + 3) p phaseExp.previous.value.value.1,
      gaussianShiftScalar (p + 3) p phaseExp.previous.value.value.2)
  let product := gaussianIntegerMul realExp.previous.value.value phase
  ⟨⟨⟨⟨(gaussianShiftScalar (p + p) b product.1, gaussianShiftScalar (p + p) b product.2),
      gaussianAddArithmetic (gaussianAddArithmetic realExp.previous.value.arithmetic
        (gaussianAddArithmetic phaseExp.previous.value.arithmetic pi.value.arithmetic)) ⟨8, 2, 6⟩,
      realExp.previous.value.terms, phaseExp.previous.value.terms, pi.value.arithmetic.additions - 1, r, 1⟩,
    realExp.previous.charge + phaseExp.previous.charge⟩, realExp.extraCharge + phaseExp.extraCharge⟩, pi.charge⟩

/-- Retain every old array/exp fee, with each actual pi fee in its own sum. -/
def gaussianPiSplitArray (a B b : ℕ) {m : ℕ} (xs : Vector GaussianDyadicScalar m) :
    GaussianPiExtension (GaussianExpExtension (GaussianScanLogArrayRun m)) :=
  let runs := xs.map (fun x => gaussianPiSplitCore a x B b)
  ⟨⟨⟨runs.map (fun r => r.previous.previous.value.value), a.size + B.size + b.size + m.size + 8 +
    ∑ j : Fin m, (runs[j.val].previous.previous.charge + 8 * (j.val.size + a.size + B.size + b.size +
      xs[j.val].1.natAbs.size + xs[j.val].2.natAbs.size +
      runs[j.val].previous.previous.value.value.1.natAbs.size +
      runs[j.val].previous.previous.value.value.2.natAbs.size + 8))⟩,
    ∑ j : Fin m, runs[j.val].previous.extraCharge⟩, ∑ j : Fin m, runs[j.val].piCharge⟩

/-- One paid pi is shared by all entries of this stored table, including k=0.
Per-entry exp/angle kernels and table materialization are not charged here. -/
def gaussianPiFFTStorage (b k : ℕ) : GaussianPiExtension (GaussianFFTStoredTable k) :=
  let pi := gaussianScanPi (b + 4)
  ⟨Vector.ofFn (fun l : Fin k =>
      (Vector.ofFn (fun j : Fin (2 ^ l.val) => gaussianDirectTwiddle pi.value.value b l.val j.val)).toArray),
    pi.charge⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
