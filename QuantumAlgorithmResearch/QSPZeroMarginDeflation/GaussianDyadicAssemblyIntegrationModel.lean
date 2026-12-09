import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicReductionIntegrationModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAssemblyScanModel
set_option backward.isDefEq.respectTransparency false
/-! Actual numerical finishing is substituted, retaining every previous fee.
Split precision selection and production-counter assembly, tables and storage
remain separate. No old split is executed to recover data or fees. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

structure GaussianAssemblyExtension (α : Type) where
  previous : α
  assemblyCharge : ℕ

def gaussianAssemblySplitCore (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) :
    GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianScanResult GaussianOptimizedSplitCoreRun)))) :=
  let p := gaussianSplitPrecision B b
  let realExp := gaussianExtendedIntegerExp a (x.1, 0) B p
  let paid := gaussianExtendedReducedAngle a x.2 p
  let pi := paid.pi
  let r := paid.reduction
  let angle := paid.value
  let phaseExp := gaussianExtendedIntegerExp (p + 3) (0, angle) 8 (p + 3)
  let finish := gaussianScanSplitAssembly p b realExp.previous.value.value phaseExp.previous.value.value
  ⟨⟨⟨⟨⟨⟨finish.value,
      gaussianAddArithmetic (gaussianAddArithmetic realExp.previous.value.arithmetic
        (gaussianAddArithmetic phaseExp.previous.value.arithmetic pi.arithmetic)) ⟨8, 2, 6⟩,
      realExp.previous.value.terms, phaseExp.previous.value.terms, pi.arithmetic.additions - 1, r, 1⟩,
    realExp.previous.charge + phaseExp.previous.charge⟩, realExp.extraCharge + phaseExp.extraCharge⟩, paid.piCharge⟩, paid.reductionCharge⟩, finish.charge⟩

def gaussianAssemblySplitArray (a B b : ℕ) {m : ℕ} (xs : Vector GaussianDyadicScalar m) :
    GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianScanLogArrayRun m)))) :=
  let runs := xs.map (fun x => gaussianAssemblySplitCore a x B b)
  ⟨⟨⟨⟨⟨runs.map (fun r => r.previous.previous.previous.previous.value.value), a.size + B.size + b.size + m.size + 8 +
    ∑ j : Fin m, (runs[j.val].previous.previous.previous.previous.charge + 8 * (j.val.size + a.size + B.size + b.size +
      xs[j.val].1.natAbs.size + xs[j.val].2.natAbs.size +
      runs[j.val].previous.previous.previous.previous.value.value.1.natAbs.size +
      runs[j.val].previous.previous.previous.previous.value.value.2.natAbs.size + 8))⟩,
    ∑ j : Fin m, runs[j.val].previous.previous.previous.extraCharge⟩, ∑ j : Fin m, runs[j.val].previous.previous.piCharge⟩, ∑ j : Fin m, runs[j.val].previous.reductionCharge⟩, ∑ j : Fin m, runs[j.val].assemblyCharge⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
