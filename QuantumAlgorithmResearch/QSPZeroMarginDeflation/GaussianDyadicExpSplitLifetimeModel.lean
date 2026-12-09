import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitControlModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpLifetimeModel
set_option backward.isDefEq.respectTransparency false
/-! The actual live real/phase exponentials supply all split values and fees.
expScalarPeak measures only those child invocations, not all surrounding
split objects or pi/reduction/assembly scratch. Array peaks are maxima. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

structure GaussianExpScalarExtension (α : Type) where
  previous : α
  expScalarPeak : ℕ

def gaussianExpLiveSplitCore (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) :
    GaussianExpScalarExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianScanResult GaussianOptimizedSplitCoreRun)))))) :=
  let setup := gaussianScanSplitSetup B b
  let p := setup.value.1
  let realExp := gaussianIntegerExpLive a (x.1, 0) B p
  let paid := gaussianExtendedReducedAngle a x.2 p
  let phaseExp := gaussianIntegerExpLive setup.value.2 (0, paid.value) 8 setup.value.2
  let finish := gaussianScanSplitAssembly p b realExp.previous.previous.value.value phaseExp.previous.previous.value.value
  let record := gaussianScanSplitRecord finish.value realExp.previous.previous.value phaseExp.previous.previous.value paid.pi paid.reduction
  let previous : GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianScanResult GaussianOptimizedSplitCoreRun))))) := ⟨⟨⟨⟨⟨⟨record.value, realExp.previous.previous.charge + phaseExp.previous.previous.charge⟩,
    realExp.previous.extraCharge + phaseExp.previous.extraCharge⟩, paid.piCharge⟩, paid.reductionCharge⟩,
    finish.charge⟩, setup.charge + record.charge⟩
  ⟨previous, max realExp.peak phaseExp.peak⟩

def gaussianExpLiveSplitArray (a B b : ℕ) {m : ℕ} (xs : Vector GaussianDyadicScalar m) :
    GaussianExpScalarExtension (GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianScanLogArrayRun m)))))) :=
  let runs := xs.map (fun x => gaussianExpLiveSplitCore a x B b)
  let previous : GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianScanLogArrayRun m))))) := ⟨⟨⟨⟨⟨⟨runs.map (fun r => r.previous.previous.previous.previous.previous.previous.value.value),
    a.size + B.size + b.size + m.size + 8 + ∑ j : Fin m,
    (runs[j.val].previous.previous.previous.previous.previous.previous.charge + 8 * (j.val.size + a.size + B.size + b.size +
      xs[j.val].1.natAbs.size + xs[j.val].2.natAbs.size +
      runs[j.val].previous.previous.previous.previous.previous.previous.value.value.1.natAbs.size +
      runs[j.val].previous.previous.previous.previous.previous.previous.value.value.2.natAbs.size + 8))⟩,
    ∑ j : Fin m, runs[j.val].previous.previous.previous.previous.previous.extraCharge⟩,
    ∑ j : Fin m, runs[j.val].previous.previous.previous.previous.piCharge⟩,
    ∑ j : Fin m, runs[j.val].previous.previous.previous.reductionCharge⟩,
    ∑ j : Fin m, runs[j.val].previous.previous.assemblyCharge⟩,
    ∑ j : Fin m, runs[j.val].previous.setupCharge⟩
  ⟨previous, Finset.univ.sup (fun j : Fin m => runs[j.val].expScalarPeak)⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
