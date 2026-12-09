import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryReinsertionModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRootSafeModel
set_option backward.isDefEq.respectTransparency false
/-! One actual finite zero-free factor is consumed by the reinsertion run.
The root-count guard protects the absolute product error. This is a known-root
postprocessor, not a locator or an exact complement for the original input. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure BoundaryReinsertionCanonicalRun (d u : ℕ) where
  target : GaussianScanResult ℕ
  factor : StrictRootSafeView d u
  reinsertion : BoundaryReinsertionRun

def boundaryCanonicalReinsertion (d u t : ℕ) (input : GaussianDyadicArray d)
    (roots : List GaussianIntegerFraction) : BoundaryReinsertionCanonicalRun d u :=
  let target := gaussianScanNatAdd t roots.length
  let factor := strictRootSafeRun d u target.value input
  let output := boundaryReinsertionOutput factor.previous.output roots
  ⟨target,factor,output⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
