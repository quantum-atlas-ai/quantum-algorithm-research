import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFixedKernelModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFixedSourceModel
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

structure RHWKernelSourceView (d u t : ℕ) where
  previous : RHWFixedSourceView d u t
  kernelCharges : Vector ℕ (d+1)
  kernelCharge : ℕ

/-- One producer/projection; the charged numerical results supply the actual
finite arctangents. This records only the iteration fees, not a full source fee. -/
def rhwKernelSourceRun (d b u s : ℕ) (w : Vector ℤ (d+1)) :
    RHWKernelSourceView d u (rhwHankelTarget d u (rhwQSPBridgeTarget d (s+2))) :=
  let q := rhwQSPBridgeTarget d (s+2)
  let t := rhwHankelTarget d u q
  let previous := paidFiniteRatioRun (2*d) u t (rhwFiniteChebyshevInput d b w)
  let data : GaussianDyadicArray d := ⟨previous.output.precision,Vector.ofFn
    (fun j : Fin (d+1) => previous.output.coefficients[d+j.val]'(by have := j.isLt; omega))⟩
  let projection := rhwHankelProjection d data
  let runs := Vector.ofFn (fun k : Fin (d+1) =>
    let r := rhwKernelGuardedRun d k.val q projection.output
    (⟨rhwFixedPhaseWords r.value,r.charge⟩ : GaussianScanResult RHWDyadicPhaseWords))
  let words := runs.map GaussianScanResult.value
  let fees := runs.map GaussianScanResult.charge
  ⟨⟨previous,data,projection,words,rhwFiniteAtanArray q words⟩,fees,∑ j : Fin (d+1),fees[j.val]⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
