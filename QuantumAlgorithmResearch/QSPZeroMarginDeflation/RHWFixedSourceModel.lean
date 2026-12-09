import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFixedSolveModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteAtanModel
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure RHWFixedSourceView (d u t : ℕ) where
  previous : PaidFiniteRatioView (2*d) (paidFiniteRatioPlan (2*d) u t).value.k
  data : GaussianDyadicArray d
  projection : RHWHankelProjection d
  words : Vector RHWDyadicPhaseWords (d+1)
  angles : Vector RHWFiniteAngle (d+1)

/-- One Fourier execution and projection feed fixed-precision solves and finite
arctangents. The exact common-denominator R109 solver is not called. -/
def rhwFixedSourceRun (d b u s : ℕ) (w : Vector ℤ (d+1)) :
    RHWFixedSourceView d u (rhwHankelTarget d u (rhwQSPBridgeTarget d (s+2))) :=
  let q := rhwQSPBridgeTarget d (s+2)
  let t := rhwHankelTarget d u q
  let previous := paidFiniteRatioRun (2*d) u t (rhwFiniteChebyshevInput d b w)
  let data : GaussianDyadicArray d := ⟨previous.output.precision,Vector.ofFn
    (fun j : Fin (d+1) => previous.output.coefficients[d+j.val]'(by have := j.isLt; omega))⟩
  let projection := rhwHankelProjection d data
  let words := Vector.ofFn (fun k : Fin (d+1) =>
    rhwFixedPhaseWords (rhwFixedGuardedRun d k.val q projection.output))
  ⟨previous,data,projection,words,rhwFiniteAtanArray q words⟩

noncomputable def rhwFixedSourcePhases {d u t : ℕ} (r : RHWFixedSourceView d u t) (k : ℕ) : ℝ :=
  if h : k<d+1 then rhwFiniteAngleValue r.angles[k] else 0

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
