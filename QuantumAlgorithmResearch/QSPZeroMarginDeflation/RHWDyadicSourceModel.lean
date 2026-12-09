import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWDyadicSolveModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWQSPBridgeModel
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure RHWDyadicPhaseWords where
  precision : ℕ
  first : ℤ
  second : ℤ
  iterations : ℕ
  deriving Repr, DecidableEq

def rhwDyadicPhaseWords {d k : ℕ} (r : RHWDyadicResult d k) : RHWDyadicPhaseWords :=
  ⟨r.precision,rhwDyadicWord r.words (Sum.inl ⟨0,by omega⟩),
    rhwDyadicWord r.words (Sum.inr ⟨0,by omega⟩),r.iterations⟩

noncomputable def rhwDyadicWordAngle (w : RHWDyadicPhaseWords) : ℝ :=
  Real.arctan ((w.second:ℝ)/(w.first:ℝ))

structure RHWDyadicSourceView (d u t : ℕ) where
  previous : PaidFiniteRatioView (2*d) (paidFiniteRatioPlan (2*d) u t).value.k
  data : GaussianDyadicArray d
  projection : RHWHankelProjection d
  words : Vector RHWDyadicPhaseWords (d+1)

/-- One Fourier production and projection, followed by materialized numerical solves. -/
def rhwDyadicSourceRun (d b u s : ℕ) (w : Vector ℤ (d+1)) :
    RHWDyadicSourceView d u (rhwHankelTarget d u (rhwQSPBridgeTarget d (s+1))) :=
  let q := rhwQSPBridgeTarget d (s+1)
  let t := rhwHankelTarget d u q
  let previous := paidFiniteRatioRun (2*d) u t (rhwFiniteChebyshevInput d b w)
  let data : GaussianDyadicArray d := ⟨previous.output.precision,Vector.ofFn
    (fun j : Fin (d+1) => previous.output.coefficients[d+j.val]'(by have := j.isLt; omega))⟩
  let p := rhwHankelProjection d data
  let words := Vector.ofFn (fun k : Fin (d+1) =>
    rhwDyadicPhaseWords (rhwDyadicGuardedRun d k.val q p.output))
  ⟨previous,data,p,words⟩

noncomputable def rhwDyadicSourcePhases {d u t : ℕ} (r : RHWDyadicSourceView d u t) (k : ℕ) : ℝ :=
  if h : k<d+1 then rhwDyadicWordAngle r.words[k] else 0

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
