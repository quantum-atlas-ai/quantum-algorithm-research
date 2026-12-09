import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteAtanModel
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure RHWFiniteAngleSourceView (d u s : ℕ) where
  previous : RHWDyadicSourceView d u (rhwHankelTarget d u (rhwQSPBridgeTarget d ((s+1)+1)))
  angles : Vector RHWFiniteAngle (d+1)

/-- One actual numerical source run followed by one array of finite angle words.
The previous path and the new arctangent each receive half the error budget. -/
def rhwFiniteAngleSourceRun (d b u s : ℕ) (w : Vector ℤ (d+1)) : RHWFiniteAngleSourceView d u s :=
  let previous := rhwDyadicSourceRun d b u (s+1) w
  ⟨previous,rhwFiniteAtanArray (rhwQSPBridgeTarget d (s+1)) previous.words⟩

/-- Decoding finite returned angle words is not a new transcendental call. -/
noncomputable def rhwFiniteAngleSourcePhases {d u s : ℕ} (r : RHWFiniteAngleSourceView d u s) (k : ℕ) : ℝ :=
  if h : k<d+1 then rhwFiniteAngleValue r.angles[k] else 0

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
