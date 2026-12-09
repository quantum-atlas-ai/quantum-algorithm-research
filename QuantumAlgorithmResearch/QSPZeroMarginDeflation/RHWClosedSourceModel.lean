import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWClosedInputModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFixedSourceModel
set_option backward.isDefEq.respectTransparency false
/-! Closed-bound finite real-even response generation: choose the strict margin
from the requested accuracy, materialize actual scaled integer words, and call
one existing fixed-precision source execution. A comparison factor may depend
on the target; no original target-independent reference is asserted. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure RHWClosedSourceView (d s : ℕ) where
  scaled : Vector ℤ (d+1)
  previous : RHWFixedSourceView d (s+1)
    (rhwHankelTarget d (s+1) (rhwQSPBridgeTarget d ((s+1)+2)))

def rhwClosedSourceRun (d b s : ℕ) (w : Vector ℤ (d+1)) : RHWClosedSourceView d s :=
  let v := s+1
  let scaled := rhwClosedScaleWords v w
  ⟨scaled,rhwFixedSourceRun d (b+v) v (s+1) scaled⟩

noncomputable def rhwClosedSourcePhases {d s : ℕ} (r : RHWClosedSourceView d s) : ℕ → ℝ :=
  rhwFixedSourcePhases r.previous

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
