module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.FinitePhaseReadout

/-!
oq_verifies: explicit-qls-query-to-gate-gap

The numerical inverse Fourier word preserves the folded decoding event
for the actual finite phase register.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open ExplicitQLS
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout

namespace QuantumAlgorithmResearchTests.ExplicitQLSFinitePhase

/-- The measured word and its local matrix count refer to the same
finite-precision inverse Fourier run. -/
theorem finitePhaseConsumer (m : ℕ) (hm : 0 < m) (θ φ : ℝ)
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi / 2) (hφ : φ = θ / Real.pi ∨ φ = -(θ / Real.pi)) :
    let C := FinitePhaseReadout.inverseWord m
    Size C = m + m * (m - 1) / 2 + m / 2 ∧ QueryCount C = 0 ∧
      3 / 4 ≤ MeasureProb (Run (1 : Matrix (Reg m) (Reg m) ℂ) C
        (relabelState (bitVecEquiv m).symm (offGridPhase (2 ^ m) φ)))
        (FinitePhaseReadout.windowEvent m θ) := by
  have h := FinitePhaseReadout.inverseWord_resources m
  exact ⟨h.1, h.2, FinitePhaseReadout.inverseWord_window m hm θ φ hθ0 hθπ hφ⟩

#print axioms FinitePhaseReadout.windowEvent
#print axioms FinitePhaseReadout.inverseWord
#print axioms FinitePhaseReadout.window_of_error
#print axioms FinitePhaseReadout.inverseWord_window
#print axioms FinitePhaseReadout.inverseWord_resources
#print axioms finitePhaseConsumer

end QuantumAlgorithmResearchTests.ExplicitQLSFinitePhase
