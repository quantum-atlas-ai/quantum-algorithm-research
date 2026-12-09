import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurBracketStepMux
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/- Independent exact-type consumer for the final actual same-graph readback.
All signed raw inputs are permitted, including
negative zero. This proves the actual cross-product update; it does not yet
prove valid-bracket iteration, source-weight wiring, loop invariants, root
accuracy or a controlled rotation/preparation circuit. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep.Tests
open Matrix
set_option autoImplicit false
attribute [local irreducible] program q1CosWordProgram booleanSignedExprProgram

private theorem expected_result_step : ∀ (w b qe : ℕ)
    (x : Reg (inputWidth w b)),
    let w0 := originalWeight w b x 0
    let w2 := originalWeight w b x 1
    let A := q1AngleCosineNumerator (2^b) (midpointIndex w b x) qe qe qe
    let keep := decide ((2:ℤ)^(2*qe)*(2*w0)≤A^2*(2*w0+w2))
    (∀ j : Fin (2*(w+1)), result w b qe x
      ⟨j.val,by have := j.isLt; unfold inputWidth; omega⟩ =
      x ⟨j.val,by have := j.isLt; unfold inputWidth; omega⟩) ∧
    (∀ j : Fin b, result w b qe x
      ⟨2*(w+1)+j.val,by have := j.isLt; unfold inputWidth; omega⟩ =
      if keep then midpointBits w b x j else lowerInput w b x j) ∧
    (∀ j : Fin b, result w b qe x
      ⟨2*(w+1)+b+j.val,by have := j.isLt; unfold inputWidth; omega⟩ =
      if keep then upperInput w b x j else midpointBits w b x j) := result_step

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep.result_step
end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep.Tests
