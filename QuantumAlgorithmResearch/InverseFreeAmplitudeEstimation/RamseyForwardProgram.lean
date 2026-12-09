import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.LocalPinchingWord
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath

/-!
# Chronological execution of the ordinary four-pulse word

The chronological list is the reverse of G7's operator-product list, not its
adjoint. Unknown gates occur only as ordinary `.query` instructions. Matrix
powers below are proved semantics, never inserted as free known gates.
-/

set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

noncomputable def ramseyForwardWord {I : Type}
    (U0 G1 G2 G3 : Matrix I I ℂ) : Circuit I :=
  [.gate G3, .query, .gate U0.conjTranspose, .gate G3,
   .gate G2, .query, .gate U0.conjTranspose, .gate G2,
   .gate G1, .query, .gate U0.conjTranspose, .gate G1,
   .query, .gate U0.conjTranspose]

private theorem ramsey_forward_run
    {I : Type} [Fintype I] [DecidableEq I]
    (U U0 G1 G2 G3 : Matrix I I ℂ) (psi : Qatlib.Foundations.PureStateMath.QState I) :
    Run U (ramseyForwardWord U0 G1 G2 G3) psi =
      ApplyGate (localPinchingBlock U U0 G1 G2 G3) psi := by
  simp only [ramseyForwardWord, Run, ApplyGate, localPinchingBlock,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

theorem ramsey_forward_power_run_cost
    {I : Type} [Fintype I] [DecidableEq I]
    (U U0 G1 G2 G3 : Matrix I I ℂ) (q : ℕ) (psi : Qatlib.Foundations.PureStateMath.QState I) :
    Run U (RepeatCircuit (ramseyForwardWord U0 G1 G2 G3) q) psi =
      ApplyGate ((localPinchingBlock U U0 G1 G2 G3) ^ q) psi ∧
    QueryCount (RepeatCircuit (ramseyForwardWord U0 G1 G2 G3) q) = 4 * q ∧
    GateCount (RepeatCircuit (ramseyForwardWord U0 G1 G2 G3) q) = 10 * q := by
  refine ⟨?_, ?_, ?_⟩
  · induction q generalizing psi with
    | zero => simp [RepeatCircuit, Run, ApplyGate]
    | succ q ih =>
      rw [RepeatCircuit, run_append, ramsey_forward_run, ih]
      simp only [ApplyGate, Matrix.mulVec_mulVec, pow_succ]
  · simp [queryCount_repeatCircuit, ramseyForwardWord, Nat.mul_comm]
  · simp [gateCount_repeatCircuit, ramseyForwardWord, Nat.mul_comm]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
