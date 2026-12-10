import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MachinStateSize
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

-- The exact original atan fields are encoded, rather than normalized values.
example {v b : ℕ} (hv : 0 < v) (hvb : v ≤ 2 ^ b) (L : ℕ) :
    (PaidMachinStateFrontend.input (v ^ (2 * L + 1)) (2 * L + 1)
      (RedundantMachinRecurrence.parity L)
      (RedundantCayley.atan (div (ofNat 1) (ofNat v)) L)).length ≤
      8 * (b + 4) * L ^ 2 + 12 * b * L + 6 * b + 36 * L + 34 := by
  simpa only [MachinStateSize.encodeExpected, MachinStateSize.encodeState,
    RedundantMachinRecurrence.expected, MachinStateSize.lengthBound_closed_form] using
    MachinStateSize.length_bound hv hvb L

-- Every actual prefix trajectory is charged against the same endpoint width.
example {v b : ℕ} (hv : 0 < v) (hvb : v ≤ 2 ^ b) {j L : ℕ} (hj : j ≤ L) :
    (PaidMachinStateFrontend.input
      (((RedundantMachinRecurrence.advance v hv)^[j] (RedundantMachinRecurrence.initial v hv)).power)
      (((RedundantMachinRecurrence.advance v hv)^[j] (RedundantMachinRecurrence.initial v hv)).odd)
      (((RedundantMachinRecurrence.advance v hv)^[j] (RedundantMachinRecurrence.initial v hv)).negative)
      (((RedundantMachinRecurrence.advance v hv)^[j] (RedundantMachinRecurrence.initial v hv)).acc)).length ≤
      8 * (b + 4) * L ^ 2 + 12 * b * L + 6 * b + 36 * L + 34 := by
  simpa only [MachinStateSize.encodeState, RedundantMachinRecurrence.run,
    MachinStateSize.lengthBound_closed_form] using
    MachinStateSize.run_trajectory_length_bound hv hvb hj

example (b : ℕ) {j L : ℕ} (hj : j ≤ L) :
    MachinStateSize.lengthBound b j ≤ MachinStateSize.lengthBound b L :=
  MachinStateSize.mono_L b hj

example (b : ℕ) : MachinStateSize.lengthBound b 0 = 6 * b + 34 := by
  rw [MachinStateSize.lengthBound_closed_form]
  simp

example : MachinStateSize.encodeExpected 5 0 (by decide) =
    PaidMachinStateFrontend.input 5 1 false (ofNat 0) := rfl

-- The two-term accumulator retains redundant cancellation in its numerator.
example : MachinStateSize.encodeExpected 5 2 (by decide) =
    PaidMachinStateFrontend.input 3125 5 false
      (⟨(375, 5), (1875, 0), by decide⟩ : Frac) := rfl
