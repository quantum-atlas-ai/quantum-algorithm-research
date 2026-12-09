module

public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitBasic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Scalar certificate for the deterministic qubit error

Exact expansion of the frozen construction leaves a nonnegative residual
on the full probability interval. Matrix-to-scalar transport is separate.
-/

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubit

theorem scalar_error_factor (a : ℝ) (hd : 2 - a ≠ 0) :
    (8 * a / 9 - a / (2 - a)) ^ 2 +
        2 * a * (1 - a) * (2 / 3 - (2 - a)⁻¹) ^ 2 =
      1 / 81 - 2 * (1 - a) * (2 * a - 1) ^ 2 / (81 * (2 - a)) := by
  field_simp
  ring

theorem scalar_error_sq_le (a : ℝ) (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (8 * a / 9 - a / (2 - a)) ^ 2 +
      2 * a * (1 - a) * (2 / 3 - (2 - a)⁻¹) ^ 2 ≤ (1 / 81 : ℝ) := by
  have hd : 0 < 2 - a := by linarith
  rw [scalar_error_factor a (ne_of_gt hd)]
  have hp : 0 ≤ 2 * (1 - a) * (2 * a - 1) ^ 2 / (81 * (2 - a)) := by
    positivity
  linarith

end QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubit
