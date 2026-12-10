module

public import QuantumAlgorithmResearch.NsdeWiener.ItoIntegratedStability
public import Mathlib.Analysis.Normed.Group.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!

# Restart bounds for additive defects with small partial sums

A projected physical checkpoint can be compared with the shifted
reference point. The increment of the accumulated defect cancels, and
the existing integrated kernel transports the translation error.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open MeasureTheory
open scoped BigOperators

/-- A checkpoint projection bound toward the shifted reference point
allows the increment of the cumulative defect to cancel. The term
remaining in the local error is the translation defect of the flow. -/
public theorem recentered_projected_step_le
    {E : Type*} [NormedAddCommGroup E]
    (flow : E → E) (x xNext target targetNext raw shift shiftNext remainder : E)
    (kernel gain defect projectionError : ℝ)
    (hRaw : raw = flow x + (shiftNext - shift) + remainder)
    (hProject : ‖xNext - (targetNext + shiftNext)‖ ≤
      ‖raw - (targetNext + shiftNext)‖ + projectionError)
    (hFlow : ‖flow (x - shift) - targetNext‖ ≤ kernel * ‖x - shift - target‖)
    (hTranslate : ‖flow x - flow (x - shift) - shift‖ ≤ gain * ‖shift‖)
    (hRemainder : ‖remainder‖ ≤ defect) :
    ‖xNext - shiftNext - targetNext‖ ≤
      kernel * ‖x - shift - target‖ + (defect + projectionError + gain * ‖shift‖) := by
  have hNext : xNext - shiftNext - targetNext = xNext - (targetNext + shiftNext) := by
    abel
  have hSplit : raw - (targetNext + shiftNext) =
      (flow x - flow (x - shift) - shift + (flow (x - shift) - targetNext)) + remainder := by
    rw [hRaw]
    abel
  have hRawBound :
      ‖raw - (targetNext + shiftNext)‖ ≤ gain * ‖shift‖ + kernel * ‖x - shift - target‖ + defect := by
    rw [hSplit]
    calc
      _ ≤ ‖flow x - flow (x - shift) - shift + (flow (x - shift) - targetNext)‖ + ‖remainder‖ :=
        norm_add_le _ _
      _ ≤ (‖flow x - flow (x - shift) - shift‖ + ‖flow (x - shift) - targetNext‖) +
          ‖remainder‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add hTranslate hFlow) hRemainder
  rw [hNext]
  calc
    _ ≤ ‖raw - (targetNext + shiftNext)‖ + projectionError := hProject
    _ ≤ (gain * ‖shift‖ + kernel * ‖x - shift - target‖ + defect) + projectionError :=
      add_le_add hRawBound le_rfl
    _ = _ := by ring

/-- Integrated restart propagation preserves the cancellation of
cumulative increments across a grid of physical checkpoints. The
endpoint displacement is charged once along with the transported local
defects and the flow translation errors. -/
public theorem recentered_restart_integrated_bound
    {E : Type*} [NormedAddCommGroup E]
    (grid gain defect projectionError : ℕ → ℝ) (rate : ℝ → ℝ)
    (flow : ℕ → E → E) (x target raw shift remainder : ℕ → E)
    (hIntegrable : ∀ i, IntervalIntegrable rate volume (grid i) (grid (i + 1)))
    (hRaw : ∀ i, raw i = flow i (x i) + (shift (i + 1) - shift i) + remainder i)
    (hProject : ∀ i, ‖x (i + 1) - (target (i + 1) + shift (i + 1))‖ ≤
      ‖raw i - (target (i + 1) + shift (i + 1))‖ + projectionError i)
    (hFlow : ∀ i, ‖flow i (x i - shift i) - target (i + 1)‖ ≤
      Real.exp (∫ t in grid i..grid (i + 1), rate t) * ‖x i - shift i - target i‖)
    (hTranslate : ∀ i, ‖flow i (x i) - flow i (x i - shift i) - shift i‖ ≤ gain i * ‖shift i‖)
    (hRemainder : ∀ i, ‖remainder i‖ ≤ defect i)
    (m : ℕ) :
    ‖x m - target m‖ ≤ ‖shift m‖ +
      (‖x 0 - shift 0 - target 0‖ * Real.exp (∫ t in grid 0..grid m, rate t) +
        ∑ i ∈ Finset.Ico 0 m, (defect i + projectionError i + gain i * ‖shift i‖) *
          Real.exp (∫ t in grid (i + 1)..grid m, rate t)) := by
  let err (i : ℕ) := ‖x i - shift i - target i‖
  let errStep (i : ℕ) := defect i + projectionError i + gain i * ‖shift i‖
  have hStep (i : ℕ) :
      err (i + 1) ≤ Real.exp (∫ t in grid i..grid (i + 1), rate t) * err i + errStep i :=
    recentered_projected_step_le (flow i) (x i) (x (i + 1)) (target i) (target (i + 1))
      (raw i) (shift i) (shift (i + 1)) (remainder i) _ (gain i) (defect i) (projectionError i)
      (hRaw i) (hProject i) (hFlow i) (hTranslate i) (hRemainder i)
  have hBound := restart_integrated_kernel_bound grid err errStep rate hIntegrable hStep m
  have hDecomp : x m - target m = (x m - shift m - target m) + shift m := by
    abel
  calc
    _ ≤ err m + ‖shift m‖ := by rw [hDecomp]; exact norm_add_le _ _
    _ = ‖shift m‖ + err m := add_comm _ _
    _ ≤ _ := add_le_add le_rfl hBound

end QuantumAlgorithmResearch.NsdeWiener
