import QuantumAlgorithmResearch.CouplingCPCharacterization.Channel
import QuantumAlgorithmResearch.CouplingCPCharacterization.Classical
import QuantumAlgorithmResearch.CouplingCPCharacterization.Source
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# Exact dynamics of the original trine lift

All identities concern the source sum, not a recurrence assumed as input.
Uniqueness is among all stationary density matrices, not merely pure ones.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization

set_option autoImplicit false

open scoped BigOperators ComplexOrder

@[simp] theorem outcome_add (A B : Operator 3) :
    outcome (A + B) = outcome A + outcome B := by
  simp [outcome, Matrix.mul_add, Matrix.trace_add]

@[simp] theorem outcome_sub (A B : Operator 3) :
    outcome (A - B) = outcome A - outcome B := by
  simp [outcome, Matrix.mul_sub, Matrix.trace_sub]

@[simp] theorem outcome_smul (z : ℂ) (A : Operator 3) :
    outcome (z • A) = z * outcome A := by
  simp [outcome, Matrix.trace_smul]

/-- The actual measured functional contracts by the computed scalar. -/
theorem outcome_sourceLift (t : ℝ) (A : Operator 3) :
    outcome (sourceLift t A) = (rate t : ℂ) * outcome A := by
  rw [sourceLift_eq_measurePrepare]
  simp [measurePrepare, mul_comm]

/-- Closure on the two-dimensional output span, with all coefficients explicit. -/
theorem sourceLift_rankTwo (t : ℝ) (c d : ℂ) :
    sourceLift t (c • target + d • (prepared t - target)) =
      c • target + ((rate t : ℂ) * d) • (prepared t - target) := by
  rw [sourceLift_eq_measurePrepare]
  simp [measurePrepare, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
    mul_comm]

/-- The source lift's iterate on every complex matrix, including nonphysical inputs. -/
theorem iterate_eq (t : ℝ) (m : ℕ) (A : Operator 3) :
    iterate t (m + 1) A = Matrix.trace A • target +
      ((rate t : ℂ) ^ m * outcome A) • (prepared t - target) := by
  induction m with
  | zero =>
      simpa [iterate, measurePrepare] using sourceLift_eq_measurePrepare t A
  | succ m ih =>
      have hs : iterate t (m + 1 + 1) A = sourceLift t (iterate t (m + 1) A) := by
        exact Function.iterate_succ_apply' _ _ _
      rw [show m.succ + 1 = m + 1 + 1 by omega, hs, ih, sourceLift_rankTwo]
      congr 1
      congr 1
      ring

/-- CP-range rates cannot equal one. -/
theorem rate_ne_one (t : ℝ) (hlo : -(1 / 2 : ℝ) ≤ t) :
    (rate t : ℂ) ≠ 1 := by
  intro h
  have hr : rate t = 1 := by exact_mod_cast h
  unfold rate at hr
  linarith

/-- Every stationary density of the prescribed CP lift equals its pure target. -/
theorem stationary_density_eq_target (t : ℝ) (ρ : Operator 3)
    (hlo : -(1 / 2 : ℝ) ≤ t) (_hhi : t ≤ 1)
    (hρ : IsDensityOperator ρ) (hfix : sourceLift t ρ = ρ) : ρ = target := by
  have he : (rate t : ℂ) * outcome ρ = outcome ρ := by
    rw [← outcome_sourceLift, hfix]
  have hz : ((rate t : ℂ) - 1) * outcome ρ = 0 := by
    rw [sub_mul, one_mul, he, sub_self]
  have hzero : outcome ρ = 0 :=
    (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (rate_ne_one t hlo))
  rw [← hfix, sourceLift_eq_measurePrepare]
  simp [measurePrepare, hρ.2, hzero]

/-- Complete frozen dynamics endpoint; physical positivity is separately certified. -/
theorem dynamics_endpoint :
    (∀ (t : ℝ) (m : ℕ) (A : Operator 3),
      iterate t (m + 1) A = Matrix.trace A • target +
        ((rate t : ℂ) ^ m * outcome A) • (prepared t - target)) ∧
    (∀ (t : ℝ) (ρ : Operator 3), -(1 / 2 : ℝ) ≤ t → t ≤ 1 →
      IsDensityOperator ρ → sourceLift t ρ = ρ → ρ = target) :=
  ⟨iterate_eq, stationary_density_eq_target⟩

/-- A whole parameter interval of legal, non-grand source lifts with a unique pure target. -/
theorem cp_not_grand_interval (t : ℝ)
    (hlo : -(1 / 2 : ℝ) ≤ t) (hhi : t < -(1 / 3 : ℝ)) :
    IsLegal (coupling t) ∧ CompletelyPositive (sourceMap t) ∧
    TracePreserving (sourceMap t) ∧ IsPureDensityOperator target ∧
    sourceLift t target = target ∧
    (∀ ρ : Operator 3, IsDensityOperator ρ → sourceLift t ρ = ρ → ρ = target) ∧
    ¬ IsGrand (coupling t) := by
  have ht : t ≤ 1 := by linarith
  refine ⟨coupling_legal t (by linarith) ht,
    sourceMap_completelyPositive t hlo ht, sourceMap_tracePreserving t,
    target_pureDensity, sourceLift_target t, ?_, ?_⟩
  · intro ρ hρ hfix
    exact stationary_density_eq_target t ρ hlo ht hρ hfix
  · intro hg
    have hbound := coupling_grand_lower_bound t hg
    linarith

end QuantumAlgorithmResearch.CouplingCPCharacterization
