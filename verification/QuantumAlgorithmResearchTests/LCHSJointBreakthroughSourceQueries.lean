module

public import QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalSourceQueries

import Mathlib.Tactic.Positivity

public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol
open QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalSourceQueries
open scoped BigOperators Classical ComplexOrder

namespace QuantumAlgorithmResearchTests.LCHSJointBreakthrough

/-- The promised hard pair's local channel bound and readout gap force a
lower bound on the expected source calls of the actual finite protocol. -/
theorem promised_record_gap_source_queries {D R : ℕ}
    (O O₀ : Bool → QuantumChannel D D) (S : ℝ → Fin R)
    (P : Program D R) (ρ : Operator D) (hρ : ρ.PosSemidef)
    (γ s τ₀ : ℝ) (hs : 0 < s) (hτ : 0 < τ₀)
    (hlocal : ∀ mode (X : Operator D), X.PosSemidef →
      Matrix.traceNorm ((O mode).map X - (O₀ mode).map X) / 2 ≤
        (2 * τ₀ / s) * (Matrix.trace X).re)
    (hgap : γ ≤ recordDistance O O₀ S P ρ ρ) :
    γ * s / (2 * τ₀) ≤
      ∑ p : Path P, ((pathCharge P p).1 : ℝ) * (Matrix.trace (pathMap O₀ S P p ρ)).re := by
  have h := hgap.trans
    (recordDistance_le_expectedSourceQueries O O₀ S (2 * τ₀ / s) hlocal P ρ hρ)
  have hmul : γ * s ≤ expectedSourceQueries O₀ S P ρ * (2 * τ₀) := by
    calc
      _ ≤ ((2 * τ₀ / s) * expectedSourceQueries O₀ S P ρ) * s :=
        mul_le_mul_of_nonneg_right h hs.le
      _ = _ := by
        rw [mul_comm (2 * τ₀ / s) _, mul_assoc, div_mul_cancel₀ _ hs.ne']
  exact (div_le_iff₀ (by positivity)).mpr hmul

end QuantumAlgorithmResearchTests.LCHSJointBreakthrough
