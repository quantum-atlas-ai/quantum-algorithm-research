module

import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLowerProtocol
import Mathlib.Tactic.NormNum

/-! # Strict finite adaptive preparation-query consumer -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.G14SprintLowerProtocolRegression

open scoped ComplexOrder Matrix.Norms.L2Operator
open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower

/-- For the concrete ratio-four-thirds pair, a half-unit score separation forces
positive expected cost even though the older floor cap is zero. The score is from
the actual finite instrument program, with unrestricted classical selection of
the forward or inverse query at each node. -/
theorem rational_adaptive_hard_pair {R : ℕ} (S : ℝ → Fin R) (P : Program 2 R)
    (ρ : Operator 2) (hρ : ρ.PosSemidef) (htrace : (Matrix.trace ρ).re = 1)
    (f : Path P → ℝ) (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1) (Q : ℝ)
    (hgap : (1 / 2 : ℝ) ≤
      prepProtocolScore
        (prepQueryChannel (g14Completion (4 / 3) true) (g14Completion_unitary _ _)) S P ρ f -
      prepProtocolScore
        (prepQueryChannel (g14Completion (4 / 3) false) (g14Completion_unitary _ _)) S P ρ f)
    (hplus : prepProtocolQueries
      (prepQueryChannel (g14Completion (4 / 3) true) (g14Completion_unitary _ _)) S P ρ ≤ Q)
    (hminus : prepProtocolQueries
      (prepQueryChannel (g14Completion (4 / 3) false) (g14Completion_unitary _ _)) S P ρ ≤ Q) :
    1 / 48 ≤ Q := by
  have h := prepProtocolExpectedLower
    (g14Completion (4 / 3) true) (g14Completion (4 / 3) false)
    (g14Completion_unitary _ _) (g14Completion_unitary _ _)
    (χ := 4 / 3) (gap := 1 / 2) (by norm_num) (by norm_num)
    (g14Completion_distance (by norm_num : (0 : ℝ) < 4 / 3)).1
    S P ρ hρ htrace f hf hgap hplus hminus
  norm_num at h
  exact h

/-- An executed inverse call costs one query even when the only terminal state statistic
ignores it, and cap zero stops the same instruction before use. -/
theorem inverse_charge_and_abort (ρ : Operator 2) (htrace : (Matrix.trace ρ).re = 1) :
    let O := prepQueryChannel (g14Completion (4 / 3) true) (g14Completion_unitary _ _)
    let S : ℝ → Fin 1 := fun _ => 0
    let P : Program 2 1 := .query true .halt
    prepProtocolQueries O S P ρ = 1 ∧
      prepProtocolQueries O S (truncateProgram P 0 0) ρ = 0 := by
  dsimp only
  constructor
  · have htotal := path_mass_total (prepQueryChannel (g14Completion (4 / 3) true)
      (g14Completion_unitary _ _)) (fun _ : ℝ => (0 : Fin 1))
      ((.query true .halt) : Program 2 1) ρ
    simpa only [prepProtocolQueries, prepProtocolScore, pathCharge, zero_add,
      Nat.cast_one, mul_one, htrace] using htotal
  · simp [truncateProgram, prepProtocolQueries, prepProtocolScore, pathCharge]

end QuantumAlgorithmResearchTests.G14SprintLowerProtocolRegression
