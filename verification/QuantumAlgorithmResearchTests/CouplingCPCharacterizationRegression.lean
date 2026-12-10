import QuantumAlgorithmResearch.CouplingCPCharacterization.Dynamics
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Independent complete-type consumers for the CP coupling batch -/
namespace Tests.CouplingCPCharacterization

open QuantumAlgorithmResearch.CouplingCPCharacterization
open scoped BigOperators

set_option autoImplicit false

-- These three expectations restate the canonical frozen contracts, not aliases
-- chosen by the proof authors. The research contract file is never imported.
example :
    (∀ t : ℝ, -1 ≤ t → t ≤ 1 → IsLegal (coupling t)) ∧
    (∀ t : ℝ, -1 ≤ t → t ≤ 1 → (IsGrand (coupling t) ↔ -(1 / 3 : ℝ) ≤ t)) :=
  classical_endpoint

example :
    (∀ (t : ℝ) (A : Operator 3), sourceLift t A = measurePrepare t A) ∧
    IsPureDensityOperator target ∧
    IsPureDensityOperator effect ∧
    (∀ t : ℝ, TracePreserving (sourceMap t)) ∧
    (∀ t : ℝ, t ≤ 1 → (CompletelyPositive (sourceMap t) ↔ -(1 / 2 : ℝ) ≤ t)) ∧
    (∀ t : ℝ, sourceLift t target = target) :=
  channel_endpoint

example :
    (∀ (t : ℝ) (m : ℕ) (A : Operator 3),
      iterate t (m + 1) A = Matrix.trace A • target +
        ((rate t : ℂ) ^ m * outcome A) • (prepared t - target)) ∧
    (∀ (t : ℝ) (ρ : Operator 3), -(1 / 2 : ℝ) ≤ t → t ≤ 1 →
      IsDensityOperator ρ → sourceLift t ρ = ρ → ρ = target) :=
  dynamics_endpoint

-- A genuine source coupling and channel, not merely a PSD auxiliary matrix.
example (t : ℝ) (hlo : -(1 / 2 : ℝ) ≤ t) (hhi : t < -(1 / 3 : ℝ)) :
    IsLegal (coupling t) ∧ CompletelyPositive (sourceMap t) ∧
    TracePreserving (sourceMap t) ∧ IsPureDensityOperator target ∧
    sourceLift t target = target ∧
    (∀ ρ : Operator 3, IsDensityOperator ρ → sourceLift t ρ = ρ → ρ = target) ∧
    ¬ IsGrand (coupling t) := cp_not_grand_interval t hlo hhi

example : IsGrand (coupling (-(1 / 3 : ℝ))) :=
  coupling_grand_of_lower_bound _ (by norm_num) (by norm_num)

example : ¬ IsGrand (coupling (-(1 / 2 : ℝ))) := trine_not_grand

example : CompletelyPositive (sourceMap (-(1 / 2 : ℝ))) :=
  sourceMap_completelyPositive _ (by norm_num) (by norm_num)

example : ¬ CompletelyPositive (sourceMap (-1)) := by
  rw [sourceMap_completelyPositive_iff (-1) (by norm_num)]
  norm_num

-- The literal stationary ratios and source qsample are computed, not promised.
example (t : ℝ) (A : Operator 3) : weightedSourceLift t A = sourceLift t A :=
  weightedSourceLift_eq_sourceLift t A

example : target = fun x y => qsample x * star (qsample y) :=
  target_eq_qsample_outer

example : (∀ x : Point, 0 < stationary x) ∧ (∑ x : Point, stationary x) = 1 ∧
    (∀ a : Point, (∑ x : Point, kernel a x * stationary x) = stationary a) :=
  ⟨stationary_pos, stationary_sum, kernel_stationary⟩

-- Endpoints and literal off-diagonal terms catch accidental classicalization.
example : coupling (-(1 / 2 : ℝ)) 0 1 0 1 = 1 / 4 := by
  norm_num [coupling, correlation, Fin.ext_iff]

example : coupling (-(1 / 2 : ℝ)) 0 0 0 1 = 1 / 12 := by
  norm_num [coupling, correlation, Fin.ext_iff]

example : binaryWitness (coupling (-(1 / 2 : ℝ))) = -(1 / 2 : ℝ) := by
  rw [binaryWitness_coupling]
  norm_num

example (A : Operator 3) : sourceLift 1 A = Matrix.trace A • target := by
  rw [sourceLift_eq_measurePrepare]
  simp [measurePrepare, prepared]

example : iterate (-(1 / 2 : ℝ)) 2 effect =
    target + (1 / 2 : ℂ) • (prepared (-(1 / 2 : ℝ)) - target) := by
  rw [show 2 = 1 + 1 from rfl, iterate_eq]
  norm_num [rate]

#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.classical_endpoint
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.channel_endpoint
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.dynamics_endpoint
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.cp_not_grand_interval

end Tests.CouplingCPCharacterization
