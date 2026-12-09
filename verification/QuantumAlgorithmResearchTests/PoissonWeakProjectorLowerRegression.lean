import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonWeakProjectorLower
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! Independent full expected types for all three low-confidence public endpoints.
The original projector, its rank, the original anchor, every auxiliary size,
and the complete unconditional report event are retained. No supplied frame
or caller correctness certificate occurs in these contracts.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.PoissonWeakProjectorLowerRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical

-- Full original-target positivity contract, with confidence exactly 5/8.
example : ∀ {d : ℕ} (Pi : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (_zero : Fin d),
    IsOrthogonalProjector Pi → Pi ≠ 0 → Pi ≠ 1 → Qatlib.Foundations.PureStateMath.Normalized v →
    ∀ (alpha beta epsilon : ℝ),
    0 < alpha → alpha < beta → beta < 1 →
    0 < epsilon → epsilon ≤ (beta - alpha) / 8 →
    ∀ (k : ℕ) (P : ObservedCircuit (Fin (d * k))), observedWellFormed P →
    ∀ (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d * k))), Qatlib.Foundations.PureStateMath.Normalized psi →
    ∀ (decode : List (ℕ × ℕ) → ℝ),
    (∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ localBaseAmplitude Pi U v → localBaseAmplitude Pi U v ≤ beta →
      (5 / 8 : ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi
        (fun t => decide (|decode t.outcomes - localBaseAmplitude Pi U v| ≤ epsilon))) →
    1 ≤ observedQueryBudget P := @poisson_weak_query_positive

-- Full original-projector phase-gap contract: only the confidence and constant
-- differ from the published poisson_projector_query_lower type.
example : ∀ {d : ℕ} (Pi : Operator d),
    IsOrthogonalProjector Pi → Pi ≠ 0 → Pi ≠ 1 →
    ∀ (alpha beta epsilon rho : ℝ),
    0 < alpha → alpha < beta → beta < 1 →
    0 < epsilon → 0 < rho → rho ≤ 1 →
    2 * epsilon ≤ (1 - (alpha + beta) / 2) * rho →
    5 * ((1 - (alpha + beta) / 2) * rho) ≤ 2 * (beta - alpha) →
    384 ≤ ((d - Matrix.rank Pi : ℕ) : ℝ) * rho ^ 2 →
    ∀ (v : Qatlib.Foundations.PureStateMath.QState (Fin d)), Qatlib.Foundations.PureStateMath.Normalized v →
    ∀ (k : ℕ) (P : ObservedCircuit (Fin (d * k))), observedWellFormed P →
    ∀ (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d * k))), Qatlib.Foundations.PureStateMath.Normalized psi →
    ∀ (decode : List (ℕ × ℕ) → ℝ),
    (∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (5 / 8 : ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi
        (fun t => decide (|decode t.outcomes - poissonBlockAmplitude Pi v U| ≤ epsilon))) →
    (25 : ℝ) / (5184 * rho ^ 2) ≤ observedQueryBudget P :=
  @poisson_weak_projector_query_lower

-- G119: all dimensions, no large-nullity premise and no externally supplied rho.
-- The closed width/8 precision endpoint is preserved.
example : ∀ {d : ℕ} (Pi : Operator d),
    IsOrthogonalProjector Pi → Pi ≠ 0 → Pi ≠ 1 →
    ∀ (alpha beta epsilon : ℝ),
    0 < alpha → alpha < beta → beta < 1 →
    0 < epsilon → epsilon ≤ (beta - alpha) / 8 →
    ∀ (v : Qatlib.Foundations.PureStateMath.QState (Fin d)), Qatlib.Foundations.PureStateMath.Normalized v →
    ∀ (k : ℕ) (P : ObservedCircuit (Fin (d * k))), observedWellFormed P →
    ∀ (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d * k))), Qatlib.Foundations.PureStateMath.Normalized psi →
    ∀ (decode : List (ℕ × ℕ) → ℝ),
    (∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (5 / 8 : ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi
        (fun t => decide (|decode t.outcomes - poissonBlockAmplitude Pi v U| ≤ epsilon))) →
    (poissonRankOneLowerConstant alpha beta / 4) *
      min (((d - Matrix.rank Pi : ℕ) : ℝ) + 1) (1 / epsilon ^ 2) ≤
      observedQueryBudget P := @poisson_weak_projector_uniform_lower

-- The unconditional good-prior event gap is 19/96 at confidence 5/8.
example : 2 * (5 / 8 : ℝ) * (23 / 24) - 1 = 19 / 96 := by
  norm_num

-- Squaring the actual gap gives a strictly stronger coefficient than required.
example : ((19 / 96 : ℝ) ^ 2) / 4 = 361 / 36864 ∧
    (25 / 5184 : ℝ) < 361 / 36864 := by
  norm_num

-- Explicit nontrivial interval: the inherited interval constant is divided by 4.
example : poissonRankOneLowerConstant (1 / 4) (3 / 4) / 4 =
    (25 / 3981312 : ℝ) := by
  norm_num [poissonRankOneLowerConstant]

#print axioms poisson_weak_query_positive
#print axioms poisson_weak_projector_query_lower
#print axioms poisson_weak_projector_uniform_lower

end Qatlib.Tests.PoissonWeakProjectorLowerRegression
