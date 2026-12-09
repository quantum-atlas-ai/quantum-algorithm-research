import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonWeakAllRankLower
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! Independent full-type binding for the 5/8-success all-rank endpoint.
This is the finite pure-input structural maximum-path cost contract. No rank,
spectral frame, large-data or product-state premise is added. -/
set_option autoImplicit false
set_option warningAsError true

namespace Tests.PoissonWeakAllRankLowerRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical

example (alpha beta : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1) :
    0 < poissonAllRankLowerConstant alpha beta/4 :=
  div_pos (poisson_allRank_constant_pos alpha beta ha hab hb) (by norm_num)

example {d : ℕ} (Pi : Operator d) (hPi : IsOrthogonalProjector Pi)
    (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (k : ℕ) (P : ObservedCircuit (Fin (d*k))) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d*k))) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (5/8:ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi
        (fun t => decide (|decode t.outcomes-poissonBlockAmplitude Pi v U| ≤ epsilon))) :
    (poissonAllRankLowerConstant alpha beta/4) * min (d:ℝ) (1/epsilon^2) ≤
      observedQueryBudget P :=
  poisson_weak_allRank_uniform_lower Pi hPi h0 h1 alpha beta epsilon ha hab hb
    he hew v hv k P hP psi hpsi decode hsuccess

example : 0 < poissonAllRankLowerConstant (3/5) (4/5)/4 :=
  div_pos (poisson_allRank_constant_pos _ _
    (by norm_num) (by norm_num) (by norm_num)) (by norm_num)

-- This interval is fixed by complementing the two endpoints.
example : poissonAllRankLowerConstant (3/5) (4/5)/4 = (25/14155776:ℝ) := by
  have ha : Real.sqrt (1-(4/5:ℝ)^2) = 3/5 := by
    rw [show 1-(4/5:ℝ)^2 = (3/5:ℝ)^2 by norm_num,
      Real.sqrt_sq (by norm_num : 0 ≤ (3/5:ℝ))]
  have hb : Real.sqrt (1-(3/5:ℝ)^2) = 4/5 := by
    rw [show 1-(3/5:ℝ)^2 = (4/5:ℝ)^2 by norm_num,
      Real.sqrt_sq (by norm_num : 0 ≤ (4/5:ℝ))]
  dsimp only [poissonAllRankLowerConstant]
  rw [ha, hb]
  norm_num [poissonRankOneLowerConstant]

-- The original constant retains the large-transformed-error fallback.
example (alpha beta : ℝ) :
    poissonAllRankLowerConstant alpha beta/4 ≤
      (Real.sqrt (1-alpha^2)-Real.sqrt (1-beta^2))^2 /
        (64*(beta/Real.sqrt (1-beta^2))^2) := by
  have hc : poissonAllRankLowerConstant alpha beta ≤
      (Real.sqrt (1-alpha^2)-Real.sqrt (1-beta^2))^2 /
        (64*(beta/Real.sqrt (1-beta^2))^2) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hn : 0 ≤ (Real.sqrt (1-alpha^2)-Real.sqrt (1-beta^2))^2 /
      (64*(beta/Real.sqrt (1-beta^2))^2) := by positivity
  linarith

#print axioms poisson_weak_allRank_uniform_lower
end Tests.PoissonWeakAllRankLowerRegression
