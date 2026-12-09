import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.InstrumentMachineUniformLower
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum

/-! Uniform native expected-query lower interfaces and their positive-cost consequence. -/

set_option autoImplicit false

namespace Qatlib.Tests.InstrumentMachineUniformLowerRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical ComplexOrder ENNReal

-- Literal dimension lower type: no finite-control, AST or per-seed budget premise.
example {d r : ℕ} {C : Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (p : FinDist (Fin r)) (M : Fin r → InstrumentMachine (d*k) C)
    (hM : ∀ j, instrumentMachineWellFormed (M j)) (c : Fin r → C)
    (sigma : Fin r → Operator (d*k)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → C → Bool → List (ℕ×ℕ) → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      ENNReal.ofReal (2/3:ℝ) ≤ instrumentMachineSeedInfiniteHaltMass p M
        (amplitudeOracleLift k U) c sigma
        (fun j e z rec => decide (|decode j e z rec-poissonBlockAmplitude Pi v U| ≤ epsilon)))
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      instrumentMachineSeedInfiniteExpectedQueries p M (amplitudeOracleLift k U) c sigma ≤
        ENNReal.ofReal Q) :
    (poissonAllRankLowerConstant alpha beta/96)*min (d:ℝ) (1/epsilon^2) ≤ Q :=
  instrument_machine_expected_uniform_lower Pi hPi h0 h1 alpha beta epsilon
    ha hab hb he hew v hv k p M hM c sigma hsigma decode Q hQ0 hsuccess hQ

-- Literal combined endpoint, retaining the maximum and the original promise domain.
example {d r : ℕ} {C : Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (p : FinDist (Fin r)) (M : Fin r → InstrumentMachine (d*k) C)
    (hM : ∀ j, instrumentMachineWellFormed (M j)) (c : Fin r → C)
    (sigma : Fin r → Operator (d*k)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → C → Bool → List (ℕ×ℕ) → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      ENNReal.ofReal (2/3:ℝ) ≤ instrumentMachineSeedInfiniteHaltMass p M
        (amplitudeOracleLift k U) c sigma
        (fun j e z rec => decide (|decode j e z rec-poissonBlockAmplitude Pi v U| ≤ epsilon)))
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      instrumentMachineSeedInfiniteExpectedQueries p M (amplitudeOracleLift k U) c sigma ≤
        ENNReal.ofReal Q) :
    max ((1-beta)/(12*epsilon))
      ((poissonAllRankLowerConstant alpha beta/96)*min (d:ℝ) (1/epsilon^2)) ≤ Q :=
  instrument_machine_expected_combined_lower Pi hPi h0 h1 alpha beta epsilon
    ha hab hb he hew v hv k p M hM c sigma hsigma decode Q hQ0 hsuccess hQ

-- This consequence uses the dimension lower and its actual constant positivity,
-- rather than the separate precision endpoint or its positive query floor.
example {d r : ℕ} {C : Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (p : FinDist (Fin r)) (M : Fin r → InstrumentMachine (d*k) C)
    (hM : ∀ j, instrumentMachineWellFormed (M j)) (c : Fin r → C)
    (sigma : Fin r → Operator (d*k)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → C → Bool → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      ENNReal.ofReal (2/3:ℝ) ≤ instrumentMachineSeedInfiniteHaltMass p M
        (amplitudeOracleLift k U) c sigma
        (fun j e z rec => decide (|decode j e z rec-poissonBlockAmplitude Pi v U| ≤ epsilon))) :
    ¬ (∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      instrumentMachineSeedInfiniteExpectedQueries p M (amplitudeOracleLift k U) c sigma ≤ 0) := by
  intro hzero
  have h := instrument_machine_expected_uniform_lower Pi hPi h0 h1 alpha beta epsilon
    ha hab hb he hew v hv k p M hM c sigma hsigma decode 0 (by norm_num) hsuccess (by
      intro U hU hlo hhi
      simpa only [ENNReal.ofReal_zero] using hzero U hU hlo hhi)
  have hd : 0 < d := by
    by_contra hnot
    have hd0 : d = 0 := by omega
    subst d
    exact h0 (Subsingleton.elim _ _)
  have hconstant : 0 < poissonAllRankLowerConstant alpha beta :=
    poisson_allRank_constant_pos alpha beta ha hab hb
  have hmin : 0 < min (d:ℝ) (1/epsilon^2) :=
    lt_min (Nat.cast_pos.mpr hd) (by positivity)
  have hpositive : 0 <
      (poissonAllRankLowerConstant alpha beta/96)*min (d:ℝ) (1/epsilon^2) :=
    mul_pos (div_pos hconstant (by norm_num)) hmin
  exact (not_le_of_gt hpositive) h

end Qatlib.Tests.InstrumentMachineUniformLowerRegression
