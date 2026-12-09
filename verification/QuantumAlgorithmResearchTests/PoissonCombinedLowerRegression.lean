import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonCombinedLower
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.PoissonCombinedLowerRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical ComplexOrder

example {d s : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (p : FinDist (Fin s)) (P : Fin s → ObservedCircuit (Fin (d*k)))
    (hP : ∀ j, observedWellFormed (P j)) (N : ℕ)
    (hN : ∀ j, observedQueryBudget (P j) ≤ N)
    (rho : Operator (d*k)) (hrho : IsDensityOperator rho)
    (decode : Fin s → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, ∀ hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (2/3:ℝ) ≤ amplitudeSeedEventMass p P hP (amplitudeOracleLift k U)
        (amplitude_oracle_lift_unitary k U hU) rho
        (fun j rec => |decode j rec-poissonBlockAmplitude Pi v U| ≤ epsilon)) :
    max ((1-beta)/(12*epsilon))
      (poissonAllRankLowerConstant alpha beta * min (d:ℝ) (1/epsilon^2)) ≤ (N:ℝ) :=
  poisson_seed_mixed_combined_lower Pi hPi h0 h1 alpha beta epsilon
    ha hab hb he hew v hv k p P hP N hN rho hrho decode hsuccess


private noncomputable def mixedInput : Operator 2 := Matrix.diagonal ![(1/2:ℂ),1/2]
private theorem mixed_input_density : IsDensityOperator mixedInput := by
  constructor
  · rw [mixedInput, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num [Complex.nonneg_iff]
  · norm_num [mixedInput, Matrix.trace, Fin.sum_univ_succ]

private noncomputable def seeds : FinDist (Fin 2) where
  prob j := if j = 0 then 1/4 else 3/4
  nonneg j := by split_ifs <;> norm_num
  sum_one := by norm_num [Fin.sum_univ_succ]

private noncomputable def target : Operator 2 := outerProduct (Qatlib.Foundations.PureStateMath.Ket 0)
private theorem target_valid : IsOrthogonalProjector target :=
  isOrthogonalProjector_outerProduct (normalized_ket 0)
private theorem target_nonzero : target ≠ 0 := by
  intro h
  have h0 := congrArg (fun M : Operator 2 => M 0 0) h
  norm_num [target, outerProduct, Qatlib.Foundations.PureStateMath.Ket] at h0
private theorem target_nonidentity : target ≠ 1 := by
  intro h
  have h1 := congrArg (fun M : Operator 2 => M 1 1) h
  norm_num [target, outerProduct, Qatlib.Foundations.PureStateMath.Ket, Matrix.one_apply] at h1

-- The common input is genuinely mixed, not a pure state in disguise.
example : mixedInput * mixedInput ≠ mixedInput := by
  intro h
  have h0 := congrArg (fun M : Operator 2 => M 0 0) h
  norm_num [mixedInput, Matrix.mul_apply, Fin.sum_univ_succ] at h0

-- A concrete mixed/biased-seed instance consumes the combined endpoint.
example (P : Fin 2 → ObservedCircuit (Fin (2*1)))
    (hP : ∀ j, observedWellFormed (P j)) (N : ℕ)
    (hN : ∀ j, observedQueryBudget (P j) ≤ N)
    (decode : Fin 2 → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator 2, ∀ hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ,
      (1/4:ℝ) ≤ poissonBlockAmplitude target (Qatlib.Foundations.PureStateMath.Ket 1) U →
      poissonBlockAmplitude target (Qatlib.Foundations.PureStateMath.Ket 1) U ≤ (3/4:ℝ) →
      (2/3:ℝ) ≤ amplitudeSeedEventMass seeds P hP (amplitudeOracleLift 1 U)
        (amplitude_oracle_lift_unitary 1 U hU) mixedInput
        (fun j rec => |decode j rec-poissonBlockAmplitude target (Qatlib.Foundations.PureStateMath.Ket 1) U| ≤ (1/128:ℝ))) :
    3 ≤ N := by
  have h := poisson_seed_mixed_combined_lower target target_valid
    target_nonzero target_nonidentity (1/4) (3/4) (1/128)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Qatlib.Foundations.PureStateMath.Ket 1) (normalized_ket 1) 1 seeds P hP N hN mixedInput mixed_input_density decode hsuccess
  have hprec := (le_max_left ((1-(3/4:ℝ))/(12*(1/128))) _).trans h
  norm_num at hprec
  have hgt : (2:ℝ) < (N:ℝ) := by linarith
  exact_mod_cast hgt

#print axioms poisson_seed_mixed_combined_lower
end Qatlib.Tests.PoissonCombinedLowerRegression
