import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonComplementProtocol
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.BornMetrics.EventProbability
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # Strict complement protocol consumers

The complete three public types are stated independently. Rank consumers include
a concrete rank-two target in dimension three, both trivial projectors and the
empty space. The physical promise uses a complex non-diagonal target with
amplitudes 3/5 and 4/5. The event consumer uses an unnormalized program input
of mass four, a rejected positive-mass leaf, and a rejected zero-mass query leaf.
It transports the original report without conditioning on acceptance.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.PoissonComplementProtocolRegression

open Qatlib Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical BigOperators

-- Independently bind every binder, premise and conclusion of G108.
example {d : ℕ} (Pi : Operator d) (hPi : IsOrthogonalProjector Pi) :
    Matrix.rank Pi + Matrix.rank (1 - Pi) = d :=
  poisson_projector_complement_rank Pi hPi

example {d : ℕ} (Pi U : Operator d) (hPi : IsOrthogonalProjector Pi)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (alpha beta : ℝ) (ha : 0 < alpha)
    (hab : alpha < beta) (hb : beta < 1)
    (hl : Real.sqrt (1 - beta ^ 2) ≤ poissonBlockAmplitude (1 - Pi) v U)
    (hh : poissonBlockAmplitude (1 - Pi) v U ≤ Real.sqrt (1 - alpha ^ 2)) :
    alpha ≤ poissonBlockAmplitude Pi v U ∧ poissonBlockAmplitude Pi v U ≤ beta :=
  poisson_complement_promise Pi U hPi hU v hv alpha beta ha hab hb hl hh

example {d : ℕ} (Pi : Operator d) (hPi : IsOrthogonalProjector Pi)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (alpha beta epsilon prob : ℝ)
    (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1) (he : 0 ≤ epsilon)
    (k : ℕ) (P : ObservedCircuit (Fin (d * k))) (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d * k)))
    (decode : List (ℕ × ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      prob ≤ observedEventMass (amplitudeOracleLift k U) P psi
        (fun t => decide (|decode t.outcomes - poissonBlockAmplitude Pi v U| ≤ epsilon))) :
    ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      Real.sqrt (1 - beta ^ 2) ≤ poissonBlockAmplitude (1 - Pi) v U →
      poissonBlockAmplitude (1 - Pi) v U ≤ Real.sqrt (1 - alpha ^ 2) →
      prob ≤ observedEventMass (amplitudeOracleLift k U) P psi
        (fun t => decide (|poissonComplementReport alpha beta (decode t.outcomes) -
          poissonBlockAmplitude (1 - Pi) v U| ≤
            (beta / Real.sqrt (1 - beta ^ 2)) * epsilon)) :=
  poisson_complement_success_transport Pi hPi v hv alpha beta epsilon prob
    ha hab hb he k P psi decode hsuccess

private noncomputable def rankTwoPi : Operator 3 :=
  1 - outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3))

private theorem rank_two_projector : IsOrthogonalProjector rankTwoPi :=
  isOrthogonalProjector_compl (isOrthogonalProjector_outerProduct (normalized_ket 0))

private theorem rank_two_rank : Matrix.rank rankTwoPi = 2 := by
  have hD : rankTwoPi = Matrix.diagonal
      (fun i : Fin 3 => if i = 0 then (0 : ℂ) else 1) := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i = 0 <;>
        simp [rankTwoPi, outerProduct, Qatlib.Foundations.PureStateMath.Ket, hi]
    · by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
        simp_all [rankTwoPi, outerProduct, Qatlib.Foundations.PureStateMath.Ket]
  rw [hD, Matrix.rank_diagonal]
  calc
    _ = Fintype.card {i : Fin 3 // i ≠ 0} := by
      apply Fintype.card_congr
      apply Equiv.subtypeEquivRight
      intro i
      by_cases hi : i = 0 <;> simp [hi]
    _ = 2 := by simp [Fintype.card_subtype_compl]

example : Matrix.rank rankTwoPi = 2 ∧ Matrix.rank (1 - rankTwoPi) = 1 ∧
    Matrix.rank rankTwoPi + Matrix.rank (1 - rankTwoPi) = 3 := by
  have hr := poisson_projector_complement_rank rankTwoPi rank_two_projector
  have hc : Matrix.rank (1 - rankTwoPi) = 1 := by
    rw [rank_two_rank] at hr
    omega
  exact ⟨rank_two_rank, hc, hr⟩

example (d : ℕ) : Matrix.rank (0 : Operator d) + Matrix.rank (1 - (0 : Operator d)) = d :=
  poisson_projector_complement_rank 0 (IsStarProjection.zero _)

example (d : ℕ) : Matrix.rank (1 : Operator d) + Matrix.rank (1 - (1 : Operator d)) = d :=
  poisson_projector_complement_rank 1 (IsStarProjection.one _)

example (Pi : Operator 0) : Matrix.rank Pi + Matrix.rank (1 - Pi) = 0 :=
  poisson_projector_complement_rank Pi (by constructor <;> exact Subsingleton.elim _ _)

private noncomputable def complexTarget : Qatlib.Foundations.PureStateMath.QState (Fin 2) :=
  Fin.cases (3 / 5 : ℂ) (fun _ => 4 * Complex.I / 5)

private theorem target_normalized : Qatlib.Foundations.PureStateMath.Normalized complexTarget := by
  rw [normalized_iff_inner_self]
  norm_num [Qatlib.Foundations.PureStateMath.Inner, dotProduct, complexTarget, Fin.sum_univ_succ,
    Complex.star_def, map_ofNat]
  ring_nf
  norm_num [Complex.I_sq]

private noncomputable def physicalPi : Operator 2 := outerProduct complexTarget

private theorem physical_projector : IsOrthogonalProjector physicalPi :=
  isOrthogonalProjector_outerProduct target_normalized

example : physicalPi 0 1 = -12 * Complex.I / 25 ∧ physicalPi 0 1 ≠ 0 := by
  change (3/5:ℂ)*star (4*Complex.I/5) = -12*Complex.I/25 ∧
    (3/5:ℂ)*star (4*Complex.I/5) ≠ 0
  norm_num [Complex.star_def, Complex.ext_iff, map_ofNat]

private theorem physical_mass :
    branchMass (ApplyGate physicalPi
      (ApplyGate (1 : Operator 2) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)))) = (9 / 25 : ℝ) := by
  have hinner : Qatlib.Foundations.PureStateMath.Inner complexTarget (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) = (3 / 5 : ℂ) := by
    norm_num [Qatlib.Foundations.PureStateMath.Inner, dotProduct, complexTarget, Qatlib.Foundations.PureStateMath.Ket, Fin.sum_univ_succ,
      Complex.star_def, map_ofNat]
  change Qatlib.Foundations.PureStateMath.MeasureProb (outerProduct complexTarget *ᵥ
    ((1 : Operator 2) *ᵥ Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2))) Finset.univ = _
  rw [Matrix.one_mulVec, outerProduct_mulVec, hinner, measureProb_smul,
    measureProb_univ target_normalized]
  rw [show (3 / 5 : ℂ) = ((3 / 5 : ℝ) : ℂ) by norm_num,
    Complex.norm_real, Real.norm_eq_abs]
  norm_num

private theorem physical_amplitude :
    poissonBlockAmplitude physicalPi (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) (1 : Operator 2) = 3 / 5 := by
  unfold poissonBlockAmplitude
  rw [physical_mass, show (9 / 25 : ℝ) = (3 / 5 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : 0 ≤ (3 / 5 : ℝ))]

private theorem physical_complement_amplitude :
    poissonBlockAmplitude (1 - physicalPi) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) (1 : Operator 2) =
      4 / 5 := by
  rw [poisson_complement_amplitude physicalPi (1 : Operator 2) physical_projector
    (Matrix.unitaryGroup (Fin 2) ℂ).one_mem (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2))
    (normalized_ket (0 : Fin 2)), physical_amplitude,
    show 1 - (3 / 5 : ℝ) ^ 2 = (4 / 5 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : 0 ≤ (4 / 5 : ℝ))]

private theorem physical_lower_endpoint :
    Real.sqrt (1 - (4 / 5 : ℝ) ^ 2) ≤
      poissonBlockAmplitude (1 - physicalPi) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) (1 : Operator 2) := by
  rw [physical_complement_amplitude,
    show 1 - (4 / 5 : ℝ) ^ 2 = (3 / 5 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : 0 ≤ (3 / 5 : ℝ))]
  norm_num

private theorem physical_upper_endpoint :
    poissonBlockAmplitude (1 - physicalPi) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) (1 : Operator 2) ≤
      Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) := by
  simpa only [physical_complement_amplitude,
    show 1 - (3 / 5 : ℝ) ^ 2 = (4 / 5 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : 0 ≤ (4 / 5 : ℝ))] using
    (le_rfl : (4 / 5 : ℝ) ≤ 4 / 5)

example : (3 / 5 : ℝ) ≤ poissonBlockAmplitude physicalPi (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) 1 ∧
    poissonBlockAmplitude physicalPi (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) 1 ≤ (4 / 5 : ℝ) :=
  poisson_complement_promise physicalPi 1 physical_projector
    (Matrix.unitaryGroup (Fin 2) ℂ).one_mem (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) (normalized_ket 0)
    (3 / 5) (4 / 5) (by norm_num) (by norm_num) (by norm_num)
    physical_lower_endpoint physical_upper_endpoint

private noncomputable def originalProgram : ObservedCircuit (Fin (2 * 1)) :=
  .project 0 (.halt false) (.step .query (.halt false))

private theorem original_program_valid : observedWellFormed originalProgram :=
  ⟨IsStarProjection.zero _, trivial, trivial⟩

private noncomputable def originalInput : Qatlib.Foundations.PureStateMath.QState (Fin (2 * 1)) :=
  (2 : ℂ) • Qatlib.Foundations.PureStateMath.Ket 0

private noncomputable def originalDecode (_ : List (ℕ × ℕ)) : ℝ := 3 / 5

private theorem original_input_mass : branchMass originalInput = 4 := by
  change Qatlib.Foundations.PureStateMath.MeasureProb ((2 : ℂ) • Qatlib.Foundations.PureStateMath.Ket (0 : Fin (2 * 1))) Finset.univ = 4
  rw [measureProb_smul, measureProb_univ (normalized_ket (0 : Fin (2 * 1)))]
  norm_num

-- Both rejected leaves remain, including the impossible leaf that makes a query.
example (O : Operator (2 * 1)) :
    (observedTraces O originalProgram originalInput).map
      (fun t => (t.accepted, t.outcomes, t.queries, branchMass t.state)) =
        [(false, [(2, 0)], 0, 4), (false, [(2, 1)], 1, 0)] := by
  simp [originalProgram, observedTraces, ProjectiveBranch, ApplyGate,
    Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, originalInput, Qatlib.Foundations.PureStateMath.Ket]
  norm_num

private theorem original_event_mass (U : Operator 2)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    observedEventMass (amplitudeOracleLift 1 U) originalProgram originalInput
      (fun _ => true) = 4 := by
  rw [observedEventMass_true _ (amplitude_oracle_lift_unitary 1 U hU)
    originalProgram original_program_valid,
    original_input_mass]

private theorem original_success : ∀ U : Operator 2,
    U ∈ Matrix.unitaryGroup (Fin 2) ℂ →
    (3 / 5 : ℝ) ≤ poissonBlockAmplitude physicalPi (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) U →
    poissonBlockAmplitude physicalPi (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) U ≤ (4 / 5 : ℝ) →
    (4 : ℝ) ≤ observedEventMass (amplitudeOracleLift 1 U) originalProgram originalInput
      (fun t => decide (|originalDecode t.outcomes -
        poissonBlockAmplitude physicalPi (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) U| ≤ (1 / 5 : ℝ))) := by
  intro U hU hl hh
  have herr : |(3 / 5 : ℝ) - poissonBlockAmplitude physicalPi (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) U| ≤
      (1 / 5 : ℝ) := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hevent : (fun t : BranchTrace (Fin (2 * 1)) =>
      decide (|originalDecode t.outcomes -
        poissonBlockAmplitude physicalPi (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) U| ≤ (1 / 5 : ℝ))) =
      (fun _ => true) := by
    funext t
    exact decide_eq_true herr
  simp only [hevent, original_event_mass U hU, le_refl]

-- The literal original program/input/decoder produce the complementary event.
example : (4 : ℝ) ≤
    observedEventMass (amplitudeOracleLift 1 (1 : Operator 2)) originalProgram originalInput
      (fun t => decide (|poissonComplementReport (3 / 5) (4 / 5)
          (originalDecode t.outcomes) -
        poissonBlockAmplitude (1 - physicalPi) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) (1 : Operator 2)| ≤
          ((4 / 5 : ℝ) / Real.sqrt (1 - (4 / 5 : ℝ) ^ 2)) * (1 / 5))) :=
  poisson_complement_success_transport physicalPi physical_projector
    (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) (normalized_ket 0) (3 / 5) (4 / 5) (1 / 5) 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    1 originalProgram originalInput originalDecode original_success
    1 (Matrix.unitaryGroup (Fin 2) ℂ).one_mem physical_lower_endpoint physical_upper_endpoint

-- There is no accepted history, even though the original report-event mass is four.
example (O : Operator (2 * 1)) :
    observedEventMass O originalProgram originalInput (fun t => t.accepted) = 0 := by
  simp [observedEventMass, originalProgram, observedTraces]

#print axioms poisson_projector_complement_rank
#print axioms poisson_complement_promise
#print axioms poisson_complement_success_transport
#print axioms rank_two_rank
#print axioms physical_mass
#print axioms physical_amplitude
#print axioms physical_complement_amplitude
#print axioms original_success

end Qatlib.Tests.PoissonComplementProtocolRegression
