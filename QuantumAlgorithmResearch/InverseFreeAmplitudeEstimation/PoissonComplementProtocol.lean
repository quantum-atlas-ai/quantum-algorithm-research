import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeComplementTransport
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeWorkspace
import Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedEvent
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # Complement rank, promise and original report events

The complementary projector has exactly the remaining rank, including empty
data spaces and the zero and identity projectors. Physical complementary
amplitudes reverse the interior promise interval. Success transport changes
only the classical decoder on the original histories of the original program
and oracle; rejected and zero-mass histories are retained. Event inclusion
needs neither program validity nor a normalized program input.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open Qatlib Matrix
open scoped Classical

private theorem rank_add_le {d : ℕ} (A B : Operator d) :
    Matrix.rank (A + B) ≤ Matrix.rank A + Matrix.rank B := by
  have hle : Module.finrank ℂ ↥(A.mulVecLin + B.mulVecLin).range ≤
      Module.finrank ℂ ↥(A.mulVecLin.range ⊔ B.mulVecLin.range) :=
    Submodule.finrank_mono (LinearMap.range_add_le _ _)
  have hsum := Submodule.finrank_add_le_finrank_add_finrank
    A.mulVecLin.range B.mulVecLin.range
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact hle.trans hsum

/-- Exact rank partition, without a nontrivial-projector or nonempty-space premise. -/
theorem poisson_projector_complement_rank {d : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) :
    Matrix.rank Pi + Matrix.rank (1 - Pi) = d := by
  have hprod : Pi * (1 - Pi) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hPi.1, sub_self]
  have hupper := Matrix.rank_add_rank_le_card_of_mul_eq_zero hprod
  have hsum : Pi + (1 - Pi) = 1 := by abel
  have hlower := rank_add_le Pi (1 - Pi)
  rw [hsum, Matrix.rank_one, Fintype.card_fin] at hlower
  simp only [Fintype.card_fin] at hupper
  exact Nat.le_antisymm hupper hlower

private theorem sqrt_complement_twice (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.sqrt (1 - (Real.sqrt (1 - x ^ 2)) ^ 2) = x := by
  have hrad : 0 ≤ 1 - x ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (by linarith : 0 ≤ 1 + x)]
  rw [Real.sq_sqrt hrad, sub_sub_cancel, Real.sqrt_sq hx0]

/-- The physical complementary promise implies the original closed promise. -/
theorem poisson_complement_promise {d : ℕ} (Pi U : Operator d)
    (hPi : IsOrthogonalProjector Pi)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (alpha beta : ℝ)
    (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (hl : Real.sqrt (1 - beta ^ 2) ≤ poissonBlockAmplitude (1 - Pi) v U)
    (hh : poissonBlockAmplitude (1 - Pi) v U ≤ Real.sqrt (1 - alpha ^ 2)) :
    alpha ≤ poissonBlockAmplitude Pi v U ∧ poissonBlockAmplitude Pi v U ≤ beta := by
  have hforward := poisson_complement_amplitude Pi U hPi hU v hv
  have hreverse := poisson_complement_amplitude (1 - Pi) U
    (isOrthogonalProjector_compl hPi) hU v hv
  simp only [sub_sub_cancel] at hreverse
  have hc0 : 0 ≤ poissonBlockAmplitude (1 - Pi) v U := by
    rw [hforward]
    exact Real.sqrt_nonneg _
  have hlowSq := (sq_le_sq₀ (Real.sqrt_nonneg (1 - beta ^ 2)) hc0).2 hl
  have hhighSq := (sq_le_sq₀ hc0 (Real.sqrt_nonneg (1 - alpha ^ 2))).2 hh
  have halpha := sqrt_complement_twice alpha ha.le (hab.trans hb).le
  have hbeta := sqrt_complement_twice beta (ha.trans hab).le hb.le
  constructor
  · calc
      alpha = Real.sqrt (1 - (Real.sqrt (1 - alpha ^ 2)) ^ 2) := halpha.symm
      _ ≤ Real.sqrt (1 - (poissonBlockAmplitude (1 - Pi) v U) ^ 2) :=
        Real.sqrt_le_sqrt (sub_le_sub_left hhighSq 1)
      _ = poissonBlockAmplitude Pi v U := hreverse.symm
  · calc
      poissonBlockAmplitude Pi v U =
          Real.sqrt (1 - (poissonBlockAmplitude (1 - Pi) v U) ^ 2) := hreverse
      _ ≤ Real.sqrt (1 - (Real.sqrt (1 - beta ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt (sub_le_sub_left hlowSq 1)
      _ = beta := hbeta

/-- The original accurate-report event is a subevent of the transformed-report
event on the same program, oracle, input and complete observed histories. -/
theorem poisson_complement_success_transport {d : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta epsilon prob : ℝ) (ha : 0 < alpha) (hab : alpha < beta)
    (hb : beta < 1) (he : 0 ≤ epsilon) (k : ℕ)
    (P : ObservedCircuit (Fin (d * k))) (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d * k)))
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
            (beta / Real.sqrt (1 - beta ^ 2)) * epsilon)) := by
  intro U hU hl hh
  obtain ⟨halpha, hbeta⟩ := poisson_complement_promise Pi U hPi hU v hv
    alpha beta ha hab hb hl hh
  apply (hsuccess U hU halpha hbeta).trans
    (observedEventMass_mono (amplitudeOracleLift k U) P psi _ _ ?_)
  intro t _ ht
  apply decide_eq_true
  rw [poisson_complement_amplitude Pi U hPi hU v hv]
  exact poisson_complement_report_error alpha beta (poissonBlockAmplitude Pi v U)
    (decode t.outcomes) epsilon ha hab hb halpha hbeta he (of_decide_eq_true ht)

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
