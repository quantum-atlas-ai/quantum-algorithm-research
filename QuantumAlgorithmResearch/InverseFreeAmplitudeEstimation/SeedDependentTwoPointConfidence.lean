import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardHybrid.AmplitudeExpectedHybrid
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeAdaptiveLower
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedPurification
import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardHybrid.PaidCoarse.ObservedRisk
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-!
# Two-point confidence with seed-dependent mixed inputs

The same known seed law, control trees, initial density family and record decoder
are used for both ordinary oracles. The lower bound charges only the actual
unconditional query expectation under the first oracle. It requires neither a
structural query cap nor an expectation bound for each seed separately.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator

private theorem confidence_record_indicator {D : ℕ} (O : Operator D)
    (P : ObservedCircuit (Fin D)) (rho : Operator D)
    (E : List (ℕ × ℕ) → Prop) :
    Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation O P rho (fun rec => if E rec then 1 else 0) =
      mixedObservedEventMass O P rho (fun _ rec => decide (E rec)) := by
  simp [Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation, mixedObservedEventMass, mul_ite]

private theorem confidence_disjoint_mass {D : ℕ} (P : ObservedCircuit (Fin D))
    (hP : observedWellFormed P) (V : Operator D)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ) (rho : Operator D)
    (hrho : rho.PosSemidef) (E F : List (ℕ × ℕ) → Prop)
    (hEF : ∀ rec, ¬ (E rec ∧ F rec)) :
    mixedObservedEventMass V P rho (fun _ rec => decide (E rec)) +
      mixedObservedEventMass V P rho (fun _ rec => decide (F rec)) ≤ (trace rho).re := by
  let q : FinDist (Fin 1) := ⟨fun _ => 1, by intro j; norm_num, by simp⟩
  have h := amplitude_seed_disjoint_event_mass_le_trace q (fun _ => P) (fun _ => hP)
    V hV rho hrho (fun _ rec => E rec) (fun _ rec => F rec)
    (fun _ rec => hEF rec)
  rw [amplitude_seed_event_eq_average, amplitude_seed_event_eq_average] at h
  simpa only [Fin.sum_univ_one, q, one_mul, confidence_record_indicator] using h

/-- Two separated accuracy events force a confidence gap controlled by the
actual first-oracle query expectation, even with seed-dependent density inputs. -/
theorem seed_dependent_two_point_confidence_lower {D r : ℕ} (p : FinDist (Fin r))
    (P : Fin r → ObservedCircuit (Fin D)) (hP : ∀ j, observedWellFormed (P j))
    (U V : Operator D)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (rho : Fin r → Operator D) (hrho : ∀ j, IsDensityOperator (rho j))
    (decode : Fin r → List (ℕ × ℕ) → ℝ) (a b epsilon confidence : ℝ)
    (hsep : 2*epsilon < b-a)
    (hsuccessU : confidence ≤ ∑ j, p.prob j * mixedObservedEventMass U (P j) (rho j)
      (fun _ rec => decide (|decode j rec-a| ≤ epsilon)))
    (hsuccessV : confidence ≤ ∑ j, p.prob j * mixedObservedEventMass V (P j) (rho j)
      (fun _ rec => decide (|decode j rec-b| ≤ epsilon))) :
    2*confidence-1 ≤ ‖U-V‖ * ∑ j, p.prob j * mixedExpectedQueries U (P j) (rho j) := by
  have hdisjoint (j : Fin r) (rec : List (ℕ × ℕ)) :
      ¬ (|decode j rec-a| ≤ epsilon ∧ |decode j rec-b| ≤ epsilon) := by
    intro h
    have ha := (abs_le.mp h.1).2
    have hb := (abs_le.mp h.2).1
    linarith
  have htotal :
      (∑ j, p.prob j * mixedObservedEventMass V (P j) (rho j)
        (fun _ rec => decide (|decode j rec-a| ≤ epsilon))) +
      (∑ j, p.prob j * mixedObservedEventMass V (P j) (rho j)
        (fun _ rec => decide (|decode j rec-b| ≤ epsilon))) ≤ 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ j, p.prob j * 1 := by
        apply Finset.sum_le_sum
        intro j _
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (p.nonneg j)
        have h := confidence_disjoint_mass (P j) (hP j) V hV (rho j) (hrho j).1
          (fun rec => |decode j rec-a| ≤ epsilon)
          (fun rec => |decode j rec-b| ≤ epsilon) (hdisjoint j)
        simpa only [(hrho j).2, Complex.one_re] using h
      _ = 1 := by simpa only [mul_one] using p.sum_one
  have hgap : 2*confidence-1 ≤
      (∑ j, p.prob j * mixedObservedEventMass U (P j) (rho j)
        (fun _ rec => decide (|decode j rec-a| ≤ epsilon))) -
      (∑ j, p.prob j * mixedObservedEventMass V (P j) (rho j)
        (fun _ rec => decide (|decode j rec-a| ≤ epsilon))) := by
    linarith
  apply hgap.trans
  apply (le_abs_self _).trans
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, |p.prob j * mixedObservedEventMass U (P j) (rho j)
        (fun _ rec => decide (|decode j rec-a| ≤ epsilon)) -
      p.prob j * mixedObservedEventMass V (P j) (rho j)
        (fun _ rec => decide (|decode j rec-a| ≤ epsilon))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, p.prob j * (‖U-V‖ * mixedExpectedQueries U (P j) (rho j)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub, abs_mul, abs_of_nonneg (p.nonneg j)]
      apply mul_le_mul_of_nonneg_left _ (p.nonneg j)
      have h := Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.amplitude_record_expected_hybrid U V hU hV (P j) (hP j)
        (rho j) (hrho j).1 (fun rec => if |decode j rec-a| ≤ epsilon then 1 else 0)
        (by intro rec; split_ifs <;> norm_num)
      simpa only [confidence_record_indicator] using h
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
