import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonWeakProjectorLower
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-!
# Finite challenges selected before every estimator

The prior degree N is supplied before the oracle family and good predicate are
produced. The same family works for all finite identity workspaces, normalized
joint inputs, programs and decoders whose structural query budget is at most N.
Accuracy is needed only on the finite good family; all tables, including bad and
off-promise tables, retain the full structural cost bound. No table index is
provided to the estimator. This is a bridge for later unbounded-prefix lower
bounds, not a completed infinite expected-query or optimal-rate theorem.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical

private theorem challenge_prior_cost_le_budget {s n d : ℕ} (p : FinDist (Fin s))
    (z : Fin s → ℂ) (hz : ∀ j, ‖z j‖ = 1) (sel : Fin d → Option (Fin n))
    (P : ObservedCircuit (Fin d)) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi) :
    poissonPriorCost p z sel P psi ≤ observedQueryBudget P := by
  unfold poissonPriorCost
  calc
    _ ≤ ∑ w : Fin n → Fin s, p.probOf w * (observedQueryBudget P : ℝ) := by
      apply Finset.sum_le_sum
      intro w _
      apply mul_le_mul_of_nonneg_left
        (expectedObservedQueries_le_structural _
          (poisson_selected_phase_unitary sel z hz w) P hP hpsi)
      exact Finset.prod_nonneg (fun j _ => p.nonneg (w j))
    _ = _ := by rw [← Finset.sum_mul, p.sum_probOf n, one_mul]

/-- Produce actual finite block oracles before all algorithm parameters. -/
theorem exists_finite_poisson_block_challenge {d n r : ℕ}
    (e : (Fin (n+1) ⊕ Fin r) ≃ Fin d) (hn : 0 < n) (N : ℕ)
    (alpha beta epsilon rho : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hr : 0 < rho) (hr1 : rho ≤ 1)
    (hsep : 2*epsilon ≤ (1-(alpha+beta)/2)*rho)
    (hwidth : 5*((1-(alpha+beta)/2)*rho) ≤ 2*(beta-alpha))
    (hsize : 384 ≤ (n:ℝ)*rho^2) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) :
    ∃ (U : Bool × (Fin n → Fin (N+2)) → Operator d)
      (good : Bool × (Fin n → Fin (N+2)) → Prop),
      (∀ i, U i ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧
      (∀ i, good i → alpha ≤ poissonBlockAmplitude
          (poissonBlockGate e (poissonOffsetProjector n ((alpha+beta)/2))) v (U i) ∧
        poissonBlockAmplitude
          (poissonBlockGate e (poissonOffsetProjector n ((alpha+beta)/2))) v (U i) ≤ beta) ∧
      ∀ (k : ℕ) (P : ObservedCircuit (Fin (d*k))) (_hP : observedWellFormed P)
        (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d*k))) (_hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
        (decode : List (ℕ×ℕ) → ℝ) (confidence : ℝ),
        0 ≤ confidence → 0 < 2*confidence*(23/24)-1 → observedQueryBudget P ≤ N →
        (∀ i, good i → confidence ≤ observedEventMass (amplitudeOracleLift k (U i)) P psi
          (fun t => decide (|decode t.outcomes - poissonBlockAmplitude
            (poissonBlockGate e (poissonOffsetProjector n ((alpha+beta)/2))) v (U i)| ≤ epsilon))) →
        (2*confidence*(23/24)-1)^2/(4*rho^2) ≤ observedQueryBudget P := by
  let m := (alpha+beta)/2
  have hm0 : 0 ≤ m := by dsimp [m]; linarith
  have hm1 : m ≤ 1 := by dsimp [m]; linarith
  let K := poissonBlockPreparation e m v
  have hKdata := (poisson_block_preparation e hn m hm0 hm1 v hv).1
  obtain ⟨pm,zm,pp,zp,hzm,hzp,hgood,hcompare⟩ :=
    poisson_concentrated_adaptive_priors N rho hr hr1
  obtain ⟨hgm,hgp⟩ := hgood n hn hsize
  let U : Bool × (Fin n → Fin (N+2)) → Operator d := fun i =>
    poissonSelectedPhase (poissonBlockSelector e) (if i.1 then zp else zm) i.2 * K
  let good : Bool × (Fin n → Fin (N+2)) → Prop := fun i =>
    if i.1 then ‖poissonPhaseMean zp i.2-(rho:ℂ)‖ ≤ rho/4
    else ‖poissonPhaseMean zm i.2-(-rho:ℂ)‖ ≤ rho/4
  have haeq (z : Fin (N + 2) → ℂ)
      (w : Fin n → Fin (N + 2)) :
      poissonBlockAmplitude (poissonBlockGate e (poissonOffsetProjector n m)) v
          (poissonSelectedPhase (poissonBlockSelector e) z w * K) =
        poissonOffsetValue m (poissonPhaseMean z w) := by
    have hd : poissonBlockGate e (poissonOffsetDiagonal (fun j => z (w j))) =
        poissonSelectedPhase (poissonBlockSelector e) z w := by
      rw [poisson_offset_diagonal_selected_phase, poisson_block_selected_phase]
    rw [← hd]
    exact poisson_block_amplitude e hn m hm0 hm1 v hv (fun j => z (w j))
  have hc := poisson_offset_promise_clusters alpha beta epsilon rho
    ha hab hb he hr.le hsep hwidth
  refine ⟨U,good,?_,?_,?_⟩
  · rintro ⟨b,w⟩
    cases b with
    | false =>
      exact (Matrix.unitaryGroup (Fin d) ℂ).mul_mem
        (poisson_selected_phase_unitary (poissonBlockSelector e) zm hzm w) hKdata
    | true =>
      exact (Matrix.unitaryGroup (Fin d) ℂ).mul_mem
        (poisson_selected_phase_unitary (poissonBlockSelector e) zp hzp w) hKdata
  · rintro ⟨b,w⟩ hw
    cases b with
    | false =>
      change ‖poissonPhaseMean zm w-(-rho:ℂ)‖ ≤ rho/4 at hw
      change alpha ≤ poissonBlockAmplitude _ v
        (poissonSelectedPhase (poissonBlockSelector e) zm w*K) ∧
        poissonBlockAmplitude _ v (poissonSelectedPhase (poissonBlockSelector e) zm w*K) ≤ beta
      rw [haeq]
      exact ⟨(hc.1 _ hw).1,(hc.1 _ hw).2.1⟩
    | true =>
      change ‖poissonPhaseMean zp w-(rho:ℂ)‖ ≤ rho/4 at hw
      change alpha ≤ poissonBlockAmplitude _ v
        (poissonSelectedPhase (poissonBlockSelector e) zp w*K) ∧
        poissonBlockAmplitude _ v (poissonSelectedPhase (poissonBlockSelector e) zp w*K) ≤ beta
      rw [haeq]
      exact ⟨(hc.2 _ hw).1,(hc.2 _ hw).2.1⟩
  · intro k P hP psi hpsi decode confidence hconfidence hconfidenceGap hcap hsuccess
    let K' := amplitudeOracleLift k K
    let R := observedQueryRightFactor K' P
    let sel := poissonLiftedSelector k (poissonBlockSelector e)
    have hK := amplitude_oracle_lift_unitary k K hKdata
    have hR : observedWellFormed R := observedQueryRightFactor_wellFormed K' hK P hP
    have hbudget : observedQueryBudget R = observedQueryBudget P :=
      observedQueryRightFactor_budget K' P
    let f := fun (z : Fin (N + 2) → ℂ)
        (w : Fin n → Fin (N + 2)) =>
      observedEventMass (poissonSelectedPhase sel z w) R psi
        (fun t => decide (m < decode t.outcomes))
    have hlift (z : Fin (N + 2) → ℂ)
        (w : Fin n → Fin (N + 2)) :
        amplitudeOracleLift k (poissonSelectedPhase (poissonBlockSelector e) z w * K) =
          poissonSelectedPhase sel z w * K' := by
      change amplitudeOracleLift k
          (poissonSelectedPhase (poissonBlockSelector e) z w * K) =
        poissonSelectedPhase (poissonLiftedSelector k (poissonBlockSelector e)) z w * amplitudeOracleLift k K
      rw [poisson_amplitude_lift_mul, poisson_selected_phase_workspace]
    have hc := poisson_offset_promise_clusters alpha beta epsilon rho
      ha hab hb he hr.le hsep hwidth
    have hlow : ∀ w : Fin n → Fin (N + 2),
        ‖poissonPhaseMean zm w - (-rho : ℂ)‖ ≤ rho / 4 → f zm w ≤ 1 - confidence := by
      intro w hw
      have c := hc.1 (poissonPhaseMean zm w) hw
      have hU := (Matrix.unitaryGroup (Fin d) ℂ).mul_mem
        (poisson_selected_phase_unitary (poissonBlockSelector e) zm hzm w) hKdata
      have hs := hsuccess (false,w) hw
      change confidence ≤ observedEventMass
        (amplitudeOracleLift k (poissonSelectedPhase (poissonBlockSelector e) zm w * K))
        P psi (fun t => decide (|decode t.outcomes - poissonBlockAmplitude
          (poissonBlockGate e (poissonOffsetProjector n m)) v
          (poissonSelectedPhase (poissonBlockSelector e) zm w * K)| ≤ epsilon)) at hs
      rw [haeq] at hs
      dsimp only [f, R]
      rw [observedQueryRightFactor_event (event := fun _ rec => decide (m < decode rec)),
        ← hlift]
      apply poisson_report_event_upper _ (amplitude_oracle_lift_unitary k _ hU)
        P hP psi hpsi decode (poissonOffsetValue m (poissonPhaseMean zm w))
        epsilon m confidence ?_ hs
      exact c.2.2 (poissonOffsetValue m (poissonPhaseMean zm w) + epsilon)
        (by simp [m, abs_of_pos he])
    have hhigh : ∀ w : Fin n → Fin (N + 2),
        ‖poissonPhaseMean zp w - (rho : ℂ)‖ ≤ rho / 4 → confidence ≤ f zp w := by
      intro w hw
      have c := hc.2 (poissonPhaseMean zp w) hw
      have hU := (Matrix.unitaryGroup (Fin d) ℂ).mul_mem
        (poisson_selected_phase_unitary (poissonBlockSelector e) zp hzp w) hKdata
      have hs := hsuccess (true,w) hw
      change confidence ≤ observedEventMass
        (amplitudeOracleLift k (poissonSelectedPhase (poissonBlockSelector e) zp w * K))
        P psi (fun t => decide (|decode t.outcomes - poissonBlockAmplitude
          (poissonBlockGate e (poissonOffsetProjector n m)) v
          (poissonSelectedPhase (poissonBlockSelector e) zp w * K)| ≤ epsilon)) at hs
      rw [haeq] at hs
      dsimp only [f, R]
      rw [observedQueryRightFactor_event (event := fun _ rec => decide (m < decode rec)),
        ← hlift]
      apply poisson_report_event_lower _ P psi decode
        (poissonOffsetValue m (poissonPhaseMean zp w)) epsilon m confidence ?_ hs
      exact c.2.2 (poissonOffsetValue m (poissonPhaseMean zp w) - epsilon)
        (by simp [m, abs_of_pos he])
    have hL := poisson_good_expect_upper pm
      (fun w : Fin n → Fin (N + 2) =>
        ‖poissonPhaseMean zm w - (-rho : ℂ)‖ ≤ rho / 4) (f zm) confidence
      (fun w => observedEventMass_le_one _
        (poisson_selected_phase_unitary sel zm hzm w) R hR hpsi _) hlow
    have hH := poisson_good_expect_lower pp
      (fun w : Fin n → Fin (N + 2) =>
        ‖poissonPhaseMean zp w - (rho : ℂ)‖ ≤ rho / 4) (f zp) confidence
      (fun w => observedEventMass_nonneg _ R psi _) hhigh
    let event : Bool → List (ℕ × ℕ) → Bool := fun _ rec => decide (m < decode rec)
    have hmassm := mul_le_mul_of_nonneg_left hgm hconfidence
    have hmassp := mul_le_mul_of_nonneg_left hgp hconfidence
    have hgap : 2*confidence*(23/24)-1 ≤ poissonPriorEvent pp zp sel R psi event -
        poissonPriorEvent pm zm sel R psi event := by
      change 2*confidence*(23/24)-1 ≤ (∑ w, pp.probOf w * f zp w) - (∑ w, pm.probOf w * f zm w)
      linarith only [hL, hH, hmassm, hmassp]
    have hmCost := challenge_prior_cost_le_budget pm zm hzm sel R hR psi hpsi
    have hpCost := challenge_prior_cost_le_budget pp zp hzp sel R hR psi hpsi
    rw [hbudget] at hmCost hpCost
    have hproduct : Real.sqrt (poissonPriorCost pm zm sel R psi) *
        Real.sqrt (poissonPriorCost pp zp sel R psi) ≤ (observedQueryBudget P : ℝ) := by
      calc
        _ ≤ Real.sqrt (observedQueryBudget P : ℝ) * Real.sqrt (observedQueryBudget P : ℝ) :=
          mul_le_mul (Real.sqrt_le_sqrt hmCost) (Real.sqrt_le_sqrt hpCost)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = _ := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hcompare' := hcompare n (d * k) sel R hR
      (by rw [hbudget]; omega) psi hpsi event
    have hbound := hcompare'.trans (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hproduct (by positivity : 0 ≤ 4 * rho ^ 2)))
    have hsq := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).2 hbound
    rw [sq_abs, Real.sq_sqrt (by positivity)] at hsq
    have hgap0 : 0 ≤ poissonPriorEvent pp zp sel R psi event -
        poissonPriorEvent pm zm sel R psi event := hconfidenceGap.le.trans hgap
    have hgapSq := (sq_le_sq₀ hconfidenceGap.le hgap0).2 hgap
    apply (div_le_iff₀ (by positivity : 0 < 4 * rho ^ 2)).2
    nlinarith only [hgapSq, hsq]

private theorem challenge_projected_rotation_amplitude {d n r : ℕ}
    (e : (Fin (n+1) ⊕ Fin r) ≃ Fin d) (m : ℝ) (Pi W : Operator d)
    (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hPW : Pi*W = W*poissonBlockGate e (poissonOffsetProjector n m))
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (U : Operator d) :
    poissonBlockAmplitude Pi v (W*U) =
      poissonBlockAmplitude (poissonBlockGate e (poissonOffsetProjector n m)) v U := by
  unfold poissonBlockAmplitude
  rw [applyGate_mul, ← applyGate_mul Pi W, hPW, applyGate_mul]
  congr 1
  exact measureProb_applyGate_univ hW _

/-- A finite challenge for the original projector, independent of every estimator.
The explicit nullity-size condition is essential; this is not an all-rank bound. -/
theorem exists_finite_poisson_projector_challenge {d : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1) (N : ℕ)
    (alpha beta epsilon rho : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hr : 0 < rho) (hr1 : rho ≤ 1)
    (hsep : 2*epsilon ≤ (1-(alpha+beta)/2)*rho)
    (hwidth : 5*((1-(alpha+beta)/2)*rho) ≤ 2*(beta-alpha))
    (hsize : 384 ≤ ((d-Matrix.rank Pi : ℕ):ℝ)*rho^2)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) :
    ∃ (U : Bool × (Fin (d-Matrix.rank Pi) → Fin (N+2)) → Operator d)
      (good : Bool × (Fin (d-Matrix.rank Pi) → Fin (N+2)) → Prop),
      (∀ i, U i ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧
      (∀ i, good i → alpha ≤ poissonBlockAmplitude Pi v (U i) ∧
        poissonBlockAmplitude Pi v (U i) ≤ beta) ∧
      ∀ (k : ℕ) (P : ObservedCircuit (Fin (d*k))) (_hP : observedWellFormed P)
        (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d*k))) (_hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
        (decode : List (ℕ×ℕ) → ℝ) (confidence : ℝ),
        0 ≤ confidence → 0 < 2*confidence*(23/24)-1 → observedQueryBudget P ≤ N →
        (∀ i, good i → confidence ≤ observedEventMass (amplitudeOracleLift k (U i)) P psi
          (fun t => decide (|decode t.outcomes-poissonBlockAmplitude Pi v (U i)| ≤ epsilon))) →
        (2*confidence*(23/24)-1)^2/(4*rho^2) ≤ observedQueryBudget P := by
  let m := (alpha+beta)/2
  have hm0 : 0 ≤ m := by dsimp [m]; linarith
  have hm1 : m ≤ 1 := by dsimp [m]; linarith
  obtain ⟨n,r,e,W,hn,hW,hPW,hd,hrank⟩ :=
    poisson_projector_block_basis Pi hPi h0 h1 m hm0 hm1
  have hnull : d-Matrix.rank Pi = n := by omega
  rw [hnull] at hsize ⊢
  obtain ⟨U,good,hU,hpromise,hhard⟩ := exists_finite_poisson_block_challenge
    e hn N alpha beta epsilon rho ha hab hb he hr hr1 hsep hwidth hsize v hv
  have haeq (i : Bool × (Fin n → Fin (N+2))) :
      poissonBlockAmplitude Pi v (W*U i) =
        poissonBlockAmplitude (poissonBlockGate e (poissonOffsetProjector n m)) v (U i) :=
    challenge_projected_rotation_amplitude e m Pi W hW hPW v (U i)
  refine ⟨(fun i => W*U i),good,?_,?_,?_⟩
  · intro i
    exact (Matrix.unitaryGroup _ ℂ).mul_mem hW (hU i)
  · intro i hi
    change alpha ≤ poissonBlockAmplitude Pi v (W*U i) ∧
      poissonBlockAmplitude Pi v (W*U i) ≤ beta
    rw [haeq]
    exact hpromise i hi
  · intro k P hP psi hpsi decode confidence hconfidence hgap hcap hsuccess
    let R := observedQueryLeftFactor (amplitudeOracleLift k W) P
    have hR : observedWellFormed R := observedQueryLeftFactor_wellFormed _
      (amplitude_oracle_lift_unitary k W hW) P hP
    have hlower := hhard k R hR psi hpsi decode confidence hconfidence hgap
      (by simpa only [R, observedQueryLeftFactor_budget] using hcap) (by
        intro i hi
        have hs := hsuccess i hi
        change confidence ≤ observedEventMass (amplitudeOracleLift k (W*U i)) P psi
          (fun t => decide (|decode t.outcomes-poissonBlockAmplitude Pi v (W*U i)| ≤ epsilon)) at hs
        rw [haeq] at hs
        dsimp only [R]
        rw [observedQueryLeftFactor_event (event := fun _ rec => decide
          (|decode rec-poissonBlockAmplitude (poissonBlockGate e
            (poissonOffsetProjector n m)) v (U i)| ≤ epsilon)),
          ← poisson_amplitude_lift_mul]
        exact hs)
    simpa only [R, observedQueryLeftFactor_budget] using hlower

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
