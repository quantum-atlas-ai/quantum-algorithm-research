import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonBlockLower
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonProjectorBasis
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonGapParameter
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonRankOneUniformLower
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedQueryLeftFactor
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Original-projector lower bounds at success probability 5/8

The same concentrated finite priors and actual block geometry are used at a
variable confidence. At confidence 5/8 their good mass 23/24 gives event gap
19/96, hence squared cost 361/(36864*rho^2), stronger than the public
25/(5184*rho^2). Known left and right factors compile around real queries.
The uniform theorem uses zero-query record independence in the small-nullity
regime and the existing exact gap maximum in the large-nullity regime.
-/

set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical

/-- Budget zero makes every raw history independent of the oracle, including
zero-weight histories and empty measurement families. This local helper uses
neither physical validity nor normalization. -/
private theorem weak_zero_query_traces {I : Type*} [Fintype I] [DecidableEq I]
    (P : ObservedCircuit I) (O V : Matrix I I ℂ) :
    observedQueryBudget P = 0 →
      ∀ psi : Qatlib.Foundations.PureStateMath.QState I, observedTraces O P psi = observedTraces V P psi := by
  induction P with
  | halt accepted =>
    intro _ psi
    rfl
  | step s next ih =>
    cases s with
    | gate U =>
      intro hzero psi
      change observedQueryBudget next = 0 at hzero
      simp only [observedTraces, ih hzero]
    | query =>
      intro hzero _
      change observedQueryBudget next + 1 = 0 at hzero
      omega
  | measure n label next ih =>
    intro hzero psi
    change Finset.univ.sup (fun o : Fin n => observedQueryBudget (next o)) = 0 at hzero
    have hchild : ∀ o : Fin n, observedQueryBudget (next o) = 0 := by
      intro o
      have hle : observedQueryBudget (next o) ≤
          Finset.univ.sup (fun j : Fin n => observedQueryBudget (next j)) :=
        Finset.le_sup (f := fun j : Fin n => observedQueryBudget (next j))
          (Finset.mem_univ o)
      rw [hzero] at hle
      exact Nat.eq_zero_of_le_zero hle
    simp only [observedTraces]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext o
    rw [ih o (hchild o)]
  | project Q onFalse onTrue ihFalse ihTrue =>
    intro hzero psi
    change max (observedQueryBudget onFalse) (observedQueryBudget onTrue) = 0 at hzero
    have hfalse : observedQueryBudget onFalse = 0 :=
      Nat.eq_zero_of_le_zero (by
        calc
          observedQueryBudget onFalse ≤
              max (observedQueryBudget onFalse) (observedQueryBudget onTrue) :=
            le_max_left _ _
          _ = 0 := hzero)
    have htrue : observedQueryBudget onTrue = 0 :=
      Nat.eq_zero_of_le_zero (by
        calc
          observedQueryBudget onTrue ≤
              max (observedQueryBudget onFalse) (observedQueryBudget onTrue) :=
            le_max_right _ _
          _ = 0 := hzero)
    simp only [observedTraces, ihFalse hfalse, ihTrue htrue]

/-- Success at least `5/8` for every promised original oracle forces at least
one structural query, for any finite identity workspace and normalized joint
pure input, throughout `0 < epsilon ≤ (beta - alpha) / 8`. -/
theorem poisson_weak_query_positive {d : ℕ} (Pi : Operator d)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (alpha beta epsilon : ℝ)
    (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he0 : 0 < epsilon) (he : epsilon ≤ (beta - alpha) / 8)
    (k : ℕ) (P : ObservedCircuit (Fin (d * k))) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d * k))) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ × ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ localBaseAmplitude Pi U v → localBaseAmplitude Pi U v ≤ beta →
      (5 / 8 : ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi
        (fun t => decide (|decode t.outcomes - localBaseAmplitude Pi U v| ≤ epsilon))) :
    1 ≤ observedQueryBudget P := by
  by_contra hpositive
  have hzero : observedQueryBudget P = 0 := by omega
  obtain ⟨U, V, hU, hV, hlU, huU, hlV, huV, hgap, _hdist⟩ :=
    amplitude_original_hard_pair Pi v zero hPi h0 h1 hv alpha beta epsilon
      ha hab hb he0 he
  let a := localBaseAmplitude Pi U v
  let b := localBaseAmplitude Pi V v
  let m := (a + b) / 2
  have hlow : a + epsilon < m := by
    dsimp [m, a, b]
    linarith only [hgap, he0]
  have hhigh : m < b - epsilon := by
    dsimp [m, a, b]
    linarith only [hgap, he0]
  have hupper := poisson_report_event_upper
    (amplitudeOracleLift k U) (amplitude_oracle_lift_unitary k U hU)
    P hP psi hpsi decode a epsilon m (5 / 8) hlow (hsuccess U hU hlU huU)
  have hlower := poisson_report_event_lower
    (amplitudeOracleLift k V) P psi decode b epsilon m (5 / 8)
    hhigh (hsuccess V hV hlV huV)
  have hevent :
      observedEventMass (amplitudeOracleLift k U) P psi
          (fun t => decide (m < decode t.outcomes)) =
        observedEventMass (amplitudeOracleLift k V) P psi
          (fun t => decide (m < decode t.outcomes)) := by
    unfold observedEventMass
    rw [weak_zero_query_traces P (amplitudeOracleLift k U)
      (amplitudeOracleLift k V) hzero psi]
  rw [← hevent] at hlower
  linarith only [hupper, hlower]


private theorem weak_prior_cost_le_budget {s n d : ℕ} (p : FinDist (Fin s))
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

-- The confidence parameter controls the actual unconditional prior-event gap.
-- Both priors and all original data/workspace coordinates are retained.
private theorem weak_block_confidence_lower {d n r : ℕ}
    (e : (Fin (n+1) ⊕ Fin r) ≃ Fin d) (hn : 0 < n)
    (alpha beta epsilon rho : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hr : 0 < rho) (hr1 : rho ≤ 1)
    (hsep : 2 * epsilon ≤ (1 - (alpha + beta) / 2) * rho)
    (hwidth : 5 * ((1 - (alpha + beta) / 2) * rho) ≤ 2 * (beta - alpha))
    (hsize : 384 ≤ (n : ℝ) * rho ^ 2)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (P : ObservedCircuit (Fin (d * k))) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d * k))) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ × ℕ) → ℝ)
    (confidence : ℝ) (hconfidence : 0 ≤ confidence)
    (hconfidenceGap : 0 < 2*confidence*(23/24)-1)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude (poissonBlockGate e (poissonOffsetProjector n ((alpha + beta) / 2))) v U →
      poissonBlockAmplitude (poissonBlockGate e (poissonOffsetProjector n ((alpha + beta) / 2))) v U ≤ beta →
      confidence ≤ observedEventMass (amplitudeOracleLift k U) P psi (fun t => decide
        (|decode t.outcomes - poissonBlockAmplitude (poissonBlockGate e (poissonOffsetProjector n ((alpha + beta) / 2))) v U| ≤ epsilon))) :
    (2*confidence*(23/24)-1)^2 / (4 * rho ^ 2) ≤ observedQueryBudget P := by
  let m := (alpha + beta) / 2
  have hm0 : 0 ≤ m := by dsimp [m]; linarith
  have hm1 : m ≤ 1 := by dsimp [m]; linarith
  let K := poissonBlockPreparation e m v
  let K' := amplitudeOracleLift k K
  let R := observedQueryRightFactor K' P
  let sel := poissonLiftedSelector k (poissonBlockSelector e)
  have hKdata := (poisson_block_preparation e hn m hm0 hm1 v hv).1
  have hK := amplitude_oracle_lift_unitary k K hKdata
  have hR : observedWellFormed R := observedQueryRightFactor_wellFormed K' hK P hP
  have hbudget : observedQueryBudget R = observedQueryBudget P :=
    observedQueryRightFactor_budget K' P
  obtain ⟨pm, zm, pp, zp, hzm, hzp, hgood, hcompare⟩ :=
    poisson_concentrated_adaptive_priors (observedQueryBudget P) rho hr hr1
  obtain ⟨hgm, hgp⟩ := hgood n hn hsize
  let f := fun (z : Fin (observedQueryBudget P + 2) → ℂ)
      (w : Fin n → Fin (observedQueryBudget P + 2)) =>
    observedEventMass (poissonSelectedPhase sel z w) R psi
      (fun t => decide (m < decode t.outcomes))
  have haeq (z : Fin (observedQueryBudget P + 2) → ℂ)
      (w : Fin n → Fin (observedQueryBudget P + 2)) :
      poissonBlockAmplitude (poissonBlockGate e (poissonOffsetProjector n m)) v
          (poissonSelectedPhase (poissonBlockSelector e) z w * K) =
        poissonOffsetValue m (poissonPhaseMean z w) := by
    have hd : poissonBlockGate e (poissonOffsetDiagonal (fun j => z (w j))) =
        poissonSelectedPhase (poissonBlockSelector e) z w := by
      rw [poisson_offset_diagonal_selected_phase, poisson_block_selected_phase]
    rw [← hd]
    exact poisson_block_amplitude e hn m hm0 hm1 v hv (fun j => z (w j))
  have hlift (z : Fin (observedQueryBudget P + 2) → ℂ)
      (w : Fin n → Fin (observedQueryBudget P + 2)) :
      amplitudeOracleLift k (poissonSelectedPhase (poissonBlockSelector e) z w * K) =
        poissonSelectedPhase sel z w * K' := by
    change amplitudeOracleLift k
        (poissonSelectedPhase (poissonBlockSelector e) z w * K) =
      poissonSelectedPhase (poissonLiftedSelector k (poissonBlockSelector e)) z w * amplitudeOracleLift k K
    rw [poisson_amplitude_lift_mul, poisson_selected_phase_workspace]
  have hc := poisson_offset_promise_clusters alpha beta epsilon rho
    ha hab hb he hr.le hsep hwidth
  have hlow : ∀ w : Fin n → Fin (observedQueryBudget P + 2),
      ‖poissonPhaseMean zm w - (-rho : ℂ)‖ ≤ rho / 4 → f zm w ≤ 1 - confidence := by
    intro w hw
    have c := hc.1 (poissonPhaseMean zm w) hw
    have hU := (Matrix.unitaryGroup (Fin d) ℂ).mul_mem
      (poisson_selected_phase_unitary (poissonBlockSelector e) zm hzm w) hKdata
    have hs := hsuccess (poissonSelectedPhase (poissonBlockSelector e) zm w * K) hU
      (by rw [haeq]; exact c.1) (by rw [haeq]; exact c.2.1)
    rw [haeq] at hs
    dsimp only [f, R]
    rw [observedQueryRightFactor_event (event := fun _ rec => decide (m < decode rec)),
      ← hlift]
    apply poisson_report_event_upper _ (amplitude_oracle_lift_unitary k _ hU)
      P hP psi hpsi decode (poissonOffsetValue m (poissonPhaseMean zm w))
      epsilon m confidence ?_ hs
    exact c.2.2 (poissonOffsetValue m (poissonPhaseMean zm w) + epsilon)
      (by simp [m, abs_of_pos he])
  have hhigh : ∀ w : Fin n → Fin (observedQueryBudget P + 2),
      ‖poissonPhaseMean zp w - (rho : ℂ)‖ ≤ rho / 4 → confidence ≤ f zp w := by
    intro w hw
    have c := hc.2 (poissonPhaseMean zp w) hw
    have hU := (Matrix.unitaryGroup (Fin d) ℂ).mul_mem
      (poisson_selected_phase_unitary (poissonBlockSelector e) zp hzp w) hKdata
    have hs := hsuccess (poissonSelectedPhase (poissonBlockSelector e) zp w * K) hU
      (by rw [haeq]; exact c.1) (by rw [haeq]; exact c.2.1)
    rw [haeq] at hs
    dsimp only [f, R]
    rw [observedQueryRightFactor_event (event := fun _ rec => decide (m < decode rec)),
      ← hlift]
    apply poisson_report_event_lower _ P psi decode
      (poissonOffsetValue m (poissonPhaseMean zp w)) epsilon m confidence ?_ hs
    exact c.2.2 (poissonOffsetValue m (poissonPhaseMean zp w) - epsilon)
      (by simp [m, abs_of_pos he])
  have hL := poisson_good_expect_upper pm
    (fun w : Fin n → Fin (observedQueryBudget P + 2) =>
      ‖poissonPhaseMean zm w - (-rho : ℂ)‖ ≤ rho / 4) (f zm) confidence
    (fun w => observedEventMass_le_one _
      (poisson_selected_phase_unitary sel zm hzm w) R hR hpsi _) hlow
  have hH := poisson_good_expect_lower pp
    (fun w : Fin n → Fin (observedQueryBudget P + 2) =>
      ‖poissonPhaseMean zp w - (rho : ℂ)‖ ≤ rho / 4) (f zp) confidence
    (fun w => observedEventMass_nonneg _ R psi _) hhigh
  let event : Bool → List (ℕ × ℕ) → Bool := fun _ rec => decide (m < decode rec)
  have hmassm := mul_le_mul_of_nonneg_left hgm hconfidence
  have hmassp := mul_le_mul_of_nonneg_left hgp hconfidence
  have hgap : 2*confidence*(23/24)-1 ≤ poissonPriorEvent pp zp sel R psi event -
      poissonPriorEvent pm zm sel R psi event := by
    change 2*confidence*(23/24)-1 ≤ (∑ w, pp.probOf w * f zp w) - (∑ w, pm.probOf w * f zm w)
    linarith only [hL, hH, hmassm, hmassp]
  have hmCost := weak_prior_cost_le_budget pm zm hzm sel R hR psi hpsi
  have hpCost := weak_prior_cost_le_budget pp zp hzp sel R hR psi hpsi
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


private theorem weak_projected_rotation_amplitude {d n r : ℕ}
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

/-- Success at least `5/8` for an arbitrary nontrivial original projector forces
`25 / (5184 * rho^2)` queries under the original phase-gap, width and nullity
promises, with an unrestricted finite identity workspace. -/
theorem poisson_weak_projector_query_lower {d : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon rho : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hr : 0 < rho) (hr1 : rho ≤ 1)
    (hsep : 2*epsilon ≤ (1-(alpha+beta)/2)*rho)
    (hwidth : 5*((1-(alpha+beta)/2)*rho) ≤ 2*(beta-alpha))
    (hsize : 384 ≤ ((d-Matrix.rank Pi : ℕ):ℝ)*rho^2)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (k : ℕ) (P : ObservedCircuit (Fin (d*k))) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d*k))) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (5/8:ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi
        (fun t => decide (|decode t.outcomes-poissonBlockAmplitude Pi v U| ≤ epsilon))) :
    (25:ℝ)/(5184*rho^2) ≤ observedQueryBudget P := by
  let m := (alpha+beta)/2
  have hm0 : 0 ≤ m := by dsimp [m]; linarith
  have hm1 : m ≤ 1 := by dsimp [m]; linarith
  obtain ⟨n,r,e,W,hn,hW,hPW,hd,hrank⟩ :=
    poisson_projector_block_basis Pi hPi h0 h1 m hm0 hm1
  have hnull : d-Matrix.rank Pi = n := by omega
  rw [hnull] at hsize
  let R := observedQueryLeftFactor (amplitudeOracleLift k W) P
  have hR : observedWellFormed R := observedQueryLeftFactor_wellFormed _
    (amplitude_oracle_lift_unitary k W hW) P hP
  have h := weak_block_confidence_lower e hn alpha beta epsilon rho
    ha hab hb he hr hr1 hsep hwidth hsize v hv k R hR psi hpsi decode (5/8) (by norm_num) (by norm_num) (by
      intro U hU haU hbU
      have heq := weak_projected_rotation_amplitude e m Pi W hW hPW v U
      have hs := hsuccess (W*U) ((Matrix.unitaryGroup _ ℂ).mul_mem hW hU)
        (by rw [heq]; exact haU) (by rw [heq]; exact hbU)
      rw [heq] at hs
      dsimp only [R]
      rw [observedQueryLeftFactor_event (event := fun _ rec => decide
        (|decode rec-poissonBlockAmplitude (poissonBlockGate e
          (poissonOffsetProjector n m)) v U| ≤ epsilon)),
        ← poisson_amplitude_lift_mul]
      exact hs)
  have hcost : (2*(5/8:ℝ)*(23/24)-1)^2/(4*rho^2) ≤
      (observedQueryBudget P:ℝ) := by
    simpa only [R, observedQueryLeftFactor_budget] using h
  have hcoefficient : (25/5184:ℝ) ≤ (2*(5/8:ℝ)*(23/24)-1)^2/4 := by
    norm_num
  calc
    _ = (25/5184:ℝ)*(1/rho^2) := by ring
    _ ≤ ((2*(5/8:ℝ)*(23/24)-1)^2/4)*(1/rho^2) :=
      mul_le_mul_of_nonneg_right hcoefficient (by positivity)
    _ = (2*(5/8:ℝ)*(23/24)-1)^2/(4*rho^2) := by ring
    _ ≤ observedQueryBudget P := hcost


-- Eliminate rho using the existing exact maximum, only in its valid domain.
private theorem weak_projector_min_lower {d : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/5)
    (hnlarge : 2400*(1-(alpha+beta)/2)^2/(beta-alpha)^2 ≤ ((d-Matrix.rank Pi : ℕ):ℝ))
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (k : ℕ) (P : ObservedCircuit (Fin (d*k))) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d*k))) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (5/8:ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi
        (fun t => decide (|decode t.outcomes-poissonBlockAmplitude Pi v U| ≤ epsilon))) :
    (25/5184:ℝ)*min ((1-(alpha+beta)/2)^2/(4*epsilon^2))
      (((d-Matrix.rank Pi : ℕ):ℝ)/384) ≤ observedQueryBudget P := by
  let n := d-Matrix.rank Pi
  let q := 1-(alpha+beta)/2
  let w := beta-alpha
  have hq : 0 < q := by dsimp [q]; linarith
  have hw : 0 < w := by dsimp [w]; linarith
  have hwq : w < 2*q := by dsimp [w,q]; linarith
  have hMpos : 0 < 2400*q^2/w^2 := by positivity
  have hnreal : 0 < (n:ℝ) := lt_of_lt_of_le hMpos hnlarge
  have hn : 0 < n := Nat.cast_pos.mp hnreal
  have hp := poisson_gap_parameter_valid n hn q w epsilon hq hw hwq he hew hnlarge
  let rho := poissonGapParameter n q epsilon
  have hl := poisson_weak_projector_query_lower Pi hPi h0 h1 alpha beta epsilon rho
    ha hab hb he hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
    v hv k P hP psi hpsi decode hsuccess
  have hi := poisson_gap_parameter_inverse n hn q epsilon hq he
  calc
    _ = (25/5184:ℝ)*(1/rho^2) := by rw [hi]
    _ = (25:ℝ)/(5184*rho^2) := by ring
    _ ≤ observedQueryBudget P := hl


private theorem weak_block_amplitude_local {d : ℕ}
    (Pi U : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
    poissonBlockAmplitude Pi v U = localBaseAmplitude Pi U v := by
  let x := ApplyGate Pi (ApplyGate U v)
  change Real.sqrt (branchMass x) = ‖toEuclidean_fromVec x‖
  have hx : branchMass x = ‖toEuclidean_fromVec x‖^2 :=
    (norm_toEuclidean_fromVec_sq x).symm
  rw [hx, Real.sqrt_sq (norm_nonneg _)]

private theorem weak_min_scaled_lower (a b n r : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 ≤ n) (hr : 0 ≤ r) :
    min a b * min n r ≤ min (a*r) (b*n) := by
  exact le_min (mul_le_mul (min_le_left a b) (min_le_right n r)
    (le_min hn hr) ha) (mul_le_mul (min_le_right a b) (min_le_left n r)
      (le_min hn hr) hb)

/-- Success at least `5/8` for every promised original oracle gives the uniform
nullity/precision lower bound with interval constant `poissonRankOneLowerConstant
alpha beta / 4`, for all nontrivial projectors and `epsilon ≤ (beta-alpha)/8`.
No spectral frame, phase parameter, or correctness certificate is supplied. -/
theorem poisson_weak_projector_uniform_lower {d : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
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
    (poissonRankOneLowerConstant alpha beta/4) *
      min (((d-Matrix.rank Pi:ℕ):ℝ)+1) (1/epsilon^2) ≤ observedQueryBudget P := by
  let n := d-Matrix.rank Pi
  obtain ⟨nn,rr,e,W,hnn,_hW,_hPW,hd,hrank⟩ :=
    poisson_projector_block_basis Pi hPi h0 h1 0 (by norm_num) (by norm_num)
  have hn : 0 < n := by dsimp [n]; omega
  let zero : Fin d := e (.inl 0)
  let q := 1-(alpha+beta)/2
  let w := beta-alpha
  let M := 2400*q^2/w^2
  let A := (25/1296:ℝ)*min (q^2/4) (1/384)
  let c := min A (1/(1+M))
  let r := 1/epsilon^2
  have hq : 0 < q := by dsimp [q]; linarith
  have hw : 0 < w := by dsimp [w]; linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hc : 0 ≤ c := by dsimp [c,A]; positivity
  have hmiddle : (c/4)*min (n:ℝ) r ≤ (observedQueryBudget P:ℝ) := by
    by_cases hlarge : M ≤ (n:ℝ)
    · have hl := weak_projector_min_lower Pi hPi h0 h1 alpha beta epsilon
        ha hab hb he (by dsimp [w] at hw; linarith) hlarge
        v hv k P hP psi hpsi decode hsuccess
      have hs := weak_min_scaled_lower (q^2/4) (1/384) (n:ℝ) r
        (by positivity) (by positivity) (Nat.cast_nonneg n) hr
      have heq : min (q^2/4*r) ((1/384)*(n:ℝ)) =
          min (q^2/(4*epsilon^2)) ((n:ℝ)/384) := by
        dsimp [r]
        congr 1 <;> ring
      rw [heq] at hs
      calc
        _ ≤ (A/4)*min (n:ℝ) r := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (min_le_left A _) (by norm_num))
          (le_min (Nat.cast_nonneg n) hr)
        _ ≤ (25/5184:ℝ)*min (q^2/(4*epsilon^2)) ((n:ℝ)/384) := by
          calc
            _ = (25/5184:ℝ)*(min (q^2/4) (1/384)*min (n:ℝ) r) := by
              dsimp only [A]
              ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hs
              (by norm_num : (0:ℝ) ≤ 25/5184)
        _ ≤ observedQueryBudget P := hl
    · have hpositive := poisson_weak_query_positive Pi v zero
        hPi h0 h1 hv alpha beta epsilon ha hab hb he hew
        k P hP psi hpsi decode (by
          intro U hU hlow hhigh
          have hs := hsuccess U hU
            (by rw [weak_block_amplitude_local]; exact hlow)
            (by rw [weak_block_amplitude_local]; exact hhigh)
          simpa only [weak_block_amplitude_local] using hs)
      have hpositiveR : (1:ℝ) ≤ observedQueryBudget P := by exact_mod_cast hpositive
      have hsmallCoefficient : c/4 ≤ 1/(1+M) := by
        have hcB : c ≤ 1/(1+M) := min_le_right A _
        linarith
      calc
        _ ≤ (1/(1+M))*(n:ℝ) :=
          mul_le_mul hsmallCoefficient (min_le_left (n:ℝ) r)
            (le_min (Nat.cast_nonneg n) hr) (by positivity)
        _ ≤ 1 := by
          rw [one_div, inv_mul_eq_div]
          apply (div_le_iff₀ (by positivity : 0 < 1+M)).2
          simp only [one_mul]
          have hsmall : (n:ℝ) < M := lt_of_not_ge hlarge
          linarith
        _ ≤ observedQueryBudget P := hpositiveR
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hhalf : min (n+1:ℝ) r / 2 ≤ min (n:ℝ) r := by
    apply le_min
    · have h := min_le_left (n+1:ℝ) r
      linarith
    · have h := min_le_right (n+1:ℝ) r
      linarith
  calc
    _ = (c/4)*(min (n+1:ℝ) r/2) := by
      dsimp only [poissonRankOneLowerConstant,c,A,M,q,w,r,n]
      ring
    _ ≤ (c/4)*min (n:ℝ) r :=
      mul_le_mul_of_nonneg_left hhalf (by positivity)
    _ ≤ observedQueryBudget P := hmiddle


end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
