import Qatlib.Concepts.MonteCarloMean.FinDistBounds.Estimator
import Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedEvent
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # Unconditional event averages from promised good samples

Only good samples carry a success guarantee. The full finite prior is retained;
no conditioning, re-normalization or independence after conditioning is used.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical

/-- A pointwise guarantee on the good event gives an unconditional lower bound. -/
theorem poisson_good_expect_lower {X : Type*} [Fintype X] [DecidableEq X]
    {n : ℕ} (p : FinDist X) (G : (Fin n → X) → Prop)
    (f : (Fin n → X) → ℝ) (c : ℝ) (hf : ∀ w, 0 ≤ f w)
    (hg : ∀ w, G w → c ≤ f w) :
    c*p.probEvent G ≤ ∑ w, p.probOf w*f w := by
  rw [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probEvent, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  have hp : 0 ≤ p.probOf w := Finset.prod_nonneg (fun j _ => p.nonneg (w j))
  by_cases h : G w
  · simpa [h, mul_comm] using mul_le_mul_of_nonneg_left (hg w h) hp
  · simpa [h] using mul_nonneg hp (hf w)

/-- The complementary bound also leaves bad samples unconditioned. -/
theorem poisson_good_expect_upper {X : Type*} [Fintype X] [DecidableEq X]
    {n : ℕ} (p : FinDist X) (G : (Fin n → X) → Prop)
    (f : (Fin n → X) → ℝ) (c : ℝ) (hf : ∀ w, f w ≤ 1)
    (hg : ∀ w, G w → f w ≤ 1-c) :
    (∑ w, p.probOf w*f w) ≤ 1-c*p.probEvent G := by
  have h := poisson_good_expect_lower p G (fun w => 1-f w) c
    (fun w => sub_nonneg.mpr (hf w)) (fun w hw => by linarith [hg w hw])
  simp_rw [mul_sub, mul_one] at h
  rw [Finset.sum_sub_distrib, p.sum_probOf n] at h
  linarith

/-- A successful low-side estimate is disjoint from a high-side report. -/
theorem poisson_report_event_upper {I : Type*} [Fintype I] [DecidableEq I]
    (O : Matrix I I ℂ) (hO : O ∈ Matrix.unitaryGroup I ℂ)
    (P : ObservedCircuit I) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState I) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ×ℕ) → ℝ) (a epsilon m c : ℝ)
    (hsep : a+epsilon < m)
    (hs : c ≤ observedEventMass O P psi (fun t => decide (|decode t.outcomes-a|≤epsilon))) :
    observedEventMass O P psi (fun t => decide (m<decode t.outcomes)) ≤ 1-c := by
  have hmono := observedEventMass_mono O P psi
    (fun t => decide (|decode t.outcomes-a|≤epsilon))
    (fun t => !decide (m<decode t.outcomes)) (by
      intro t _ ht
      have hh := (abs_le.mp (of_decide_eq_true ht)).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      linarith)
  have ht := observedEventMass_add_compl O hO P hP psi
    (fun t => decide (m<decode t.outcomes))
  have hm : branchMass psi = 1 := measureProb_univ hpsi
  rw [hm] at ht
  linarith

/-- Successful high-side reports give the actual common threshold event. -/
theorem poisson_report_event_lower {I : Type*} [Fintype I] [DecidableEq I]
    (O : Matrix I I ℂ) (P : ObservedCircuit I) (psi : Qatlib.Foundations.PureStateMath.QState I)
    (decode : List (ℕ×ℕ) → ℝ) (a epsilon m c : ℝ)
    (hsep : m < a-epsilon)
    (hs : c ≤ observedEventMass O P psi (fun t => decide (|decode t.outcomes-a|≤epsilon))) :
    c ≤ observedEventMass O P psi (fun t => decide (m<decode t.outcomes)) := by
  apply hs.trans (observedEventMass_mono O P psi _ _ ?_)
  intro t _ ht
  have hh := (abs_le.mp (of_decide_eq_true ht)).1
  apply decide_eq_true (by linarith)

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
