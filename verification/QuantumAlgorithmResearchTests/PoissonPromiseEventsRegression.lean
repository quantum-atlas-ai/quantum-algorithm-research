import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonPromiseEvents
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.PoissonPromiseEventsRegression
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical

example {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (p : FinDist X) (G : (Fin n → X) → Prop) (f : (Fin n → X) → ℝ)
    (c : ℝ) (hf : ∀ w,0≤f w) (hg : ∀ w,G w→c≤f w) :
    c*p.probEvent G≤∑ w,p.probOf w*f w := poisson_good_expect_lower p G f c hf hg
example {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (p : FinDist X) (G : (Fin n → X) → Prop) (f : (Fin n → X) → ℝ)
    (c : ℝ) (hf : ∀ w,f w≤1) (hg : ∀ w,G w→f w≤1-c) :
    (∑ w,p.probOf w*f w)≤1-c*p.probEvent G := poisson_good_expect_upper p G f c hf hg

example {I : Type*} [Fintype I] [DecidableEq I]
    (O : Matrix I I ℂ) (hO : O∈Matrix.unitaryGroup I ℂ)
    (P : ObservedCircuit I) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState I) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ×ℕ) → ℝ) (a epsilon m c : ℝ)
    (hsep : a+epsilon<m)
    (hs : c≤observedEventMass O P psi (fun t => decide (|decode t.outcomes-a|≤epsilon))) :
    observedEventMass O P psi (fun t => decide (m<decode t.outcomes))≤1-c :=
  poisson_report_event_upper O hO P hP psi hpsi decode a epsilon m c hsep hs

example {I : Type*} [Fintype I] [DecidableEq I]
    (O : Matrix I I ℂ) (P : ObservedCircuit I) (psi : Qatlib.Foundations.PureStateMath.QState I)
    (decode : List (ℕ×ℕ) → ℝ) (a epsilon m c : ℝ)
    (hsep : m<a-epsilon)
    (hs : c≤observedEventMass O P psi (fun t => decide (|decode t.outcomes-a|≤epsilon))) :
    c≤observedEventMass O P psi (fun t => decide (m<decode t.outcomes)) :=
  poisson_report_event_lower O P psi decode a epsilon m c hsep hs

-- Strict separation cannot be replaced by a weak inequality: the boundary report
-- is accurate but belongs to neither strict side.
example : |(1:ℝ)-0|≤1 ∧ ¬((1:ℝ)<1) ∧ ¬((1:ℝ)>1) := by norm_num

#print axioms poisson_good_expect_lower
#print axioms poisson_good_expect_upper
#print axioms poisson_report_event_lower
#print axioms poisson_report_event_upper
end Qatlib.Tests.PoissonPromiseEventsRegression
