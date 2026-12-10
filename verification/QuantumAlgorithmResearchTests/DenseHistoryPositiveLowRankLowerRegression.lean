import QuantumAlgorithmResearch.DenseHistory.LowRankPositiveEstimatorLower
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.MixturePaths

/-! The new targets are actual static positive-projector integrals, with a
common known preparation and equal actual Hamiltonian norms. Their bounded
Gamma is derived internally, and success on the same supplied-oracle pair
forces counted unknown-H queries. No scalar-answer or event-gap premise
is supplied by a caller of the lower-bound consumer. -/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearchTests.DenseHistoryPositiveLowRankLowerRegression

open Matrix MeasureTheory
open QuantumAlgorithmResearch.DenseHistory
open OneSiteHalmosReadout
open scoped Classical BigOperators Interval Matrix.Norms.L2Operator ComplexOrder

example (T : ℝ) (hT : 4 ≤ T) :
    Qatlib.Foundations.PureStateMath.Normalized (LowRankPositivePhysicalIntegral.state T) ∧ (LowRankPositivePhysicalIntegral.rho T).PosSemidef ∧ Matrix.trace (LowRankPositivePhysicalIntegral.rho T)=1 ∧
      LowRankPositivePhysicalIntegral.observable.PosSemidef ∧ Matrix.trace (LowRankPositivePhysicalIntegral.observable*LowRankPositivePhysicalIntegral.observable)=1 :=
  ⟨LowRankPositivePhysicalIntegral.state_normalized T (by linarith),LowRankPositivePhysicalIntegral.rho_posSemidef T,LowRankPositivePhysicalIntegral.rho_trace T (by linarith),
    LowRankPositivePhysicalIntegral.observable_posSemidef,LowRankPositivePhysicalIntegral.observable_square_trace⟩

example (T eps : ℝ) (hT : 4 ≤ T) (heps : 0 < eps) (heps1 : eps ≤ 1/64) :
    ‖LowRankPositivePhysicalIntegral.hamiltonian 0‖=2 ∧ ‖LowRankPositivePhysicalIntegral.hamiltonian (LowRankPositiveSignal.hardField T eps)‖=2 ∧
      OneSiteHalmosOracle.normalization 2=4 := by
  have hd := LowRankPositiveSignal.hard_domain T eps hT heps heps1
  refine ⟨OneSiteHalmosOracle.hamiltonian_norm 2 0 (by norm_num)
      (by norm_num) (by norm_num),?_,by norm_num [OneSiteHalmosOracle.normalization]⟩
  exact OneSiteHalmosOracle.hamiltonian_norm 2 _ (by norm_num) hd.1.le
    (hd.2.trans (by norm_num))

example (T eps : ℝ) (hT : 4 ≤ T) (heps : 0 < eps) (heps1 : eps ≤ 1/64) :
    LowRankPositivePhysicalIntegral.integral T 0=1 ∧
      6*eps ≤ LowRankPositivePhysicalIntegral.integral T (LowRankPositiveSignal.hardField T eps)-LowRankPositivePhysicalIntegral.integral T 0 ∧
      1 ≤ LowRankPositivePhysicalIntegral.integral T (LowRankPositiveSignal.hardField T eps) ∧
      LowRankPositivePhysicalIntegral.integral T (LowRankPositiveSignal.hardField T eps) ≤ 61/48 ∧
      ((LowRankPositivePhysicalIntegral.integral T (LowRankPositiveSignal.hardField T eps))^2+1)/
        |LowRankPositivePhysicalIntegral.integral T (LowRankPositiveSignal.hardField T eps)| ≤ 7/3 := by
  have hd := LowRankPositiveSignal.hard_domain T eps hT heps heps1
  simp only [LowRankPositivePhysicalIntegral.integral_eq_signal T 0 (by norm_num),
    LowRankPositivePhysicalIntegral.integral_eq_signal T _ hd.1.le,LowRankPositiveSignal.zero_integral T hT]
  have hj := LowRankPositiveSignal.hard_bounded T eps hT heps heps1
  have hp : 0 ≤ LowRankPositiveSignal.integral T (LowRankPositiveSignal.hardField T eps) := by linarith
  refine ⟨True.intro,LowRankPositiveSignal.hard_separation T eps hT heps heps1,hj.1,hj.2,?_⟩
  simpa only [abs_of_nonneg hp] using LowRankPositiveSignal.hard_gamma_upper T eps hT heps heps1

example (T eps : ℝ) (hT : 4 ≤ T) (heps : 0 < eps) (heps1 : eps ≤ 1/64) :
    (∀ s, 1 ≤ s → (1 : ℝ)/2 ≤ LowRankPositivePhysicalIntegral.forcedCumulative T (LowRankPositiveSignal.hardField T eps) s) ∧
      6*eps ≤ LowRankPositivePhysicalIntegral.forcedIntegral T (LowRankPositiveSignal.hardField T eps)-LowRankPositivePhysicalIntegral.forcedIntegral T 0 ∧
      ((LowRankPositivePhysicalIntegral.forcedIntegral T (LowRankPositiveSignal.hardField T eps))^2+1)/
        |LowRankPositivePhysicalIntegral.forcedIntegral T (LowRankPositiveSignal.hardField T eps)| ≤ 3 := by
  have hd := LowRankPositiveSignal.hard_domain T eps hT heps heps1
  simp only [LowRankPositivePhysicalIntegral.forcedCumulative_eq_signal T _ _ hd.1.le,
    LowRankPositivePhysicalIntegral.forcedIntegral_eq_signal T _ hd.1.le,
    LowRankPositivePhysicalIntegral.forcedIntegral_eq_signal T 0 (by norm_num)]
  have hj := LowRankPositiveSignal.forced_hard_bounded T eps hT heps heps1
  have hp : 0 ≤ LowRankPositiveSignal.forcedIntegral T (LowRankPositiveSignal.hardField T eps) := by linarith
  refine ⟨LowRankPositiveSignal.forced_uniform_lower T _,LowRankPositiveSignal.forced_hard_separation T eps hT heps heps1,?_⟩
  simpa only [abs_of_nonneg hp] using LowRankPositiveSignal.forced_hard_gamma_upper T eps hT heps heps1

example (T h : ℝ) (hh : 0 ≤ h) :
    Monotone (LowRankPositivePhysicalIntegral.cumulative T h) ∧
      Monotone (LowRankPositivePhysicalIntegral.forcedCumulative T h) := by
  constructor
  · intro s t hst
    rw [LowRankPositivePhysicalIntegral.cumulative_eq_signal T h s hh,
      LowRankPositivePhysicalIntegral.cumulative_eq_signal T h t hh]
    exact LowRankPositiveSignal.cumulative_monotone T h hst
  · intro s t hst
    rw [LowRankPositivePhysicalIntegral.forcedCumulative_eq_signal T h s hh,
      LowRankPositivePhysicalIntegral.forcedCumulative_eq_signal T h t hh]
    exact LowRankPositiveSignal.forcedCumulative_monotone T h hst

private def originalTarget (T h : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    (Matrix.trace (LowRankPositivePhysicalIntegral.observable*
      (HamiltonianEvolution (OneSiteHalmosOracle.hamiltonian 2 h) t*LowRankPositivePhysicalIntegral.rho T*
        (HamiltonianEvolution (OneSiteHalmosOracle.hamiltonian 2 h) t)ᴴ))).re

example {R : Type*} [Fintype R] [DecidableEq R]
    (T eps : ℝ) (C : Circuit (Workspace R)) (psi : Qatlib.Foundations.PureStateMath.QState (Workspace R))
    (d : Workspace R → ℝ) (hT : 4 ≤ T) (heps : 0 < eps) (heps1 : eps ≤ 1/64)
    (hC : IsUnitaryCircuit C) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (hf0 : Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R 2 0) C psi)
      (Finset.univ.filter (fun z => eps < |d z-originalTarget T 0|)) ≤ (1 : ℝ)/3)
    (hf1 : Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R 2 (LowRankPositiveSignal.hardField T eps)) C psi)
      (Finset.univ.filter (fun z => eps < |d z-originalTarget T (LowRankPositiveSignal.hardField T eps)|)) ≤
        (1 : ℝ)/3) :
    T*Real.sqrt T/(96*eps) ≤ (QueryCount C : ℝ) :=
  LowRankPositiveEstimatorLower.integral_estimator_queries R T eps C psi d
    hT heps heps1 hC hpsi hf0 hf1

example {R : Type*} [Fintype R] [DecidableEq R]
    (T eps : ℝ) (C : Circuit (Workspace R)) (psi : Qatlib.Foundations.PureStateMath.QState (Workspace R))
    (d : Workspace R → ℝ) (hT : 4 ≤ T) (heps : 0 < eps) (heps1 : eps ≤ 1/64)
    (hC : IsUnitaryCircuit C) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (hf0 : Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R 2 0) C psi)
      (Finset.univ.filter (fun z => eps < |d z-LowRankPositivePhysicalIntegral.forcedIntegral T 0|)) ≤ (1 : ℝ)/3)
    (hf1 : Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R 2 (LowRankPositiveSignal.hardField T eps)) C psi)
      (Finset.univ.filter (fun z => eps < |d z-LowRankPositivePhysicalIntegral.forcedIntegral T (LowRankPositiveSignal.hardField T eps)|)) ≤
        (1 : ℝ)/3) :
    T*Real.sqrt T/(96*eps) ≤ (QueryCount C : ℝ) :=
  LowRankPositiveEstimatorLower.forced_integral_estimator_queries R T eps C psi d
    hT heps heps1 hC hpsi hf0 hf1

end QuantumAlgorithmResearchTests.DenseHistoryPositiveLowRankLowerRegression
