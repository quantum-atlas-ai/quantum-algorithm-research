import QuantumAlgorithmResearch.DenseHistory.LowRankPositivePhysicalIntegral
import QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosReadout
import Qatlib.Foundations.BornMetrics.EventProbability
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.BornMetrics.EventProbability
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Foundations.QueryWordCore.Circuit.IsUnitaryCircuit

/-!
The same complete supplied Hamiltonian oracle, input circuit and decoder
must estimate the two actual rank-one PSD integrals.  Their physical
separation is discharged internally.  Only the honest two algorithmic
failure specifications remain as premises.

The target state/preparation and projector are known and identical for
both hidden fields; arbitrary parameter-independent fixed operations are
already free in the counted circuit model.  The workspace input may be
entangled.  This counts the actual unknown-H query instructions, not
classical coefficient access, native gates, free long-time evolution, or
an already formalized adaptive/expected-query model conversion.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.LowRankPositiveEstimatorLower

open Matrix Qatlib OneSiteHalmosReadout
open scoped Classical Matrix.Norms.L2Operator

variable (R : Type*) [Fintype R] [DecidableEq R]

private noncomputable def decisionEvent (eps center : ℝ) (d : Workspace R → ℝ) :
    Finset (Workspace R) := Finset.univ.filter (fun z => center+2*eps < d z)

private theorem event_separation (eps center target : ℝ)
    (d : Workspace R → ℝ) (phi0 phi1 : Qatlib.Foundations.PureStateMath.QState (Workspace R))
    (heps : 0 < eps) (hgap : 4*eps ≤ target-center) (hn1 : Qatlib.Foundations.PureStateMath.Normalized phi1)
    (hf0 : Qatlib.Foundations.PureStateMath.MeasureProb phi0
      (Finset.univ.filter (fun z => eps < |d z-center|)) ≤ (1 : ℝ)/3)
    (hf1 : Qatlib.Foundations.PureStateMath.MeasureProb phi1
      (Finset.univ.filter (fun z => eps < |d z-target|)) ≤ (1 : ℝ)/3) :
    (1 : ℝ)/3 ≤ |Qatlib.Foundations.PureStateMath.MeasureProb phi1 (decisionEvent R eps center d)-
      Qatlib.Foundations.PureStateMath.MeasureProb phi0 (decisionEvent R eps center d)| := by
  have hsub0 : decisionEvent R eps center d ⊆
      Finset.univ.filter (fun z => eps < |d z-center|) := by
    intro z hz
    have hd : center+2*eps < d z := (Finset.mem_filter.mp hz).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ z,?_⟩
    have ha := le_abs_self (d z-center)
    linarith
  have hsub1 : (decisionEvent R eps center d)ᶜ ⊆
      Finset.univ.filter (fun z => eps < |d z-target|) := by
    intro z hz
    have he : z ∉ decisionEvent R eps center d := Finset.mem_compl.mp hz
    have hd : d z ≤ center+2*eps := by
      apply le_of_not_gt
      intro hh
      exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ z,hh⟩)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ z,?_⟩
    have ha := neg_le_abs (d z-target)
    linarith
  have hp0 := (measureProb_mono phi0 hsub0).trans hf0
  have hp1 := (measureProb_mono phi1 hsub1).trans hf1
  have hsum : Qatlib.Foundations.PureStateMath.MeasureProb phi1 (decisionEvent R eps center d)+
      Qatlib.Foundations.PureStateMath.MeasureProb phi1 (decisionEvent R eps center d)ᶜ=1 := by
    rw [← measureProb_union phi1 disjoint_compl_right,Finset.union_compl,
      measureProb_univ hn1]
  have ha := le_abs_self (Qatlib.Foundations.PureStateMath.MeasureProb phi1 (decisionEvent R eps center d)-
    Qatlib.Foundations.PureStateMath.MeasureProb phi0 (decisionEvent R eps center d))
  linarith

private theorem queries_of_physical_gap (T eps center target : ℝ)
    (C : Circuit (Workspace R)) (psi : Qatlib.Foundations.PureStateMath.QState (Workspace R)) (d : Workspace R → ℝ)
    (hT : 4 ≤ T) (heps : 0 < eps) (heps1 : eps ≤ 1/64)
    (hC : IsUnitaryCircuit C) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (hgap : 4*eps ≤ target-center)
    (hf0 : Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R 2 0) C psi)
      (Finset.univ.filter (fun z => eps < |d z-center|)) ≤ (1 : ℝ)/3)
    (hf1 : Qatlib.Foundations.PureStateMath.MeasureProb
      (Run (suppliedQuery R 2 (LowRankPositiveSignal.hardField T eps)) C psi)
      (Finset.univ.filter (fun z => eps < |d z-target|)) ≤ (1 : ℝ)/3) :
    T*Real.sqrt T/(96*eps) ≤ (QueryCount C : ℝ) := by
  let h := LowRankPositiveSignal.hardField T eps
  have hd := LowRankPositiveSignal.hard_domain T eps hT heps heps1
  have hle : h ≤ (2 : ℝ)/2 := hd.2.trans (by norm_num)
  have hu := suppliedQuery_unitary R 2 h (by norm_num) hd.1.le hle
  have hn := hC.normalized_run hu hpsi
  have hs := event_separation R eps center target d
    (Run (suppliedQuery R 2 0) C psi) (Run (suppliedQuery R 2 h) C psi)
    heps hgap hn hf0 hf1
  have hq := decision_queries R 2 h C psi (decisionEvent R eps center d)
    (by norm_num) hd.1 hle hC hpsi hs
  have he : (2 : ℝ)/(12*h)=T*Real.sqrt T/(96*eps) := by
    dsimp only [h,LowRankPositiveSignal.hardField]
    have ht0 : T ≠ 0 := by linarith
    have hs0 : Real.sqrt T ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    field_simp [ht0,hs0,ne_of_gt heps]
    ring
  rwa [he] at hq

/-- Uniform estimation of the two actual static positive rank-one integrals
requires paid queries to the same complete unknown Hamiltonian oracle.
Preparation and observable access are common under both hidden fields. -/
theorem integral_estimator_queries (T eps : ℝ)
    (C : Circuit (Workspace R)) (psi : Qatlib.Foundations.PureStateMath.QState (Workspace R)) (d : Workspace R → ℝ)
    (hT : 4 ≤ T) (heps : 0 < eps) (heps1 : eps ≤ 1/64)
    (hC : IsUnitaryCircuit C) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (hf0 : Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R 2 0) C psi)
      (Finset.univ.filter (fun z => eps <
        |d z-LowRankPositivePhysicalIntegral.integral T 0|)) ≤ (1 : ℝ)/3)
    (hf1 : Qatlib.Foundations.PureStateMath.MeasureProb
      (Run (suppliedQuery R 2 (LowRankPositiveSignal.hardField T eps)) C psi)
      (Finset.univ.filter (fun z => eps <
        |d z-LowRankPositivePhysicalIntegral.integral T
          (LowRankPositiveSignal.hardField T eps)|)) ≤ (1 : ℝ)/3) :
    T*Real.sqrt T/(96*eps) ≤ (QueryCount C : ℝ) := by
  have hd := LowRankPositiveSignal.hard_domain T eps hT heps heps1
  apply queries_of_physical_gap R T eps
    (LowRankPositivePhysicalIntegral.integral T 0)
    (LowRankPositivePhysicalIntegral.integral T (LowRankPositiveSignal.hardField T eps))
    C psi d hT heps heps1 hC hpsi _ hf0 hf1
  rw [LowRankPositivePhysicalIntegral.integral_eq_signal T 0 (by norm_num),
    LowRankPositivePhysicalIntegral.integral_eq_signal T _ hd.1.le,
    LowRankPositiveSignal.zero_integral T hT]
  have hs := LowRankPositiveSignal.hard_separation T eps hT heps heps1
  linarith

/-- A common known exp(-t) running cost leaves the oracle separation
unchanged, while the actual positive cumulative cost is uniformly bounded
below after time one. No exact unknown J or Gamma is supplied as input. -/
theorem forced_integral_estimator_queries (T eps : ℝ)
    (C : Circuit (Workspace R)) (psi : Qatlib.Foundations.PureStateMath.QState (Workspace R)) (d : Workspace R → ℝ)
    (hT : 4 ≤ T) (heps : 0 < eps) (heps1 : eps ≤ 1/64)
    (hC : IsUnitaryCircuit C) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (hf0 : Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R 2 0) C psi)
      (Finset.univ.filter (fun z => eps <
        |d z-LowRankPositivePhysicalIntegral.forcedIntegral T 0|)) ≤ (1 : ℝ)/3)
    (hf1 : Qatlib.Foundations.PureStateMath.MeasureProb
      (Run (suppliedQuery R 2 (LowRankPositiveSignal.hardField T eps)) C psi)
      (Finset.univ.filter (fun z => eps <
        |d z-LowRankPositivePhysicalIntegral.forcedIntegral T
          (LowRankPositiveSignal.hardField T eps)|)) ≤ (1 : ℝ)/3) :
    T*Real.sqrt T/(96*eps) ≤ (QueryCount C : ℝ) := by
  have hd := LowRankPositiveSignal.hard_domain T eps hT heps heps1
  apply queries_of_physical_gap R T eps
    (LowRankPositivePhysicalIntegral.forcedIntegral T 0)
    (LowRankPositivePhysicalIntegral.forcedIntegral T (LowRankPositiveSignal.hardField T eps))
    C psi d hT heps heps1 hC hpsi _ hf0 hf1
  rw [LowRankPositivePhysicalIntegral.forcedIntegral_eq_signal T 0 (by norm_num),
    LowRankPositivePhysicalIntegral.forcedIntegral_eq_signal T _ hd.1.le]
  have hs := LowRankPositiveSignal.forced_hard_separation T eps hT heps heps1
  linarith

end QuantumAlgorithmResearch.DenseHistory.LowRankPositiveEstimatorLower
