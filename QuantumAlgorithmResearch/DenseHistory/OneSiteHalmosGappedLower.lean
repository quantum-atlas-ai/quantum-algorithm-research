import QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosProjectorIntegral
import QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosGappedParameters
import QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosGap
import QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosPair
import Qatlib.Foundations.BornMetrics.EventProbability
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.BornMetrics.EventProbability
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Foundations.QueryWordCore.Circuit.IsUnitaryCircuit

/-!
An actual fixed-gap supplied-oracle integral-estimation lower consumer.
The ceiling-selected omega0/omega1, original shifted one-site Hamiltonians,
fixed computational projector/state, and canonical observable gaps all come
from the same objects. Only the original five regime inequalities and the
two actual integral-estimation Born failure bounds are inputs. There is no
caller gap, integral-value law, event-separation law, or norm-distance law.

The same finite unitary circuit, full input and decoder are used on both
explicitly supplied controlled/spectator queries. The lower bound counts its
actual query instructions; fixed gates are uncharged and may depend on the
common pair parameters but not the unknown choice. No classical omega reader,
native gate/CPU lower bound, adaptive measured-program conversion, or general
G4/G5 completion is claimed. This specializes the existing explicit-dilation
and hybrid mechanism, not a new lower-bound principle. Normalization is 2*a.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosGappedLower

open Matrix Qatlib OneSiteHalmosReadout OneSiteHalmosGappedParameters
open scoped Classical Matrix.Norms.L2Operator

variable {a Δ T eps : ℝ}

theorem omega0_le_scale (r : Regime a Δ T eps) : omega0 Δ T≤a := by
  have hw := omega0_bounds r
  linarith [r.scale_lower, r.gap_pos]

theorem gap_le_omega1 (r : Regime a Δ T eps) : Δ≤omega1 Δ T eps := by
  have hw := (omega0_bounds r).1
  have hd := deltaOmega_pos r
  unfold omega1
  linarith

/-- Hermiticity is produced from the actual PSD family, not supplied. -/
def hermitian0 (r : Regime a Δ T eps) :
    (OneSiteHalmosOracle.hamiltonian a (omega0 Δ T/2)).IsHermitian :=
  OneSiteHalmosGap.hamiltonian_hermitian a (omega0 Δ T)
    (omega0_pos r) (omega0_le_scale r)

def hermitian1 (r : Regime a Δ T eps) :
    (OneSiteHalmosOracle.hamiltonian a (omega1 Δ T eps/2)).IsHermitian :=
  OneSiteHalmosGap.hamiltonian_hermitian a (omega1 Δ T eps)
    (omega1_pos r) (omega1_le_scale r)

/-- The same requested gap holds for the first actual full Hamiltonian. -/
theorem actual_gap0 (r : Regime a Δ T eps) :
    FilteredEvolution.ObservableBohrGap
      (OneSiteHalmosOracle.hamiltonian a (omega0 Δ T/2)) (hermitian0 r)
      OneSiteHalmosProjectorIntegral.P0 Δ :=
  OneSiteHalmosGap.observableBohrGap_of_hermitian a (omega0 Δ T) Δ
    (hermitian0 r) r.gap_pos (omega0_bounds r).1 _

/-- The incremented actual Hamiltonian satisfies that same gap and observable. -/
theorem actual_gap1 (r : Regime a Δ T eps) :
    FilteredEvolution.ObservableBohrGap
      (OneSiteHalmosOracle.hamiltonian a (omega1 Δ T eps/2)) (hermitian1 r)
      OneSiteHalmosProjectorIntegral.P0 Δ :=
  OneSiteHalmosGap.observableBohrGap_of_hermitian a (omega1 Δ T eps) Δ
    (hermitian1 r) r.gap_pos (gap_le_omega1 r) _

theorem actual_integral0 (r : Regime a Δ T eps) :
    OneSiteHalmosProjectorIntegral.integral a (omega0 Δ T) T=T/2 := by
  rw [OneSiteHalmosProjectorIntegral.integral_closed a (omega0 Δ T) T (omega0_pos r),
    sin_omega0_time r]
  simp

/-- Both sides use the actual projector integral of the same physical state. -/
theorem actual_integral_difference (r : Regime a Δ T eps) :
    OneSiteHalmosProjectorIntegral.integral a (omega1 Δ T eps) T-
      OneSiteHalmosProjectorIntegral.integral a (omega0 Δ T) T =
      Real.sin (deltaOmega Δ T eps*T)/(2*omega1 Δ T eps) := by
  rw [OneSiteHalmosProjectorIntegral.integral_closed a (omega1 Δ T eps) T (omega1_pos r),
    actual_integral0 r, sin_omega1_time r]
  ring

theorem actual_integral_separation (r : Regime a Δ T eps) :
    4*eps ≤ OneSiteHalmosProjectorIntegral.integral a (omega1 Δ T eps) T-
      OneSiteHalmosProjectorIntegral.integral a (omega0 Δ T) T := by
  rw [actual_integral_difference r]
  exact sine_quotient_lower r

theorem actual_integral1_lower (r : Regime a Δ T eps) :
    T/2+4*eps≤OneSiteHalmosProjectorIntegral.integral a (omega1 Δ T eps) T := by
  have he := actual_integral_separation r
  rw [actual_integral0 r] at he
  linarith

private theorem half_increment (r : Regime a Δ T eps) :
    2*|omega1 Δ T eps/2-omega0 Δ T/2|/a=deltaOmega Δ T eps/a := by
  have he : omega1 Δ T eps/2-omega0 Δ T/2=deltaOmega Δ T eps/2 := by
    unfold omega1
    ring
  rw [he, abs_of_pos (div_pos (deltaOmega_pos r) (by norm_num))]
  ring

variable (R : Type*) [Fintype R] [DecidableEq R]

/-- One proof-side event in the full output space, with the same decoder. -/
noncomputable def decisionEvent (T eps : ℝ) (d : Workspace R → ℝ) :
    Finset (Workspace R) :=
  Finset.univ.filter (fun z => T/2+2*eps<d z)

/-- Full supplied-query distance retains the small nonzero frequency increment. -/
theorem supplied_distance (r : Regime a Δ T eps) :
    ‖suppliedQuery R a (omega1 Δ T eps/2)-suppliedQuery R a (omega0 Δ T/2)‖ ≤
      deltaOmega Δ T eps/a := by
  have he := OneSiteHalmosPair.supplied_pair_distance R a
    (omega1 Δ T eps/2) (omega0 Δ T/2) (scale_pos r)
    (by linarith [omega1_pos r]) (by linarith [omega1_le_scale r])
    (by linarith [omega0_pos r]) (by linarith [omega0_le_scale r])
  rwa [half_increment r] at he

theorem actual_event_distance (r : Regime a Δ T eps)
    (C : Circuit (Workspace R)) (ψ : Qatlib.Foundations.PureStateMath.QState (Workspace R)) (E : Finset (Workspace R))
    (hC : IsUnitaryCircuit C) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    |Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a (omega1 Δ T eps/2)) C ψ) E-
      Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a (omega0 Δ T/2)) C ψ) E| ≤
      2*(QueryCount C:ℝ)*(deltaOmega Δ T eps/a) :=
  measureProb_run_sub_le_queryCount_of_le _ _ C ψ E _
    (suppliedQuery_unitary R a (omega1 Δ T eps/2) (scale_pos r)
      (by linarith [omega1_pos r]) (by linarith [omega1_le_scale r]))
    (suppliedQuery_unitary R a (omega0 Δ T/2) (scale_pos r)
      (by linarith [omega0_pos r]) (by linarith [omega0_le_scale r]))
    hC hψ (supplied_distance R r)

private theorem first_event_bound (r : Regime a Δ T eps)
    (d : Workspace R → ℝ) (Φ : Qatlib.Foundations.PureStateMath.QState (Workspace R))
    (hfail : Qatlib.Foundations.PureStateMath.MeasureProb Φ (Finset.univ.filter (fun z => eps<
      |d z-OneSiteHalmosProjectorIntegral.integral a (omega0 Δ T) T|)) ≤ (1:ℝ)/3) :
    Qatlib.Foundations.PureStateMath.MeasureProb Φ (decisionEvent R T eps d)≤(1:ℝ)/3 := by
  have hsub : decisionEvent R T eps d ⊆ Finset.univ.filter (fun z => eps<
      |d z-OneSiteHalmosProjectorIntegral.integral a (omega0 Δ T) T|) := by
    intro z hz
    have hd : T/2+2*eps<d z := (Finset.mem_filter.mp hz).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ z, ?_⟩
    rw [actual_integral0 r]
    have habs := le_abs_self (d z-T/2)
    linarith [r.accuracy_pos]
  exact (measureProb_mono Φ hsub).trans hfail

private theorem second_event_bound (r : Regime a Δ T eps)
    (d : Workspace R → ℝ) (Φ : Qatlib.Foundations.PureStateMath.QState (Workspace R)) (hΦ : Qatlib.Foundations.PureStateMath.Normalized Φ)
    (hfail : Qatlib.Foundations.PureStateMath.MeasureProb Φ (Finset.univ.filter (fun z => eps<
      |d z-OneSiteHalmosProjectorIntegral.integral a (omega1 Δ T eps) T|)) ≤ (1:ℝ)/3) :
    (2:ℝ)/3≤Qatlib.Foundations.PureStateMath.MeasureProb Φ (decisionEvent R T eps d) := by
  have hi := actual_integral1_lower r
  have hsub : (decisionEvent R T eps d)ᶜ ⊆ Finset.univ.filter (fun z => eps<
      |d z-OneSiteHalmosProjectorIntegral.integral a (omega1 Δ T eps) T|) := by
    intro z hz
    have hn : z∉decisionEvent R T eps d := Finset.mem_compl.mp hz
    have hd : d z≤T/2+2*eps := by
      apply le_of_not_gt
      intro hbad
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ z,hbad⟩)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ z, ?_⟩
    have habs := neg_le_abs
      (d z-OneSiteHalmosProjectorIntegral.integral a (omega1 Δ T eps) T)
    linarith [r.accuracy_pos]
  have hcompl : Qatlib.Foundations.PureStateMath.MeasureProb Φ (decisionEvent R T eps d)ᶜ≤(1:ℝ)/3 :=
    (measureProb_mono Φ hsub).trans hfail
  have hsum : Qatlib.Foundations.PureStateMath.MeasureProb Φ (decisionEvent R T eps d)+
      Qatlib.Foundations.PureStateMath.MeasureProb Φ (decisionEvent R T eps d)ᶜ=1 := by
    rw [← measureProb_union Φ disjoint_compl_right, Finset.union_compl, measureProb_univ hΦ]
  linarith

/-- Decision separation is derived from the two real integral-estimation
failure bounds, with no supplied separation or integral-value premise. -/
theorem estimator_event_separation (r : Regime a Δ T eps)
    (C : Circuit (Workspace R)) (ψ : Qatlib.Foundations.PureStateMath.QState (Workspace R)) (d : Workspace R → ℝ)
    (hC : IsUnitaryCircuit C) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ)
    (hfail0 : Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a (omega0 Δ T/2)) C ψ)
      (Finset.univ.filter (fun z => eps<
        |d z-OneSiteHalmosProjectorIntegral.integral a (omega0 Δ T) T|)) ≤ (1:ℝ)/3)
    (hfail1 : Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a (omega1 Δ T eps/2)) C ψ)
      (Finset.univ.filter (fun z => eps<
        |d z-OneSiteHalmosProjectorIntegral.integral a (omega1 Δ T eps) T|)) ≤ (1:ℝ)/3) :
    (1:ℝ)/3≤
      |Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a (omega1 Δ T eps/2)) C ψ) (decisionEvent R T eps d)-
        Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a (omega0 Δ T/2)) C ψ) (decisionEvent R T eps d)| := by
  have hu := suppliedQuery_unitary R a (omega1 Δ T eps/2) (scale_pos r)
    (by linarith [omega1_pos r]) (by linarith [omega1_le_scale r])
  have hn := hC.normalized_run hu hψ
  have hp0 := first_event_bound R r d
    (Run (suppliedQuery R a (omega0 Δ T/2)) C ψ) hfail0
  have hp1 := second_event_bound R r d
    (Run (suppliedQuery R a (omega1 Δ T eps/2)) C ψ) hn hfail1
  have habs := le_abs_self
    (Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a (omega1 Δ T eps/2)) C ψ) (decisionEvent R T eps d)-
      Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a (omega0 Δ T/2)) C ψ) (decisionEvent R T eps d))
  linarith

/-- The same actual circuit has the fixed-gap Hamiltonian-query lower bound. -/
theorem estimator_queries_of_regime (r : Regime a Δ T eps)
    (C : Circuit (Workspace R)) (ψ : Qatlib.Foundations.PureStateMath.QState (Workspace R)) (d : Workspace R → ℝ)
    (hC : IsUnitaryCircuit C) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ)
    (hfail0 : Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a (omega0 Δ T/2)) C ψ)
      (Finset.univ.filter (fun z => eps<
        |d z-OneSiteHalmosProjectorIntegral.integral a (omega0 Δ T) T|)) ≤ (1:ℝ)/3)
    (hfail1 : Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a (omega1 Δ T eps/2)) C ψ)
      (Finset.univ.filter (fun z => eps<
        |d z-OneSiteHalmosProjectorIntegral.integral a (omega1 Δ T eps) T|)) ≤ (1:ℝ)/3) :
    a*T/(384*Δ*eps)≤(QueryCount C:ℝ) := by
  have hsep := estimator_event_separation R r C ψ d hC hψ hfail0 hfail1
  have he := hsep.trans (actual_event_distance R r C ψ (decisionEvent R T eps d) hC hψ)
  have ha := scale_pos r
  have ht := time_pos r
  have heps := r.accuracy_pos
  have hΔ := r.gap_pos
  have he' : (1:ℝ)/3≤(2*(QueryCount C:ℝ)*deltaOmega Δ T eps)/a :=
    he.trans_eq (by ring)
  have hm := (le_div_iff₀ ha).mp he'
  have haQ : a≤6*(QueryCount C:ℝ)*deltaOmega Δ T eps := by nlinarith
  have hqt : a*T≤(QueryCount C:ℝ)*(384*Δ*eps) := by
    calc
      a*T ≤ (6*(QueryCount C:ℝ)*deltaOmega Δ T eps)*T :=
        mul_le_mul_of_nonneg_right haQ ht.le
      _ = 192*(QueryCount C:ℝ)*eps*omega0 Δ T := by
        rw [show (6*(QueryCount C:ℝ)*deltaOmega Δ T eps)*T=
          (6*(QueryCount C:ℝ))*(deltaOmega Δ T eps*T) by ring,
          deltaOmega_mul_time r]
        ring
      _ ≤ 192*(QueryCount C:ℝ)*eps*(2*Δ) :=
        mul_le_mul_of_nonneg_left (omega0_bounds r).2.le (by positivity)
      _ = (QueryCount C:ℝ)*(384*Δ*eps) := by ring
  exact (div_le_iff₀ (by positivity : 0<384*Δ*eps)).mpr hqt

/-- Explicit original five conditions. The gap and integral formulas are
generated internally for these same supplied-oracle instances. -/
theorem estimator_queries (a Δ T eps : ℝ)
    (C : Circuit (Workspace R)) (ψ : Qatlib.Foundations.PureStateMath.QState (Workspace R)) (d : Workspace R → ℝ)
    (hΔ : 0<Δ) (heps : 0<eps) (ha : 4*Δ≤a)
    (hT : 8≤Δ*T) (hacc : eps≤1/(64*Δ))
    (hC : IsUnitaryCircuit C) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ)
    (hfail0 : Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a (omega0 Δ T/2)) C ψ)
      (Finset.univ.filter (fun z => eps<
        |d z-OneSiteHalmosProjectorIntegral.integral a (omega0 Δ T) T|)) ≤ (1:ℝ)/3)
    (hfail1 : Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a (omega1 Δ T eps/2)) C ψ)
      (Finset.univ.filter (fun z => eps<
        |d z-OneSiteHalmosProjectorIntegral.integral a (omega1 Δ T eps) T|)) ≤ (1:ℝ)/3) :
    a*T/(384*Δ*eps)≤(QueryCount C:ℝ) :=
  estimator_queries_of_regime R ⟨hΔ,heps,ha,hT,hacc⟩ C ψ d hC hψ hfail0 hfail1

end QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosGappedLower
