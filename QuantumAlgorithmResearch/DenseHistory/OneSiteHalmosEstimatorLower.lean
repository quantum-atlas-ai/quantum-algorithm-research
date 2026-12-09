import QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosIntegral
import QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosReadout
import Qatlib.Foundations.BornMetrics.EventProbability
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Foundations.QueryWordCore.Circuit.IsUnitaryCircuit

/-!
Original-integral estimation implies a query lower bound for the supplied
one-site Halmos oracle pair. One fixed circuit, normalized input and real
decoder are used for both full physical runs. The two assumptions below
are exactly their integral-estimation Born failure bounds, not an assumed
decision separation or an assumed integral-value formula.

The target integral is the actual Y readout in the fixed computational
state rho0 from OneSiteHalmosIntegral. The algorithm's workspace input may
be arbitrary and entangled; it need not equal that physical target state.
The zero-field integral is zero and the positive hard-field integral is
at most -4 epsilon. Thus the same decoder event d < -2 epsilon has mass
at most 1/3 on the zero oracle and at least 2/3 on the hard oracle.

The resulting lower bound counts the actual query instructions of the
same circuit. Fixed gates and the decoder are uncharged, controlled access
is explicitly supplied, and backward access is the same selfadjoint
oracle. There is no native gate/CPU lower bound, classical access to the
unknown coefficient, adaptive measured-program conversion, or fixed-gap
claim. The hard family includes the scalar identity shift and its gap
shrinks with the hard field. This is the existing Proposition 6 mechanism,
not a new lower-bound principle or a general G4/G5 completion.

-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosEstimatorLower

open Matrix Qatlib OneSiteHalmosReadout
open scoped Classical Matrix.Norms.L2Operator

variable (R : Type*) [Fintype R] [DecidableEq R]

/-- One fixed decoder event for both actual oracle runs. This Finset is a
proof-side measurement event, not an additional oracle instruction. -/
noncomputable def decisionEvent (ε : ℝ) (d : Workspace R → ℝ) : Finset (Workspace R) :=
  Finset.univ.filter (fun z => d z < -2*ε)

theorem hardFrequency_eq_hardField (ε T : ℝ) :
    hardFrequency ε T=OneSiteHalmosIntegral.hardField T ε := rfl

private theorem zero_event_bound (a ε T : ℝ) (d : Workspace R → ℝ)
    (Φ : Qatlib.Foundations.PureStateMath.QState (Workspace R)) (hε : 0<ε)
    (hfail : Qatlib.Foundations.PureStateMath.MeasureProb Φ
      (Finset.univ.filter (fun z => ε < |d z-OneSiteHalmosIntegral.integral a 0 T|)) ≤
        (1:ℝ)/3) :
    Qatlib.Foundations.PureStateMath.MeasureProb Φ (decisionEvent R ε d) ≤ (1:ℝ)/3 := by
  have hsub : decisionEvent R ε d ⊆
      Finset.univ.filter (fun z => ε < |d z-OneSiteHalmosIntegral.integral a 0 T|) := by
    intro z hz
    have hd : d z < -2*ε := (Finset.mem_filter.mp hz).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ z,?_⟩
    rw [OneSiteHalmosIntegral.integral_zero,sub_zero]
    have habs := neg_le_abs (d z)
    linarith
  exact (measureProb_mono Φ hsub).trans hfail

private theorem hard_event_bound (a ε T : ℝ) (d : Workspace R → ℝ)
    (Φ : Qatlib.Foundations.PureStateMath.QState (Workspace R)) (hΦ : Qatlib.Foundations.PureStateMath.Normalized Φ)
    (hε : 0<ε) (hε1 : ε≤1/16) (hT : 1≤T)
    (hfail : Qatlib.Foundations.PureStateMath.MeasureProb Φ
      (Finset.univ.filter (fun z => ε <
        |d z-OneSiteHalmosIntegral.integral a (hardFrequency ε T) T|)) ≤ (1:ℝ)/3) :
    (2:ℝ)/3 ≤ Qatlib.Foundations.PureStateMath.MeasureProb Φ (decisionEvent R ε d) := by
  have hi : OneSiteHalmosIntegral.integral a (hardFrequency ε T) T ≤ -4*ε := by
    rw [hardFrequency_eq_hardField]
    exact OneSiteHalmosIntegral.hard_integral_le a T ε hT hε hε1
  have hsub : (decisionEvent R ε d)ᶜ ⊆
      Finset.univ.filter (fun z => ε <
        |d z-OneSiteHalmosIntegral.integral a (hardFrequency ε T) T|) := by
    intro z hz
    have hn : z ∉ decisionEvent R ε d := Finset.mem_compl.mp hz
    have hd : -2*ε ≤ d z := by
      apply le_of_not_gt
      intro hbad
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ z,hbad⟩)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ z,?_⟩
    have habs := le_abs_self (d z-OneSiteHalmosIntegral.integral a (hardFrequency ε T) T)
    linarith
  have hcompl : Qatlib.Foundations.PureStateMath.MeasureProb Φ (decisionEvent R ε d)ᶜ ≤ (1:ℝ)/3 :=
    (measureProb_mono Φ hsub).trans hfail
  have hsum : Qatlib.Foundations.PureStateMath.MeasureProb Φ (decisionEvent R ε d)+Qatlib.Foundations.PureStateMath.MeasureProb Φ (decisionEvent R ε d)ᶜ=1 := by
    rw [← measureProb_union Φ disjoint_compl_right,Finset.union_compl,measureProb_univ hΦ]
  linarith

/-- Event separation is proved from the two literal integral-estimation
failure bounds, on the same circuit/input/decoder and complete outputs. -/
theorem estimator_event_separation (a ε T : ℝ) (C : Circuit (Workspace R))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Workspace R)) (d : Workspace R → ℝ)
    (ha : 1≤a) (hε : 0<ε) (hε1 : ε≤1/16) (hT : 1≤T)
    (hC : IsUnitaryCircuit C) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ)
    (hfail0 : Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a 0) C ψ)
      (Finset.univ.filter (fun z => ε < |d z-OneSiteHalmosIntegral.integral a 0 T|)) ≤
        (1:ℝ)/3)
    (hfail1 : Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a (hardFrequency ε T)) C ψ)
      (Finset.univ.filter (fun z => ε <
        |d z-OneSiteHalmosIntegral.integral a (hardFrequency ε T) T|)) ≤ (1:ℝ)/3) :
    (1:ℝ)/3 ≤
      |Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a (hardFrequency ε T)) C ψ) (decisionEvent R ε d)-
        Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a 0) C ψ) (decisionEvent R ε d)| := by
  have hd := hardFrequency_domain a ε T ha hε hε1 hT
  have hu := suppliedQuery_unitary R a (hardFrequency ε T) (by linarith) hd.1.le hd.2
  have hn : Qatlib.Foundations.PureStateMath.Normalized (Run (suppliedQuery R a (hardFrequency ε T)) C ψ) :=
    hC.normalized_run hu hψ
  have hp0 := zero_event_bound R a ε T d (Run (suppliedQuery R a 0) C ψ) hε hfail0
  have hp1 := hard_event_bound R a ε T d
    (Run (suppliedQuery R a (hardFrequency ε T)) C ψ) hn hε hε1 hT hfail1
  have habs := le_abs_self
    (Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a (hardFrequency ε T)) C ψ) (decisionEvent R ε d)-
      Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a 0) C ψ) (decisionEvent R ε d))
  linarith

/-- Actual query lower bound for an integral estimator correct on both
members of the fixed-norm, common-normalization supplied oracle pair. No
hsep or integral-value law is a caller premise. -/
theorem integral_estimator_queries (a ε T : ℝ) (C : Circuit (Workspace R))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Workspace R)) (d : Workspace R → ℝ)
    (ha : 1≤a) (hε : 0<ε) (hε1 : ε≤1/16) (hT : 1≤T)
    (hC : IsUnitaryCircuit C) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ)
    (hfail0 : Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a 0) C ψ)
      (Finset.univ.filter (fun z => ε < |d z-OneSiteHalmosIntegral.integral a 0 T|)) ≤
        (1:ℝ)/3)
    (hfail1 : Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a (hardFrequency ε T)) C ψ)
      (Finset.univ.filter (fun z => ε <
        |d z-OneSiteHalmosIntegral.integral a (hardFrequency ε T) T|)) ≤ (1:ℝ)/3) :
    a*T^2/(96*ε) ≤ (QueryCount C:ℝ) := by
  exact scaled_decision_queries R a ε T C ψ (decisionEvent R ε d) ha hε hε1 hT hC hψ
    (estimator_event_separation R a ε T C ψ d ha hε hε1 hT hC hψ hfail0 hfail1)

end QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosEstimatorLower
