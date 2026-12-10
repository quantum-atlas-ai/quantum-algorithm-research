import QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosOracle
import Qatlib.Concepts.LchsSimulation.StaticLchs.ReadoutError
import Qatlib.Concepts.NativeNumerics.LayeredMean.CountedHHLProgram
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Foundations.OperatorErrors.OperatorError
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.NativeNumerics.LayeredMean
open Qatlib.Concepts.ReferenceError.RefTraceError

/-!
Actual counted-query readout for the supplied one-site Halmos family.
The canonical query has an explicitly supplied control and any finite spectator.
Both full runs use the same circuit, input state and output event. The input may
be entangled across all registers. Fixed interleavings are the same for the two
supplied oracles; they may depend on the jointly known promise-pair parameters.

This is an oracle-query bound, with fixed unitary gates uncharged. It does not
give classical access to h, synthesize an unknown control, prove a gate/CPU lower
bound for explicit coefficients, or cover arbitrary adaptive measured programs.
The conditional decision theorem still requires an actual event separation;
it does not assume or certify an integral-estimation law. The time-scaled pair
is the known Proposition 6 mechanism specialized to the one-site fixed-norm
family; this module does not assert novelty of that mechanism.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosReadout

open Matrix Qatlib OneSiteHalmosOracle
open scoped Classical Matrix.Norms.L2Operator

variable (R : Type*) [Fintype R] [DecidableEq R]

abbrev Workspace := Bool × ((Bool × Bool) × R)

noncomputable def suppliedQuery (a h : ℝ) :
    Matrix (Workspace R) (Workspace R) ℂ :=
  controlOracle (TensorGate (oracle a h) (1 : Matrix R R ℂ))

theorem suppliedQuery_unitary (a h : ℝ) (ha : 0<a) (hh : 0≤h) (hha : h≤a/2) :
    suppliedQuery R a h ∈ Matrix.unitaryGroup (Workspace R) ℂ :=
  controlOracle_unitary (tensorGate_unitary (oracle_unitary a h ha hh hha)
    (Matrix.unitaryGroup R ℂ).one_mem)

theorem suppliedQuery_adjoint (a h : ℝ) :
    (suppliedQuery R a h)ᴴ=suppliedQuery R a h := by
  rw [suppliedQuery,controlOracle_adjoint,tensorGate_conjTranspose,
    (oracle_selfAdjoint a h).eq,Matrix.conjTranspose_one]

theorem suppliedQuery_distance (a h : ℝ) (ha : 0<a) (hh : 0≤h) (hha : h≤a/2) :
    ‖suppliedQuery R a h-suppliedQuery R a 0‖ ≤ 2*h/a := by
  have he : TensorGate (oracle a h) (1 : Matrix R R ℂ)-
      TensorGate (oracle a 0) (1 : Matrix R R ℂ)=
        TensorGate (oracle a h-oracle a 0) (1 : Matrix R R ℂ) := by
    ext ⟨i,r⟩ ⟨j,s⟩
    simp only [Matrix.sub_apply,tensorGate_apply]
    ring
  calc
    ‖suppliedQuery R a h-suppliedQuery R a 0‖ ≤
        ‖TensorGate (oracle a h) (1 : Matrix R R ℂ)-
          TensorGate (oracle a 0) (1 : Matrix R R ℂ)‖ :=
      norm_controlOracle_sub _ _
    _ = ‖oracle a h-oracle a 0‖*‖(1 : Matrix R R ℂ)‖ := by
      rw [he,l2_norm_tensorGate]
    _ ≤ ‖oracle a h-oracle a 0‖*1 :=
      mul_le_mul_of_nonneg_left
        (l2_norm_unitary_le_one (Matrix.unitaryGroup R ℂ).one_mem) (norm_nonneg _)
    _ ≤ 2*h/a := by rw [mul_one]; exact oracle_distance a h ha hh hha

theorem actual_event_distance (a h : ℝ) (C : Circuit (Workspace R))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Workspace R)) (E : Finset (Workspace R))
    (ha : 0<a) (hh : 0≤h) (hha : h≤a/2)
    (hC : IsUnitaryCircuit C) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    |Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a h) C ψ) E-
      Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a 0) C ψ) E| ≤
        2*(QueryCount C:ℝ)*(2*h/a) :=
  measureProb_run_sub_le_queryCount_of_le _ _ C ψ E _
    (suppliedQuery_unitary R a h ha hh hha)
    (suppliedQuery_unitary R a 0 ha le_rfl (by linarith)) hC hψ
    (suppliedQuery_distance R a h ha hh hha)

/-- A separated event in the same actual two runs forces paid queries. -/
theorem decision_queries (a h : ℝ) (C : Circuit (Workspace R))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Workspace R)) (E : Finset (Workspace R))
    (ha : 0<a) (hh : 0<h) (hha : h≤a/2)
    (hC : IsUnitaryCircuit C) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ)
    (hsep : (1:ℝ)/3 ≤ |Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a h) C ψ) E-
      Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a 0) C ψ) E|) :
    a/(12*h) ≤ (QueryCount C:ℝ) := by
  have he := hsep.trans (actual_event_distance R a h C ψ E ha hh.le hha hC hψ)
  have he' : (1:ℝ)/3 ≤ (4*(QueryCount C:ℝ)*h)/a := he.trans_eq (by ring)
  have hmul := (le_div_iff₀ ha).mp he'
  apply (div_le_iff₀ (by positivity : 0<12*h)).mpr
  nlinarith [hmul]

noncomputable def hardFrequency (ε T : ℝ) : ℝ := 8*ε/T^2

theorem hardFrequency_domain (a ε T : ℝ) (ha : 1≤a) (hε : 0<ε)
    (hε1 : ε≤1/16) (hT : 1≤T) :
    0<hardFrequency ε T ∧ hardFrequency ε T≤a/2 := by
  have hT0 : 0<T := by linarith
  have hT2 : 1≤T^2 := by nlinarith
  constructor
  · unfold hardFrequency
    positivity
  · unfold hardFrequency
    apply (div_le_iff₀ (sq_pos_of_pos hT0)).mpr
    nlinarith

/-- This uses a supplied separating event, not an unproved success-to-event
transport. The original integral consumer must establish that premise. -/
theorem scaled_decision_queries (a ε T : ℝ) (C : Circuit (Workspace R))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Workspace R)) (E : Finset (Workspace R))
    (ha : 1≤a) (hε : 0<ε) (hε1 : ε≤1/16) (hT : 1≤T)
    (hC : IsUnitaryCircuit C) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ)
    (hsep : (1:ℝ)/3 ≤
      |Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a (hardFrequency ε T)) C ψ) E-
        Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a 0) C ψ) E|) :
    a*T^2/(96*ε) ≤ (QueryCount C:ℝ) := by
  have hd := hardFrequency_domain a ε T ha hε hε1 hT
  have hq := decision_queries R a (hardFrequency ε T) C ψ E
    (by linarith) hd.1 hd.2 hC hψ hsep
  have he : a/(12*hardFrequency ε T)=a*T^2/(96*ε) := by
    unfold hardFrequency
    field_simp [ne_of_gt hε,show T≠0 by linarith]
    ring
  rwa [he] at hq

end QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosReadout
