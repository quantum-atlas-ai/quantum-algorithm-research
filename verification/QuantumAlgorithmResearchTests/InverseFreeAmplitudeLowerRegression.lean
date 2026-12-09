import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeLowerProtocol
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeWorkspace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum

set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.InverseFreeAmplitudeLowerRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical BigOperators ComplexOrder Matrix.Norms.L2Operator

example {d : ℕ} (Pi : Operator d) (hPi : IsOrthogonalProjector Pi)
    (h0 : Pi ≠ 0) (h1 : Pi ≠ 1) :
    ∃ u w : Qatlib.Foundations.PureStateMath.QState (Fin d), Qatlib.Foundations.PureStateMath.Normalized u ∧ Qatlib.Foundations.PureStateMath.Normalized w ∧
      Pi *ᵥ u = u ∧ Pi *ᵥ w = 0 ∧ Qatlib.Foundations.PureStateMath.Inner u w = 0 :=
  amplitude_projector_directions Pi hPi h0 h1

example {d : ℕ} (Pi : Operator d) (v u w : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (hu : Qatlib.Foundations.PureStateMath.Normalized u) (hw : Qatlib.Foundations.PureStateMath.Normalized w) (huw : Qatlib.Foundations.PureStateMath.Inner u w=0)
    (hpu : Pi *ᵥ u=u) (hpw : Pi *ᵥ w=0) (T : Operator 2) :
    localBaseAmplitude Pi (amplitudePlaneOracle v u w zero T) v = ‖T 0 0‖ :=
  amplitude_plane_oracle_target Pi v u w zero hv hu hw huw hpu hpw T

example {d : ℕ} (k : ℕ) (U V : Operator d) :
    ‖amplitudeOracleLift k U-amplitudeOracleLift k V‖ ≤ ‖U-V‖ :=
  amplitude_oracle_lift_distance k U V

example {d : ℕ} (U V : Operator d) :
    ‖amplitudeOracleLift 0 U-amplitudeOracleLift 0 V‖ = 0 := by
  have : IsEmpty (Fin (d*0)) := by rw [Nat.mul_zero]; infer_instance
  have h : amplitudeOracleLift 0 U=amplitudeOracleLift 0 V := Subsingleton.elim _ _
  rw [h,sub_self,norm_zero]

private noncomputable def rankTwo : Operator 3 :=
  Matrix.diagonal (fun i => if i.val=2 then 0 else 1)
private noncomputable def complexAnchor : Qatlib.Foundations.PureStateMath.QState (Fin 3) :=
  fun i => if i.val=1 then (3/5:ℂ) else if i.val=2 then (4/5:ℂ)*Complex.I else 0

private theorem complex_anchor_normalized : Qatlib.Foundations.PureStateMath.Normalized complexAnchor := by
  norm_num [Qatlib.Foundations.PureStateMath.Normalized,complexAnchor,Fin.sum_univ_succ,norm_mul]
private theorem plane_orthogonal : Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket (0:Fin 3)) (Qatlib.Foundations.PureStateMath.Ket 2)=0 := by
  simp [Qatlib.Foundations.PureStateMath.Inner,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

-- Non-computational complex phase, nontrivial rank-two target, and a full 3D oracle.
example (T : Operator 2) :
    localBaseAmplitude rankTwo (amplitudePlaneOracle complexAnchor (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 2) 1 T)
      complexAnchor = ‖T 0 0‖ := by
  apply amplitude_plane_oracle_target rankTwo complexAnchor (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 2) 1
    complex_anchor_normalized (normalized_ket _) (normalized_ket _) plane_orthogonal
  · ext i
    fin_cases i <;> norm_num [rankTwo,Matrix.mulVec,Matrix.diagonal_apply,dotProduct,Qatlib.Foundations.PureStateMath.Ket,Fin.sum_univ_succ]
  · ext i
    simp only [rankTwo,Matrix.mulVec_diagonal,Qatlib.Foundations.PureStateMath.Ket]
    by_cases hi : i=2
    · subst i; norm_num
    · simp [hi]

example (T S : Operator 2) :
    ‖amplitudePlaneOracle complexAnchor (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 2) 1 T-
      amplitudePlaneOracle complexAnchor (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 2) 1 S‖ ≤ ‖T-S‖ :=
  amplitude_plane_oracle_distance complexAnchor (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 2) 1
    complex_anchor_normalized (normalized_ket _) (normalized_ket _) plane_orthogonal T S

#print axioms amplitude_projector_directions
#print axioms amplitude_plane_oracle_target
#print axioms amplitude_plane_oracle_distance
#print axioms amplitude_oracle_lift_distance

-- Independent complete end-to-end type, including all physical and success premises.
example {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (Pi : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he0 : 0 < epsilon) (he : epsilon ≤ (beta-alpha)/8)
    (k : ℕ) (p : FinDist J) (P : J → ObservedCircuit (Fin (d*k)))
    (hP : ∀ j, observedWellFormed (P j)) (N : ℕ)
    (hN : ∀ j, observedQueryBudget (P j) ≤ N)
    (rho : Operator (d*k)) (hrho : rho.PosSemidef) (htrace : (trace rho).re=1)
    (decode : J → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ),
      alpha ≤ localBaseAmplitude Pi U v → localBaseAmplitude Pi U v ≤ beta →
      (2/3:ℝ) ≤ amplitudeSeedEventMass p P hP (amplitudeOracleLift k U)
        (amplitude_oracle_lift_unitary k U hU) rho
        (fun j record => |decode j record-localBaseAmplitude Pi U v| ≤ epsilon)) :
    (1-beta)/(12*epsilon) ≤ (N:ℝ) :=
  interior_amplitude_adaptive_lower Pi v zero hPi h0 h1 hv alpha beta epsilon
    ha hab hb he0 he k p P hP N hN rho hrho htrace decode hsuccess

private theorem rank_two_valid : IsOrthogonalProjector rankTwo := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rankTwo,Matrix.mul_apply,Matrix.diagonal_apply,Fin.sum_univ_succ]
  · change rankTwo.conjTranspose=rankTwo
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rankTwo,Matrix.conjTranspose_apply,Matrix.diagonal_apply]
private theorem rank_two_nonzero : rankTwo ≠ 0 := by
  intro h
  have hh := congrArg (fun M : Operator 3 => M 0 0) h
  norm_num [rankTwo,Matrix.diagonal_apply] at hh
private theorem rank_two_not_one : rankTwo ≠ 1 := by
  intro h
  have hh := congrArg (fun M : Operator 3 => M 2 2) h
  norm_num [rankTwo,Matrix.diagonal_apply] at hh

-- The hard pair is genuinely produced for this complex anchor and rank-two target.
example (epsilon : ℝ) (he0 : 0 < epsilon) (he : epsilon ≤ 1/16) :
    ∃ U V : Operator 3, U ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
      V ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
      (1/4:ℝ) ≤ localBaseAmplitude rankTwo U complexAnchor ∧
      localBaseAmplitude rankTwo U complexAnchor ≤ 3/4 ∧
      (1/4:ℝ) ≤ localBaseAmplitude rankTwo V complexAnchor ∧
      localBaseAmplitude rankTwo V complexAnchor ≤ 3/4 ∧
      localBaseAmplitude rankTwo V complexAnchor-localBaseAmplitude rankTwo U complexAnchor=4*epsilon ∧
      ‖U-V‖ ≤ 16*epsilon := by
  have h := amplitude_original_hard_pair rankTwo complexAnchor 1 rank_two_valid
    rank_two_nonzero rank_two_not_one complex_anchor_normalized (1/4) (3/4) epsilon
    (by norm_num) (by norm_num) (by norm_num) he0 (by norm_num; exact he)
  convert h using 1
  ring

#print axioms amplitude_original_hard_pair
#print axioms interior_amplitude_adaptive_lower
end Qatlib.Tests.InverseFreeAmplitudeLowerRegression
