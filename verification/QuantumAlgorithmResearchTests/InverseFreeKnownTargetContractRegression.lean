import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownTargetPromises
import Mathlib.Tactic.FinCases
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Concepts.PauliClifford.ExactRank.MeasuredPauliShadows
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.HhlAlgorithms.Postselection

set_option autoImplicit false
namespace Qatlib.Tests.InverseFreeKnownTargetContractRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical BigOperators Matrix.Norms.L2Operator

-- Complete original-data geometry types: no E/projector/extension certificate is supplied.
example {d : ℕ} (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (ha : 0 < localBaseAmplitude Pi U0 v)
    (ha1 : localBaseAmplitude Pi U0 v < 1) :
    (knownTargetFrame Pi U0 v).conjTranspose*knownTargetFrame Pi U0 v=1 ∧
      knownTargetOperator Pi U0*knownTargetFrame Pi U0 v=
        knownTargetFrame Pi U0 v*knownTargetCompression Pi U0 v :=
  ⟨known_target_frame_isometry Pi U0 v hPi hU0 hv ha ha1,
    known_target_frame_invariant Pi U0 v hPi hU0 ha ha1⟩

example {d : ℕ} (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (ha : 0 < localBaseAmplitude Pi U0 v)
    (ha1 : localBaseAmplitude Pi U0 v < 1) :
    IsOrthogonalProjector (knownFifthProjector Pi U0 v) ∧
      knownFifthProjector Pi U0 v*knownTargetFrame Pi U0 v=0 :=
  ⟨known_fifth_projector_valid Pi U0 v hPi hU0 hv ha ha1,
    known_fifth_projector_kills Pi U0 v hPi hU0 hv ha ha1⟩

-- Actual physical probabilities, including the fifth outcome and all complementary leaves.
example {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (ha : 0 < localBaseAmplitude Pi U0 v) (ha1 : localBaseAmplitude Pi U0 v < 1)
    (zero : Fin d) (delta : ℝ) (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ delta) :
    (∀ k : Fin 4,
      (∑ b : Bool, polarLeakageProbability (knownTargetComplement Pi U0 v) U U0
        (knownTargetFrame Pi U0 v) zero k b)=1 ∧
      polarLeakageProbability (knownTargetComplement Pi U0 v) U U0
        (knownTargetFrame Pi U0 v) zero k true ≤ delta^2) ∧
    ((∑ b : Bool, polarLeakageProbability (knownFifthProjector Pi U0 v) U U0
        (knownTargetFrame Pi U0 v) zero 0 b)=1 ∧
      polarLeakageProbability (knownFifthProjector Pi U0 v) U U0
        (knownTargetFrame Pi U0 v) zero 0 true ≤ delta^2) :=
  known_target_leakage_probabilities Pi U0 v hPi hU0 hv ha ha1 U hU zero delta hc

example {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (ha : 0 < localBaseAmplitude Pi U0 v)
    (ha1 : localBaseAmplitude Pi U0 v < 1) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    let B := knownResidualCompression Pi U U0 v
    let F := knownTargetComplement Pi U0 v*(U0.conjTranspose*U)*knownTargetFrame Pi U0 v
    B.conjTranspose*B+F.conjTranspose*F=1 :=
  known_target_residual_gram Pi U U0 v hPi hU0 hv ha ha1 hU

-- This exact target identity deliberately retains arbitrary U; only the physical law needs hU.
example {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (ha : 0 < localBaseAmplitude Pi U0 v)
    (ha1 : localBaseAmplitude Pi U0 v < 1) (zero : Fin d) :
    (localBaseAmplitude Pi U v)^2 =
      ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (knownTargetCompression Pi U0 v *ᵥ
        (knownResidualCompression Pi U U0 v *ᵥ Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)))‖^2 +
      polarLeakageProbability (knownFifthProjector Pi U0 v) U U0
        (knownTargetFrame Pi U0 v) zero 0 true :=
  known_target_amplitude_split Pi U U0 v hPi hU0 hv ha ha1 zero

example {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (ha : 0 < localBaseAmplitude Pi U0 v) (ha1 : localBaseAmplitude Pi U0 v < 1)
    (p m zero : Fin d) (hpm : p ≠ m) (j : Fin 3) (delta tau : ℝ) (hd : delta ≤ 1/32)
    (hc : ∃ zeta : ℂ, ‖zeta‖=1 ∧ ‖U-zeta•U0‖ ≤ delta)
    (ht0 : 0 < tau) (ht1 : tau < 1/4) :
    let B := knownTargetAxisBasis Pi U0 v p m j
    let z := polarAxisProduct (knownResidualCompression Pi U U0 v) j
    (253/256 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : FiveRepeatedRecord 3 delta tau => |fiveConfidentEstimate delta tau omega-z.arg| ≤ tau),
      fiveRepeatedMass B U U0 p m zero hpm 3 delta tau omega) ∧
    (∀ r : FiveFreshCoins (fiveRepeatedPower 3 delta tau),
      (freshDataQueries (fiveRepeatedProgram B U0 p m zero 3 delta tau r) : ℝ) ≤
        600000*(1/tau+delta^2/tau^2)) :=
  known_target_axis_success_and_queries Pi U U0 v hPi hU hU0 hv ha ha1
    p m zero hpm j delta tau hd hc ht0 ht1

-- The original interior promise, not a reference-amplitude certificate, feeds this public endpoint.
example {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta : ℝ) (ha : 0 < alpha) (hb : beta < 1)
    (hl : alpha ≤ localBaseAmplitude Pi U v) (hu : localBaseAmplitude Pi U v ≤ beta)
    (p m zero : Fin d) (hpm : p ≠ m) (j : Fin 3) (delta tau : ℝ)
    (hd : delta ≤ 1/32) (hinterior : delta ≤ min alpha (1-beta)/2)
    (hc : ∃ zeta : ℂ, ‖zeta‖=1 ∧ ‖U-zeta•U0‖ ≤ delta)
    (ht0 : 0 < tau) (ht1 : tau < 1/4) :
    let B := knownTargetAxisBasis Pi U0 v p m j
    let z := polarAxisProduct (knownResidualCompression Pi U U0 v) j
    (253/256 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : FiveRepeatedRecord 3 delta tau => |fiveConfidentEstimate delta tau omega-z.arg| ≤ tau),
      fiveRepeatedMass B U U0 p m zero hpm 3 delta tau omega) ∧
    (∀ r : FiveFreshCoins (fiveRepeatedPower 3 delta tau),
      (freshDataQueries (fiveRepeatedProgram B U0 p m zero 3 delta tau r) : ℝ) ≤
        600000*(1/tau+delta^2/tau^2)) :=
  promised_target_axis_success_and_queries Pi U U0 v hPi hU hU0 hv alpha beta ha hb hl hu
    p m zero hpm j delta tau hd hinterior hc ht0 ht1

example {d : ℕ} (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d) (k : Fin 4) :
    QueryCount (polarLeakageCircuit U0 (knownTargetFrame Pi U0 v) zero k)=1 ∧
      GateCount (polarLeakageCircuit U0 (knownTargetFrame Pi U0 v) zero k)=2 :=
  polar_leakage_circuit_queries U0 (knownTargetFrame Pi U0 v) zero k

example {d : ℕ} (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (ha : 0 < localBaseAmplitude Pi U0 v)
    (ha1 : localBaseAmplitude Pi U0 v < 1) (zero : Fin d) (k : Fin 4) :
    IsUnitaryCircuit (polarLeakageCircuit U0 (knownTargetFrame Pi U0 v) zero k) :=
  polar_leakage_circuit_unitary U0 (knownTargetFrame Pi U0 v) zero k hU0
    (known_target_frame_isometry Pi U0 v hPi hU0 hv ha ha1)

private noncomputable def toy : Operator 2 := !![1/2,1/8;1/8,1/2]
private theorem y_forward :
    pauliBasisMatrix 1*toy*(pauliBasisMatrix 1).conjTranspose =
      !![1/2,-Complex.I/8;Complex.I/8,1/2] := by
  rw [pauliBasisMatrix_one, Matrix.conjTranspose_smul]
  rw [show star ((Real.sqrt 2 : ℂ)⁻¹)=(Real.sqrt 2 : ℂ)⁻¹ by simp]
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_sqrt2_mul_self]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [toy, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, map_ofNat] <;> ring_nf <;> norm_num [Complex.I_sq]
private theorem y_reverse :
    (pauliBasisMatrix 1).conjTranspose*toy*pauliBasisMatrix 1 = !![5/8,0;0,3/8] := by
  rw [pauliBasisMatrix_one, Matrix.conjTranspose_smul]
  rw [show star ((Real.sqrt 2 : ℂ)⁻¹)=(Real.sqrt 2 : ℂ)⁻¹ by simp]
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_sqrt2_mul_self]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [toy, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, map_ofNat]
  ring_nf
  norm_num [Complex.I_sq]

-- Reversing T and T-adjoint really changes the signal: 1/4 versus 15/64.
example : polarAxisProduct toy 1 = 1/4 ∧
    ((pauliBasisMatrix 1).conjTranspose*toy*pauliBasisMatrix 1) 0 0 *
      star (((pauliBasisMatrix 1).conjTranspose*toy*pauliBasisMatrix 1) 1 1) = 15/64 := by
  rw [polarAxisProduct, y_forward, y_reverse]
  norm_num

end Qatlib.Tests.InverseFreeKnownTargetContractRegression
