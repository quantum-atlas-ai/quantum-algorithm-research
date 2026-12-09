import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurAngleBitPrep
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth

/- Exact static Hadamard identification: identify the explicit STATIC H parameters,
including their global phase. No word, resources or angle controls are changed. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurAngleBitPrep
open Matrix
set_option autoImplicit false

/-- The fixed Euler datum delta=pi/2, alpha=-pi, theta=pi/2, beta=0
is exactly H, not merely H up to a global phase. -/
theorem h_angles_exact : knownQubitUnitary hAngles=Hadamard := by
  have hn : (Real.sqrt 2 : ℂ)≠0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  have hroot : (Real.sqrt 2 : ℂ)/2=(Real.sqrt 2 : ℂ)⁻¹ := by
    calc
      (Real.sqrt 2 : ℂ)/2=(Real.sqrt 2 : ℂ)/(Real.sqrt 2 : ℂ)^2 := by rw [sqrt2_sq]
      _=(Real.sqrt 2 : ℂ)⁻¹ := by field_simp [hn]
  have hhalf : (Real.pi/2)/2=Real.pi/4 := by ring
  have hc : (Real.cos ((Real.pi/2)/2) : ℂ)=(Real.sqrt 2 : ℂ)⁻¹ := by
    rw [hhalf,Real.cos_pi_div_four]
    push_cast
    exact hroot
  have hs : (Real.sin ((Real.pi/2)/2) : ℂ)=(Real.sqrt 2 : ℂ)⁻¹ := by
    rw [hhalf,Real.sin_pi_div_four]
    push_cast
    exact hroot
  have hp : Complex.exp (((Real.pi/2:ℝ):ℂ)*Complex.I)=Complex.I := by
    simpa only [Complex.ofReal_div,Complex.ofReal_ofNat] using Complex.exp_pi_div_two_mul_I
  have hm : Complex.exp (((-(Real.pi/2):ℝ):ℂ)*Complex.I)= -Complex.I := by
    have he : -(Real.pi/2)=(-Real.pi)/2 := by ring
    rw [he]
    simpa only [Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat] using
      Complex.exp_neg_pi_div_two_mul_I
  ext a c
  cases a <;> cases c <;>
    simp only [hAngles,knownQubitUnitary,Matrix.smul_apply,smul_eq_mul,
      eulerPRP_ff,eulerPRP_ft,eulerPRP_tf,eulerPRP_tt,
      zero_div,neg_div,neg_zero,Complex.ofReal_zero,zero_mul,
      Complex.exp_zero,mul_one,hp,hm,hc,hs]
  all_goals simp [Hadamard,←mul_assoc]

/-- Direct consumption of the actual six-gate table with its E control phase.
Conjugating this middle table by the two existing high-wire X gates yields
negative control; the full-register composition is proved in the Clean module. -/
theorem controlled_h_run (b : ℕ) (x : Reg (width b)) (phi : Qatlib.Foundations.PureStateMath.QState Bool) :
    Run (1 : Matrix (Reg (width b)) (Reg (width b)) ℂ)
      (reflectionCompile (multiKnownPairSteps (highWire b) (lowWire b) hAngles))
      (multiWireState (lowWire b) x phi) =
      multiWireState (lowWire b) x (ApplyGate (if x (highWire b) then Hadamard else 1) phi) := by
  have hdis : highWire b≠lowWire b := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [highWire,lowWire] at hv
    omega
  have h := multiKnownPairSteps_action (highWire b) (lowWire b) hdis hAngles x phi
  simpa only [h_angles_exact] using h

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurAngleBitPrep
