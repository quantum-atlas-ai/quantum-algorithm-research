import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurAngleBitPrep
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdder
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Push
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth

/- Actual full-angle execution.
The target angle is decoded from the ACTUAL physical control wires. There is
no supplied theta, rotation-matrix promise or angle-input preparation claim.
The exact previously defined word is unchanged; no new resource helper. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurAngleBitPrep
open Qatlib Matrix
open scoped Classical BigOperators
set_option autoImplicit false

/-- Physical LSB-first angle bits, excluding both tag wires. -/
def angleBits (b : ℕ) (x : Reg (width b)) : Reg b := fun j => x (angleWire b j)

def angleValue (b : ℕ) (x : Reg (width b)) : ℕ := booleanWordLSBValue b (angleBits b x)

private noncomputable def firedAngle (b : ℕ) (x : Reg (width b)) (j : Fin b) : ℝ :=
  if x (angleWire b j) then -2*Real.pi*(2:ℝ)^j.val/(2:ℝ)^b else 0

private theorem bit_run_rotation (b : ℕ) (j : Fin b)
    (x : Reg (width b)) (phi : Qatlib.Foundations.PureStateMath.QState Bool) :
    Run (1 : Matrix (Reg (width b)) (Reg (width b)) ℂ)
      (reflectionCompile (bitSteps b j)) (multiWireState (highWire b) x phi) =
      multiWireState (highWire b) x
        (ApplyGate (qubitEulerRotation (firedAngle b x j)) phi) := by
  rw [bit_run]
  cases h : x (angleWire b j) <;>
    simp only [h,Bool.false_eq_true,if_false,if_true,firedAngle,qubitEulerRotation_zero]

/-- Every physical bit table is executed in source list order. Controls and
all other spectator wires remain fixed as in the original raw x. This lemma
allows arbitrary lists (even repeated controls); it requires no supplied sum. -/
private theorem angle_list_run (b : ℕ) (js : List (Fin b))
    (x : Reg (width b)) (phi : Qatlib.Foundations.PureStateMath.QState Bool) :
    Run (1 : Matrix (Reg (width b)) (Reg (width b)) ℂ)
      (reflectionCompile (js.flatMap (bitSteps b))) (multiWireState (highWire b) x phi) =
      multiWireState (highWire b) x
        (ApplyGate (qubitEulerRotation ((js.map (firedAngle b x)).sum)) phi) := by
  induction js generalizing phi with
  | nil => simp [reflectionCompile,qubitEulerRotation_zero]
  | cons j js ih =>
      rw [List.flatMap_cons,reflectionCompile_append,run_append,bit_run_rotation,ih]
      rw [←applyGate_mul,qubitEulerRotation_mul]
      simp only [List.map_cons,List.sum_cons]
      rw [add_comm ((js.map (firedAngle b x)).sum) (firedAngle b x j)]

private theorem angleValue_decode (b : ℕ) (x : Reg (width b)) :
    (angleValue b x : ℝ)=
      ∑ j : Fin b, (if x (angleWire b j) then (1:ℝ) else 0)*(2:ℝ)^j.val := by
  unfold angleValue angleBits
  simp only [boolean_word_lsb_value,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> norm_num

private theorem firedAngle_sum (b : ℕ) (x : Reg (width b)) :
    (((List.finRange b).map (firedAngle b x)).sum : ℝ)=
      -2*Real.pi*(angleValue b x : ℝ)/(2:ℝ)^b := by
  rw [←List.ofFn_eq_map,List.sum_ofFn,angleValue_decode]
  calc
    (∑ j : Fin b, firedAngle b x j) =
        ∑ j : Fin b, (-2*Real.pi/(2:ℝ)^b)*
          ((if x (angleWire b j) then (1:ℝ) else 0)*(2:ℝ)^j.val) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold firedAngle
      split_ifs <;> ring
    _ = (-2*Real.pi/(2:ℝ)^b)*
        ∑ j : Fin b, ((if x (angleWire b j) then (1:ℝ) else 0)*(2:ℝ)^j.val) := by
      rw [Finset.mul_sum]
    _ = -2*Real.pi*(∑ j : Fin b,
        (if x (angleWire b j) then (1:ℝ) else 0)*(2:ℝ)^j.val)/(2:ℝ)^b := by ring

/-- The COMPLETE actual angleSteps word implements a rotation whose angle is
read from its actual control wires. There is no external real angle input.
It is valid for every raw register and arbitrary target state; target mixing
preserves all angle wires and the low tag spectator in multiWireState. -/
theorem angle_run (b : ℕ) (x : Reg (width b)) (phi : Qatlib.Foundations.PureStateMath.QState Bool) :
    let r := booleanWordLSBValue b (fun j => x (angleWire b j))
    Run (1 : Matrix (Reg (width b)) (Reg (width b)) ℂ)
      (reflectionCompile (angleSteps b)) (multiWireState (highWire b) x phi) =
      multiWireState (highWire b) x
        (ApplyGate (qubitEulerRotation (-2*Real.pi*(r:ℝ)/(2:ℝ)^b)) phi) := by
  have h := angle_list_run b (List.finRange b) x phi
  rw [firedAngle_sum] at h
  exact h

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurAngleBitPrep
