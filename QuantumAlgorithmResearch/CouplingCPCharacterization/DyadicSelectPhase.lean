import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicThreshold
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Literal phase-sensitive branches of the dyadic SELECT

The four choices are I,-I,J,-J with J=XZ. Z is four actual T letters,
CZ is H/CX/H, and controlled J is CZ THEN CX. The signs below are full
amplitudes on both target basis states, not only Boolean updates.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord

def zCode {N : ℕ} (t : Fin N) : List FiniteGateCode := List.replicate 4 (.t t.val)
def czCode {N : ℕ} (c t : Fin N) : List FiniteGateCode := [.h t.val, .cx c.val t.val, .h t.val]

private theorem t_four : tGate ^ 4 = PauliZ := by
  have he : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) ^ 4 = -1 := by
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_pi_mul_I using 1
    push_cast
    ring
  unfold tGate Rz PauliZ
  rw [Matrix.diagonal_pow]
  congr 1
  funext b
  cases b
  · simp
  · simpa using he

theorem zCode_matrix {N : ℕ} (t : Fin N) :
    finiteCodeWordMatrix N (zCode t) = wireGate N t PauliZ := by
  simp only [zCode, List.replicate_succ, List.replicate_zero, finite_phase_word_cons,
    finiteCodeMatrix, dif_pos t.isLt, show finiteCodeWordMatrix N [] = 1 from rfl, Matrix.one_mul]
  rw [wireGate_mul, wireGate_mul, wireGate_mul]
  simpa only [pow_succ, pow_zero, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc] using
    congrArg (wireGate N t) t_four

private theorem z_ket (b : Bool) :
    ApplyGate PauliZ (Qatlib.Foundations.PureStateMath.Ket b) = (if b then (-1 : ℂ) else 1) • Qatlib.Foundations.PureStateMath.Ket b := by
  ext v
  cases b <;> cases v <;> simp [ApplyGate, Matrix.mulVec, dotProduct, PauliZ, Qatlib.Foundations.PureStateMath.Ket]

theorem zCode_action {N : ℕ} (t : Fin N) (x : Reg N) :
    ApplyGate (finiteCodeWordMatrix N (zCode t)) (Qatlib.Foundations.PureStateMath.Ket x) =
      (if x t then (-1 : ℂ) else 1) • Qatlib.Foundations.PureStateMath.Ket x := by
  rw [zCode_matrix, ← multiWireState_ket t x, multiWireState_single, z_ket,
    multiWireState_smul, multiWireState_ket]

private theorem h_x_h : Hadamard * PauliX * Hadamard = PauliZ := by
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, Hadamard, PauliX, PauliZ, permMatrix] <;>
    ring_nf
  all_goals rw [inv_pow, sqrt2_sq]; norm_num

theorem czCode_action {N : ℕ} (c t : Fin N) (hct : c ≠ t) (x : Reg N) :
    ApplyGate (finiteCodeWordMatrix N (czCode c t)) (Qatlib.Foundations.PureStateMath.Ket x) =
      (if x c && x t then (-1 : ℂ) else 1) • Qatlib.Foundations.PureStateMath.Ket x := by
  have hctv : c.val ≠ t.val := fun h => hct (Fin.ext h)
  have hm : finiteCodeWordMatrix N (czCode c t) =
      wireGate N t Hadamard * cnotGate N c t * wireGate N t Hadamard := by
    simp [czCode, finite_phase_word_cons, finiteCodeMatrix, c.isLt, t.isLt, hctv,
      show finiteCodeWordMatrix N [] = 1 from rfl, Matrix.mul_assoc]
  rw [hm, ← multiWireState_ket t x]
  simp only [applyGate_mul, multiWireState_single, multiWireState_cnot c t hct]
  rw [← applyGate_mul, ← applyGate_mul]
  cases hc : x c
  · simp [hadamard_mul_self, applyGate_one]
  · simp only [if_true, h_x_h, z_ket, multiWireState_smul, multiWireState_ket, Bool.true_and]

def phaseCode {N : ℕ} (c t : Fin N) (kind : Fin 4) : List FiniteGateCode :=
  match kind.val with
  | 0 => []
  | 1 => zCode c
  | 2 => czCode c t ++ [.cx c.val t.val]
  | _ => czCode c t ++ [.cx c.val t.val] ++ zCode c

def phaseSign (kind : Fin 4) (flag target : Bool) : ℂ :=
  if flag then match kind.val with
    | 1 => -1
    | 2 => if target then -1 else 1
    | 3 => if target then 1 else -1
    | _ => 1
  else 1

/-- The ACTUAL controlled I, -I, J and -J word, including the relative target sign. -/
theorem phaseCode_action {N : ℕ} (c t : Fin N) (hct : c ≠ t)
    (kind : Fin 4) (x : Reg N) :
    ApplyGate (finiteCodeWordMatrix N (phaseCode c t kind)) (Qatlib.Foundations.PureStateMath.Ket x) =
      phaseSign kind (x c) (x t) •
        Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ (decide (2 ≤ kind.val) && x c))) := by
  have hcx := mcxCode_action t [c] [] (by simp [Ne.symm hct]) (by simp) x (by simp)
  simp only [mcxCode, List.all_cons, List.all_nil, Bool.and_true] at hcx
  fin_cases kind
  · simp [phaseCode, phaseSign, finiteCodeWordMatrix, applyGate_one]
  · simp [phaseCode, phaseSign, zCode_action]
  · simp only [phaseCode, finiteWordMatrix_append, applyGate_mul, czCode_action c t hct,
      reflectionApplyGate_smul, hcx]
    cases x c <;> cases x t <;> simp [phaseSign]
  · simp only [phaseCode, finiteWordMatrix_append, applyGate_mul, czCode_action c t hct,
      reflectionApplyGate_smul, hcx, zCode_action, Function.update_of_ne hct]
    cases x c <;> cases x t <;> simp [phaseSign]

theorem phaseCode_legal {N : ℕ} (c t : Fin N) (hct : c ≠ t) (kind : Fin 4) :
    finiteWordLegal N (phaseCode c t kind) = true := by
  have hctv : c.val ≠ t.val := fun h => hct (Fin.ext h)
  fin_cases kind <;>
    simp [phaseCode, zCode, czCode, finiteWordLegal, finiteCodeLegal, c.isLt, t.isLt, hctv]

def phaseCost (kind : Fin 4) : ℕ := match kind.val with
  | 0 => 0
  | 1 | 2 => 4
  | _ => 8

theorem phaseCode_length {N : ℕ} (c t : Fin N) (kind : Fin 4) :
    (phaseCode c t kind).length = phaseCost kind := by
  fin_cases kind <;> rfl

/-- The emitted global minus has four native instructions and ten literal letters. -/
def minusCode {N : ℕ} (t : Fin N) : List FiniteGateCode :=
  [.x t.val] ++ zCode t ++ [.x t.val] ++ zCode t

private theorem xCode_action {N : ℕ} (t : Fin N) (x : Reg N) :
    ApplyGate (finiteCodeWordMatrix N [.x t.val]) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (!x t)) := by
  simpa [mcxCode] using mcxCode_action t [] [] (by simp) (by simp) x (by simp)

theorem minusCode_action {N : ℕ} (t : Fin N) (x : Reg N) :
    ApplyGate (finiteCodeWordMatrix N (minusCode t)) (Qatlib.Foundations.PureStateMath.Ket x) = (-1 : ℂ) • Qatlib.Foundations.PureStateMath.Ket x := by
  simp only [minusCode, finiteWordMatrix_append, applyGate_mul, xCode_action, zCode_action,
    reflectionApplyGate_smul, Function.update_self, Function.update_idem, Bool.not_not,
    Function.update_eq_self]
  cases x t <;> simp

theorem minusCode_length {N : ℕ} (t : Fin N) : (minusCode t).length = 10 := rfl

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
