import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicNative
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.GateVocabulary.GateVocab

/-! # Actual native gates and their clean-extra coherent controls -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped Classical BigOperators

theorem nativeH_action {N : ℕ} (t : Fin N) (x : Reg N) :
    ApplyGate (finiteCodeWordMatrix N [.h t.val]) (Qatlib.Foundations.PureStateMath.Ket x) =
      ∑ b : Bool, Hadamard b (x t) • Qatlib.Foundations.PureStateMath.Ket (Function.update x t b) := by
  simp only [finite_phase_word_cons, finiteCodeMatrix, dif_pos t.isLt,
    show finiteCodeWordMatrix N [] = 1 from rfl, Matrix.one_mul]
  simpa only [Fintype.sum_bool, add_comm] using applyGate_wireGate_ket N t Hadamard x

theorem nativeX_action {N : ℕ} (t : Fin N) (x : Reg N) :
    ApplyGate (finiteCodeWordMatrix N [.x t.val]) (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket (Function.update x t (!x t)) := by
  simpa [mcxCode] using mcxCode_action t [] [] (by simp) (by simp) x (by simp)

theorem nativeCX_action {N : ℕ} (a t : Fin N) (hat : a ≠ t) (x : Reg N) :
    ApplyGate (finiteCodeWordMatrix N [.cx a.val t.val]) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ x a)) := by
  simpa [mcxCode] using mcxCode_action t [a] [] (by simp [Ne.symm hat]) (by simp) x (by simp)

private theorem toffoli_fiber {N : ℕ} (a b t : Fin N) (hab : a ≠ b) (hat : a ≠ t)
    (hbt : b ≠ t) (x : Reg N) (φ : Qatlib.Foundations.PureStateMath.QState Bool) :
    ApplyGate (finiteCodeWordMatrix N (toffoliCode a.val b.val t.val)) (multiWireState t x φ) =
      multiWireState t x (ApplyGate (if x a && x b then PauliX else 1) φ) := by
  simp only [multiWireState, reflectionApplyGate_add, reflectionApplyGate_smul,
    nativeToffoli_action a b t hab hat hbt, Function.update_self,
    Function.update_of_ne hat, Function.update_of_ne hbt, Function.update_idem]
  cases ha : x a <;> cases hb : x b <;> funext y <;>
    simp [ApplyGate, Matrix.mulVec, dotProduct, PauliX, permMatrix,
      Matrix.one_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  all_goals ring

theorem controlledCZ_action {N : ℕ} (c a t : Fin N)
    (hca : c ≠ a) (hct : c ≠ t) (hat : a ≠ t) (x : Reg N) :
    ApplyGate (finiteCodeWordMatrix N ([.h t.val] ++ toffoliCode c.val a.val t.val ++ [.h t.val]))
      (Qatlib.Foundations.PureStateMath.Ket x) = (if (x c && x a) && x t then (-1 : ℂ) else 1) • Qatlib.Foundations.PureStateMath.Ket x := by
  have hh : finiteCodeWordMatrix N [.h t.val] = wireGate N t Hadamard := by
    simp [finite_phase_word_cons, finiteCodeMatrix, t.isLt,
      show finiteCodeWordMatrix N [] = 1 from rfl]
  rw [finiteWordMatrix_append, finiteWordMatrix_append, hh, ← multiWireState_ket t x]
  simp only [applyGate_mul, multiWireState_single, toffoli_fiber c a t hca hct hat]
  rw [← applyGate_mul, ← applyGate_mul]
  cases h : x c && x a
  · simp [hadamard_mul_self, applyGate_one]
  · simp only [if_true, Qatlib.Concepts.GateVocabulary.GateVocab.hadamard_x_conjugation]
    have hz : ApplyGate PauliZ (Qatlib.Foundations.PureStateMath.Ket (x t)) = (if x t then (-1 : ℂ) else 1) • Qatlib.Foundations.PureStateMath.Ket (x t) := by
      funext j
      cases ht : x t <;> cases j <;>
        simp [ApplyGate, PauliZ, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket, Matrix.diagonal_apply]
    rw [hz, multiWireState_smul, multiWireState_ket]
    simp

/-- Each actual controlled recipe agrees on complete complex amplitudes.
No body work is clean here; only the distinct extra bit is initialized zero. -/
theorem nativeControlledGate_action {N : ℕ} (c extra : Fin N) (g : NativeGate N)
    (hd : (c :: extra :: nativeWires g).Nodup) (x : Reg N) (he : x extra = false) :
    ApplyGate (finiteCodeWordMatrix N (nativeControlledGate c extra g)) (Qatlib.Foundations.PureStateMath.Ket x) =
      if x c then ApplyGate (finiteCodeWordMatrix N (nativeGateCode g)) (Qatlib.Foundations.PureStateMath.Ket x) else Qatlib.Foundations.PureStateMath.Ket x := by
  cases g with
  | h t =>
    simp [nativeWires] at hd
    rcases hd with ⟨⟨_,hct⟩,_⟩
    have h := controlledHCode_run N c t hct x
    rw [finite_phase_word_run] at h
    simpa only [nativeControlledGate, nativeGateCode, nativeH_action] using h
  | x t =>
    simp [nativeWires] at hd
    rcases hd with ⟨⟨_,hct⟩,_⟩
    simp only [nativeControlledGate, nativeGateCode, nativeCX_action c t hct, nativeX_action]
    cases x c <;> simp [Function.update_eq_self]
  | z t =>
    simp [nativeWires] at hd
    rcases hd with ⟨⟨_,hct⟩,_⟩
    simp only [nativeControlledGate, nativeGateCode, czCode_action c t hct, zCode_action]
    cases x c <;> simp
  | cx a t =>
    simp [nativeWires] at hd
    rcases hd with ⟨⟨_,hca,hct⟩,_,hat⟩
    simp only [nativeControlledGate, nativeGateCode, nativeToffoli_action c a t hca hct hat,
      nativeCX_action a t hat]
    cases x c <;> simp [Function.update_eq_self]
  | cz a t =>
    simp [nativeWires] at hd
    rcases hd with ⟨⟨_,hca,hct⟩,_,hat⟩
    simp only [nativeControlledGate, nativeGateCode, controlledCZ_action c a t hca hct hat,
      czCode_action a t hat]
    cases x c <;> simp
  | ccx a b t =>
    have hbase := hd.of_cons.of_cons
    simp [nativeWires] at hbase
    rcases hbase with ⟨⟨hab,hat⟩,hbt⟩
    simp only [nativeControlledGate, nativeGateCode, nativeToffoli_action a b t hab hat hbt,
      controlledCCXCode_action c extra a b t hd x he]
    cases x c <;> simp [Function.update_eq_self]

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
