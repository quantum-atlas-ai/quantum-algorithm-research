import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicNativeResources
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # The actual shared-basis native alphabet

`shared_basis_compiler.control_native` adds CH to the reverse-row alphabet.
Its outer control computes an AND in the clean extra bit, applies CH and
uncomputes. Inversion remains native, before the positive literal lowering.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped Classical BigOperators

inductive SharedGate (N : ℕ) where
  | base (gate : NativeGate N)
  | ch (c t : Fin N)
  deriving DecidableEq, Repr

def sharedWires {N : ℕ} : SharedGate N → List (Fin N)
  | .base g => nativeWires g
  | .ch c t => [c,t]

def sharedGateCode {N : ℕ} : SharedGate N → List FiniteGateCode
  | .base g => nativeGateCode g
  | .ch c t => controlledHCode c.val t.val

def sharedLower {N : ℕ} (word : List (SharedGate N)) : List FiniteGateCode :=
  word.flatMap sharedGateCode

/-- This is the native list returned by the Python `control_native`, including
its CH special case; neither CH nor CCX is treated as a free physical gate. -/
def sharedControlledNative {N : ℕ} (c extra : Fin N) : SharedGate N → List (SharedGate N)
  | .base (.h t) => [.ch c t]
  | .base (.x t) => [.base (.cx c t)]
  | .base (.z t) => [.base (.cz c t)]
  | .base (.cx a t) => [.base (.ccx c a t)]
  | .base (.cz a t) => [.base (.h t), .base (.ccx c a t), .base (.h t)]
  | .base (.ccx a b t) =>
      [.base (.ccx c a extra), .base (.ccx extra b t), .base (.ccx c a extra)]
  | .ch a t => [.base (.ccx c a extra), .ch extra t, .base (.ccx c a extra)]

def sharedControl {N : ℕ} (c extra : Fin N) (word : List (SharedGate N)) :
    List (SharedGate N) := word.flatMap (sharedControlledNative c extra)

@[simp] theorem sharedLower_append {N : ℕ} (u v : List (SharedGate N)) :
    sharedLower (u ++ v) = sharedLower u ++ sharedLower v := List.flatMap_append

@[simp] theorem sharedLower_base {N : ℕ} (word : List (NativeGate N)) :
    sharedLower (word.map SharedGate.base) = nativeLower word := by
  simp [sharedLower, nativeLower, List.flatMap_map, sharedGateCode]

theorem sharedControlledNative_base {N : ℕ} (c extra : Fin N) (g : NativeGate N) :
    sharedLower (sharedControlledNative c extra (.base g)) = nativeControlledGate c extra g := by
  cases g <;> simp [sharedControlledNative, sharedLower, sharedGateCode,
    nativeGateCode, nativeControlledGate, controlledCCXCode, List.append_assoc]

theorem sharedCH_action {N : ℕ} (a t : Fin N) (hat : a ≠ t) (x : Reg N) :
    ApplyGate (finiteCodeWordMatrix N (controlledHCode a.val t.val)) (Qatlib.Foundations.PureStateMath.Ket x) =
      if x a then ∑ b : Bool, Hadamard b (x t) • Qatlib.Foundations.PureStateMath.Ket (Function.update x t b) else Qatlib.Foundations.PureStateMath.Ket x := by
  rw [← finite_phase_word_run]
  exact controlledHCode_run N a t hat x

/-- Complete complex amplitudes, both target columns and arbitrary spectators.
The extra-zero hypothesis is necessary; the body may otherwise be dirty. -/
theorem sharedControlledCH_action {N : ℕ} (c extra a t : Fin N)
    (hd : [c,extra,a,t].Nodup) (x : Reg N) (he : x extra = false) :
    ApplyGate (finiteCodeWordMatrix N (sharedLower (sharedControlledNative c extra (.ch a t))))
      (Qatlib.Foundations.PureStateMath.Ket x) =
      if x c then ApplyGate (finiteCodeWordMatrix N (controlledHCode a.val t.val)) (Qatlib.Foundations.PureStateMath.Ket x)
      else Qatlib.Foundations.PureStateMath.Ket x := by
  simp at hd
  rcases hd with ⟨⟨hce,hca,hct⟩,⟨hea,het⟩,hat⟩
  have hzero : Function.update x extra false = x := by
    rw [← he, Function.update_eq_self]
  have restore (b : Bool) :
      Function.update (Function.update (Function.update x extra (x c && x a)) t b)
        extra false = Function.update x t b := by
    ext w
    by_cases hwe : w = extra
    · subst w; simp [Function.update_of_ne het, he]
    · by_cases hwt : w = t
      · subst w; simp [Function.update_of_ne (Ne.symm het)]
      · simp [Function.update, hwe, hwt]
  simp only [sharedControlledNative, sharedLower, List.flatMap_cons, List.flatMap_nil,
    sharedGateCode, nativeGateCode, List.append_nil, finiteWordMatrix_append, applyGate_mul,
    nativeToffoli_action c a extra hca hce (Ne.symm hea), he, Bool.false_xor,
    sharedCH_action extra t het, Function.update_self]
  rw [sharedCH_action a t hat]
  cases hc : x c <;> cases ha : x a <;>
    simp only [hc, ha, Bool.false_and, Bool.true_and] at restore ⊢
  all_goals simp [reflectionApplyGate_add, reflectionApplyGate_smul,
    nativeToffoli_action c a extra hca hce (Ne.symm hea),
    Function.update_of_ne hce, Function.update_of_ne (Ne.symm hea),
    Function.update_of_ne hct, Function.update_of_ne hat,
    Function.update_of_ne (Ne.symm het), Function.update_of_ne het, hzero, hc, ha, restore]

theorem sharedGate_preservesBit {N : ℕ} (g : SharedGate N) (hd : (sharedWires g).Nodup)
    (w : Fin N) (hw : w ∉ sharedWires g) :
    PreservesBit w (finiteCodeWordMatrix N (sharedGateCode g)) := by
  cases g with
  | base g => exact nativeGate_preservesBit g hd w hw
  | ch a t =>
    have hat : a ≠ t := by simpa [sharedWires] using hd
    have hwt : w ≠ t := fun h => hw (by simp [sharedWires, h])
    intro x y hxy
    rw [← native_matrix_ket_entry (finiteCodeWordMatrix N (sharedGateCode (.ch a t))) x y]
    simp only [sharedGateCode, sharedCH_action a t hat]
    have hk : Qatlib.Foundations.PureStateMath.Ket x y = 0 := by
      have hne : y ≠ x := fun he => hxy (congrFun he w)
      simp [Qatlib.Foundations.PureStateMath.Ket, hne]
    have hu (b : Bool) : Qatlib.Foundations.PureStateMath.Ket (Function.update x t b) y = 0 := by
      have hne : y ≠ Function.update x t b := fun he =>
        hxy (by simpa [Function.update_of_ne hwt] using congrFun he w)
      simp [Qatlib.Foundations.PureStateMath.Ket, hne]
    split <;> simp [Finset.sum_apply, hu, hk]

theorem sharedControlledGate_columns {N : ℕ} (c extra : Fin N) (g : SharedGate N)
    (hd : (c :: extra :: sharedWires g).Nodup) :
    ControlledOnClean c extra (finiteCodeWordMatrix N (sharedGateCode g))
      (finiteCodeWordMatrix N (sharedLower (sharedControlledNative c extra g))) := by
  cases g with
  | base g =>
    rw [sharedControlledNative_base]
    exact nativeControlledGate_columns c extra g hd
  | ch a t =>
    intro x y he
    have h := congrFun (sharedControlledCH_action c extra a t hd x he) y
    cases hc : x c <;> simpa [hc, sharedGateCode, Qatlib.Foundations.PureStateMath.Ket, Matrix.one_apply] using h

def SharedAdmissible {N : ℕ} (c extra : Fin N) (word : List (SharedGate N)) : Prop :=
  ∀ g ∈ word, (c :: extra :: sharedWires g).Nodup

/-- Exact coherent control of the actual extended native word. All output
rows are retained; there is no body-state or cleanup correctness premise. -/
theorem sharedControl_columns {N : ℕ} (c extra : Fin N) (word : List (SharedGate N))
    (hd : SharedAdmissible c extra word) :
    ControlledOnClean c extra (finiteCodeWordMatrix N (sharedLower word))
      (finiteCodeWordMatrix N (sharedLower (sharedControl c extra word))) := by
  induction word with
  | nil => intro x y _; cases x c <;> rfl
  | cons g word ih =>
    have hg := hd g (by simp)
    have hr : SharedAdmissible c extra word := fun a ha => hd a (by simp [ha])
    have hc : c ∉ sharedWires g := fun h =>
      hg.notMem (List.mem_cons_of_mem extra h)
    have he : extra ∉ sharedWires g := hg.of_cons.notMem
    simpa only [sharedLower, sharedControl, List.flatMap_cons, List.flatMap_append,
      finiteWordMatrix_append] using controlledOnClean_mul c extra _ _ _ _
        (sharedGate_preservesBit g hg.of_cons.of_cons c hc)
        (sharedGate_preservesBit g hg.of_cons.of_cons extra he)
        (sharedControlledGate_columns c extra g hg) (ih hr)

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
