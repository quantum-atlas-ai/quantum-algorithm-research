import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicRationalRotation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Native instructions before their actual positive literal lowerings

Coherent control is performed here, before lowering Z and CCX. It never
introduces a controlled-T primitive. The extra bit in controlled CCX is paid
and must initially be zero.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped Classical

inductive NativeGate (N : ℕ) where
  | h (t : Fin N)
  | x (t : Fin N)
  | z (t : Fin N)
  | cx (c t : Fin N)
  | cz (c t : Fin N)
  | ccx (a b t : Fin N)
  deriving DecidableEq, Repr

def nativeWires {N : ℕ} : NativeGate N → List (Fin N)
  | .h t | .x t | .z t => [t]
  | .cx c t | .cz c t => [c,t]
  | .ccx a b t => [a,b,t]

def nativeGateCode {N : ℕ} : NativeGate N → List FiniteGateCode
  | .h t => [.h t.val]
  | .x t => [.x t.val]
  | .z t => zCode t
  | .cx c t => [.cx c.val t.val]
  | .cz c t => czCode c t
  | .ccx a b t => toffoliCode a.val b.val t.val

def nativeLower {N : ℕ} (word : List (NativeGate N)) : List FiniteGateCode :=
  word.flatMap nativeGateCode

@[simp] theorem nativeLower_nil {N : ℕ} : nativeLower ([] : List (NativeGate N)) = [] := rfl

@[simp] theorem nativeLower_cons {N : ℕ} (g : NativeGate N) (word : List (NativeGate N)) :
    nativeLower (g :: word) = nativeGateCode g ++ nativeLower word := List.flatMap_cons

@[simp] theorem nativeLower_append {N : ℕ} (u v : List (NativeGate N)) :
    nativeLower (u ++ v) = nativeLower u ++ nativeLower v := List.flatMap_append

def controlledCCXCode {N : ℕ} (c extra a b t : Fin N) : List FiniteGateCode :=
  toffoliCode c.val a.val extra.val ++ toffoliCode extra.val b.val t.val ++
    toffoliCode c.val a.val extra.val

def nativeControlledGate {N : ℕ} (c extra : Fin N) : NativeGate N → List FiniteGateCode
  | .h t => controlledHCode c.val t.val
  | .x t => [.cx c.val t.val]
  | .z t => czCode c t
  | .cx a t => toffoliCode c.val a.val t.val
  | .cz a t => [.h t.val] ++ toffoliCode c.val a.val t.val ++ [.h t.val]
  | .ccx a b t => controlledCCXCode c extra a b t

def nativeControl {N : ℕ} (c extra : Fin N) (word : List (NativeGate N)) : List FiniteGateCode :=
  word.flatMap (nativeControlledGate c extra)

@[simp] theorem nativeControl_append {N : ℕ} (c extra : Fin N) (u v : List (NativeGate N)) :
    nativeControl c extra (u ++ v) = nativeControl c extra u ++ nativeControl c extra v :=
  List.flatMap_append

theorem nativeToffoli_action {N : ℕ} (a b t : Fin N)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (x : Reg N) :
    ApplyGate (finiteCodeWordMatrix N (toffoliCode a.val b.val t.val)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ (x a && x b))) := by
  rw [← finite_phase_word_run]
  exact toffoliCode_run N a b t hab hat hbt x

/-- Actual three-Toffoli control, on every body input. The clean extra input
is essential; all data bits and the control remain in the physical register. -/
theorem controlledCCXCode_action {N : ℕ} (c extra a b t : Fin N)
    (hd : [c,extra,a,b,t].Nodup) (x : Reg N) (he : x extra = false) :
    ApplyGate (finiteCodeWordMatrix N (controlledCCXCode c extra a b t)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ ((x c && x a) && x b))) := by
  simp at hd
  rcases hd with ⟨⟨hce,hca,hcb,hct⟩,⟨hea,heb,het⟩,⟨hab,hat⟩,hbt⟩
  rw [controlledCCXCode, finiteWordMatrix_append, finiteWordMatrix_append,
    applyGate_mul, applyGate_mul,
    nativeToffoli_action c a extra hca hce (Ne.symm hea),
    nativeToffoli_action extra b t heb het hbt,
    nativeToffoli_action c a extra hca hce (Ne.symm hea)]
  congr 1
  ext w
  by_cases hwt : w = t
  · subst w
    simp_all [Function.update, Ne.symm heb, Ne.symm het]
  · by_cases hwe : w = extra
    · subst w
      simp_all [Function.update, Ne.symm hea]
    · simp [Function.update, hwt, hwe]

def nativeControlCost {N : ℕ} : NativeGate N → ℕ
  | .h _ => 17
  | .x _ => 1
  | .z _ => 3
  | .cx _ _ => 15
  | .cz _ _ => 17
  | .ccx _ _ _ => 45

theorem nativeControlledGate_length {N : ℕ} (c extra : Fin N) (g : NativeGate N) :
    (nativeControlledGate c extra g).length = nativeControlCost g := by
  cases g <;> simp [nativeControlledGate, nativeControlCost, controlledCCXCode,
    controlledHCode_length, toffoliCode_length, czCode]

theorem nativeControl_length {N : ℕ} (c extra : Fin N) (word : List (NativeGate N)) :
    (nativeControl c extra word).length = (word.map nativeControlCost).sum := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    simpa only [nativeControl, List.flatMap_cons, List.length_append,
      nativeControlledGate_length, List.map_cons, List.sum_cons] using congrArg
        (fun k => nativeControlCost g + k) ih

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
