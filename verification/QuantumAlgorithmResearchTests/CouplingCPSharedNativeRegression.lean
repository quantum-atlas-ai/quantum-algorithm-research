import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedReflection
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Strict consumers of the actual extended native alphabet and sign words. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPSharedNative
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped Classical

example {N : ℕ} (c extra a t : Fin N) (hd : [c,extra,a,t].Nodup)
    (x : Reg N) (he : x extra = false) :
    ApplyGate (finiteCodeWordMatrix N
      (toffoliCode c.val a.val extra.val ++ controlledHCode extra.val t.val ++
        toffoliCode c.val a.val extra.val)) (Qatlib.Foundations.PureStateMath.Ket x) =
      if x c then ApplyGate (finiteCodeWordMatrix N (controlledHCode a.val t.val)) (Qatlib.Foundations.PureStateMath.Ket x)
      else Qatlib.Foundations.PureStateMath.Ket x := sharedControlledCH_action c extra a t hd x he

example {N : ℕ} (c extra : Fin N) (word : List (SharedGate N))
    (hd : ∀ g ∈ word, (c :: extra :: sharedWires g).Nodup) :
    finiteWordLegal N (sharedLower (sharedControl c extra word)) = true ∧
    finiteCodeWordMatrix N (sharedLower (sharedControl c extra word)) ∈
      Matrix.unitaryGroup (Reg N) ℂ ∧
    QueryCount (finiteCodeCircuit N (sharedLower (sharedControl c extra word))) = 0 ∧
    GateCount (finiteCodeCircuit N (sharedLower (sharedControl c extra word))) =
      (word.map sharedControlCost).sum ∧
    (word.map sharedControlCost).sum ≤ 17 * (sharedLower word).length ∧
    (∀ x y : Reg N, x extra = false →
      finiteCodeWordMatrix N (sharedLower (sharedControl c extra word)) y x =
        if x c then finiteCodeWordMatrix N (sharedLower word) y x else
          (1 : Matrix (Reg N) (Reg N) ℂ) y x) := sharedControl_endpoint c extra word hd

example {N : ℕ} (word : List (SharedGate N))
    (hd : ∀ g ∈ word, (sharedWires g).Nodup) :
    finiteCodeWordMatrix N (sharedLower word.reverse) =
      (finiteCodeWordMatrix N (sharedLower word))ᴴ := sharedReverse_matrix word hd

example {N : ℕ} (t : Fin N) :
    finiteCodeWordMatrix N (zCode t ++ [.h t.val]) =
      wireGate N t (realRotation (Real.sqrt (1/2 : ℝ)) (Real.sqrt (1/2 : ℝ))) :=
  sharedHalf_matrix t

example {N : ℕ} (flag : Fin N) (cs : List (Fin N)) (value : ℕ) (ws : List (Fin N))
    (hd : (flag :: (cs ++ ws)).Nodup) (hw : cs.length-2 ≤ ws.length)
    (x : Reg N) (hf : x flag = false) (hxw : ∀ w ∈ ws, x w = false) :
    ApplyGate (finiteCodeWordMatrix N
      (patternCode flag cs value ws ++ zCode flag ++ patternCode flag cs value ws)) (Qatlib.Foundations.PureStateMath.Ket x) =
      (if cs.zipIdx.all (fun p => x p.1 == value.testBit p.2) then (-1 : ℂ) else 1) • Qatlib.Foundations.PureStateMath.Ket x :=
by
  simpa only [sharedPatternPhase_lower, patternMatches] using
    sharedPatternPhase_action flag cs value ws hd hw x hf hxw

-- Exact empty-prefix Z;H and nonempty-prefix CZ;CH fees.
example : sharedLower (sharedHalfNative (0 : Fin 17)) = [.t 0,.t 0,.t 0,.t 0,.h 0] := rfl
example : (sharedLower (sharedControl (4 : Fin 17) 5 (sharedHalfNative 0))).length = 20 :=
  sharedHalf_control_length 4 5 0
example : (sharedLower (sharedControlledNative (15 : Fin 17) 16 (.ch 4 0))).length = 47 :=
  sharedControlledNative_length 15 16 (.ch 4 0)

-- The actual r=1,b=2,[1,-1] preparation: direct Z;H, then the j=1 sign test.
-- Both system amplitudes and every physical output are kept.
example (x : Reg 17) (ht : x 0 = false) (hf : x 4 = false)
    (hw : ∀ w ∈ ([6,7] : List (Fin 17)), x w = false) :
    ApplyGate (finiteCodeWordMatrix 17 (sharedLower
      (sharedHalfNative (0 : Fin 17) ++ sharedPatternPhaseNative (4 : Fin 17) [0] 1 [6,7]))) (Qatlib.Foundations.PureStateMath.Ket x) =
      ((Real.sqrt 2 : ℂ)⁻¹) • Qatlib.Foundations.PureStateMath.Ket x -
        ((Real.sqrt 2 : ℂ)⁻¹) • Qatlib.Foundations.PureStateMath.Ket (Function.update x 0 true) := by
  have hd : ((4 : Fin 17) :: [0] ++ [6,7]).Nodup := by decide +kernel
  have hfalse : Function.update x (0 : Fin 17) false = x := by rw [← ht, Function.update_eq_self]
  have hphase (b : Bool) := sharedPatternPhase_action (4 : Fin 17) [0] 1 [6,7] hd
    (by decide) (Function.update x 0 b)
    (by simpa using hf)
    (by intro w wh; simp only [List.mem_cons, List.not_mem_nil, or_false] at wh
        rcases wh with rfl | rfl <;> simpa using hw _ (by simp))
  simp only [patternMatches, List.zipIdx_cons, List.zipIdx_nil, List.all_cons,
    List.all_nil, Bool.and_true, Function.update_self] at hphase
  rw [sharedLower_append, finiteWordMatrix_append, applyGate_mul, sharedHalf_lower,
    finiteWordMatrix_append, applyGate_mul, zCode_action, ht]
  simp only [Bool.false_eq_true, ↓reduceIte, one_smul, nativeH_action, Fintype.sum_bool,
    reflectionApplyGate_add, reflectionApplyGate_smul, hphase, ht, Hadamard, Matrix.of_apply]
  simp [hfalse, sub_eq_add_neg, add_comm]

example {N : ℕ} (prep : List (SharedGate N)) (flag : Fin N) (prepared ws : List (Fin N))
    (hd : ∀ g ∈ prep, (sharedWires g).Nodup) :
    finiteCodeWordMatrix N (sharedLower (sharedReflectionNative prep flag prepared ws)) =
      finiteCodeWordMatrix N (sharedLower prep) *
        finiteCodeWordMatrix N (sharedLower (sharedPatternPhaseNative flag prepared 0 ws)) *
        (finiteCodeWordMatrix N (sharedLower prep))ᴴ := sharedReflection_matrix prep flag prepared ws hd

-- Nonempty all-prepared test is the same phase theorem, not an assumed Q cleanup.
example (x : Reg 7) (hf : x 4 = false) (hw : ∀ w ∈ ([5,6] : List (Fin 7)), x w = false) :
    ApplyGate (finiteCodeWordMatrix 7
      (sharedLower (sharedPatternPhaseNative (4 : Fin 7) [0,1,2,3] 0 [5,6]))) (Qatlib.Foundations.PureStateMath.Ket x) =
      (if patternMatches [0,1,2,3] 0 x then (-1 : ℂ) else 1) • Qatlib.Foundations.PureStateMath.Ket x := by
  exact sharedPatternPhase_action 4 [0,1,2,3] 0 [5,6] (by decide +kernel) (by decide) x hf hw


-- Same actual signed preparation and its complete all-prepared reflection bill.
example : (sharedLower (sharedHalfNative (0 : Fin 17) ++
    sharedPatternPhaseNative 4 [0] 1 [6,7])).length = 11 := by decide +kernel
example : (sharedLower (sharedReflectionNative
    (sharedHalfNative (0 : Fin 17) ++ sharedPatternPhaseNative 4 [0] 1 [6,7])
    8 [0,1,2,3,4,5,6,7] [9,10,11,12,13,14])).length = 448 := by decide +kernel

end Tests.CouplingCPSharedNative
