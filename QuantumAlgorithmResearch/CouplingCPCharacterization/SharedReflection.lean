import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedPreparation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Native inversion and the actual shared-basis reflection sandwich

The Python inverse reverses native instructions, then lowers anew. This
must not be replaced by reversing the positive T letters of a lowered Z.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped Classical

private theorem literal_selfadjoint {N : ℕ} (code : List FiniteGateCode)
    (hl : finiteWordLegal N code = true) (ha : finiteWordAdjoint code = code) :
    (finiteCodeWordMatrix N code)ᴴ = finiteCodeWordMatrix N code := by
  rw [← finiteWordMatrix_adjoint N code hl, ha]

theorem sharedGate_selfadjoint {N : ℕ} (g : SharedGate N) (hd : (sharedWires g).Nodup) :
    (finiteCodeWordMatrix N (sharedGateCode g))ᴴ = finiteCodeWordMatrix N (sharedGateCode g) := by
  cases g with
  | ch a t => exact literal_selfadjoint _ (sharedGate_legal (.ch a t) hd) rfl
  | base g =>
    cases g with
    | h t => exact literal_selfadjoint _ (sharedGate_legal (.base (.h t)) hd) rfl
    | x t => exact literal_selfadjoint _ (sharedGate_legal (.base (.x t)) hd) rfl
    | cx a t => exact literal_selfadjoint _ (sharedGate_legal (.base (.cx a t)) hd) rfl
    | cz a t => exact literal_selfadjoint _ (sharedGate_legal (.base (.cz a t)) hd) rfl
    | z t => simp only [sharedGateCode, nativeGateCode, zCode_matrix,
        wireGate_conjTranspose, pauliZ_conjTranspose]
    | ccx a b t =>
      simp [sharedWires, nativeWires] at hd
      exact toffoliCode_selfadjoint a b t hd.1.1 hd.1.2 hd.2

/-- Every physical input, including dirty internal work. -/
theorem sharedReverse_matrix {N : ℕ} (word : List (SharedGate N))
    (hd : ∀ g ∈ word, (sharedWires g).Nodup) :
    finiteCodeWordMatrix N (sharedLower word.reverse) =
      (finiteCodeWordMatrix N (sharedLower word))ᴴ := by
  induction word with
  | nil => simp [sharedLower, show finiteCodeWordMatrix N [] = 1 from rfl]
  | cons g word ih =>
    simp only [List.reverse_cons, sharedLower, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, finiteWordMatrix_append, Matrix.conjTranspose_mul]
    rw [sharedGate_selfadjoint g (hd g (by simp))]
    exact congrArg (fun B => finiteCodeWordMatrix N (sharedGateCode g) * B)
      (ih (fun a ha => hd a (by simp [ha])))

theorem sharedReverse_length {N : ℕ} (word : List (SharedGate N)) :
    (sharedLower word.reverse).length = (sharedLower word).length := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    simp only [List.reverse_cons, List.length_append, sharedLower, List.flatMap_append, List.length_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil] at ih ⊢
    omega

def sharedReflectionNative {N : ℕ} (prep : List (SharedGate N)) (flag : Fin N)
    (prepared : List (Fin N)) (ws : List (Fin N)) : List (SharedGate N) :=
  prep.reverse ++ sharedPatternPhaseNative flag prepared 0 ws ++ prep

/-- Head-first inverse(prep);R0;prep means Q R0 Q†. This equality is global:
it assumes no exact cleanup or exact state preparation by the actual Q. -/
theorem sharedReflection_matrix {N : ℕ} (prep : List (SharedGate N)) (flag : Fin N)
    (prepared : List (Fin N)) (ws : List (Fin N))
    (hd : ∀ g ∈ prep, (sharedWires g).Nodup) :
    finiteCodeWordMatrix N (sharedLower (sharedReflectionNative prep flag prepared ws)) =
      finiteCodeWordMatrix N (sharedLower prep) *
        finiteCodeWordMatrix N (sharedLower (sharedPatternPhaseNative flag prepared 0 ws)) *
        (finiteCodeWordMatrix N (sharedLower prep))ᴴ := by
  simp only [sharedReflectionNative, sharedLower_append, finiteWordMatrix_append,
    sharedReverse_matrix prep hd, Matrix.mul_assoc]

theorem sharedReflection_length {N : ℕ} (prep : List (SharedGate N)) (flag : Fin N)
    (prepared : List (Fin N)) (ws : List (Fin N)) (hw : prepared.length-2 ≤ ws.length) :
    (sharedLower (sharedReflectionNative prep flag prepared ws)).length =
      2 * (sharedLower prep).length +
        2 * (2 * prepared.length + mcxCost prepared.length) + 4 := by
  have hn : patternNegative prepared 0 = prepared := by
    simp [patternNegative, List.zipIdx_map_fst]
  simp only [sharedReflectionNative, sharedLower_append, List.length_append,
    sharedReverse_length, sharedPatternPhase_length flag prepared 0 ws hw, hn]
  omega

theorem sharedReflection_legal {N : ℕ} (prep : List (SharedGate N)) (flag : Fin N)
    (prepared : List (Fin N)) (ws : List (Fin N))
    (hd : ∀ g ∈ prep, (sharedWires g).Nodup) (hl : (flag :: (prepared ++ ws)).Nodup)
    (hw : prepared.length-2 ≤ ws.length) :
    finiteWordLegal N (sharedLower (sharedReflectionNative prep flag prepared ws)) = true := by
  have hp := sharedLower_legal prep hd
  have hr := sharedLower_legal prep.reverse (by simpa using hd)
  have hzero := sharedPatternPhase_legal flag prepared 0 ws hl hw
  simpa only [sharedReflectionNative, sharedLower_append, finiteWordLegal,
    List.all_append, Bool.and_eq_true] using And.intro (And.intro hr hzero) hp

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
