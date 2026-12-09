import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedIdeal
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Actual signed-coordinate suffix on the clean ideal physical states

The suffix is evaluated on ideal states only. No diagonal action on dirty
failure outputs of the preceding approximate preparation is assumed.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 3000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord Matrix
open scoped Classical

private theorem pairs_action (pairs : List (ℚ × ℕ)) (s r q outer value : ℕ)
    (hv : value < 2^r) (hp : ∀ a ∈ pairs, a.2 < 2^r) :
    ApplyGate (finiteCodeWordMatrix (sharedWidth s r q) (sharedLower
      (pairs.flatMap (fun a => if a.1 < 0 then
        sharedPatternPhaseNative (sharedPrefix s r q) (sharedSystem s r q) a.2 (sharedWork s r q)
        else [])))) (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer value)) =
      (pairs.map (fun a => if a.1 < 0 ∧ value = a.2 then (-1 : ℂ) else 1)).prod •
        Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer value) := by
  have hw : (sharedSystem s r q).length-2 ≤ (sharedWork s r q).length := by
    simp only [sharedSystem_length, sharedWork_length]
    have h := Nat.le_max_right q r
    omega
  induction pairs with
  | nil => simp [sharedLower, finiteCodeWordMatrix]
  | cons a pairs ih =>
    simp only [List.flatMap_cons, sharedLower_append, finiteWordMatrix_append, applyGate_mul,
      List.map_cons, List.prod_cons]
    have ht := ih (fun b hb => hp b (by simp [hb]))
    by_cases ha : a.1 < 0
    · simp only [if_pos ha]
      rw [sharedPatternPhase_action _ _ _ _ (shared_test_nodup s r q) hw _
        (sharedRegister_prefix s r q outer value) (sharedRegister_work s r q outer value),
        sharedSystem_matches s r q outer value a.2 hv (hp a (by simp)),
        reflectionApplyGate_smul, ht]
      simp [ha, smul_smul]
    · have hn : sharedLower ([] : List (SharedGate (sharedWidth s r q))) = [] := rfl
      simp only [if_neg ha, hn]
      change ApplyGate _ (ApplyGate (1 : Matrix _ _ ℂ) _) = _
      rw [applyGate_one, ht]
      simp [ha]

private theorem sign_product (v : List ℚ) (value : ℕ) :
    (v.zipIdx.map (fun a => if a.1 < 0 ∧ value = a.2 then (-1 : ℂ) else 1)).prod =
      if v[value]?.getD 0 < 0 then -1 else 1 := by
  by_cases hv : value < v.length
  · let a : ℚ × ℕ := (v[value],value)
    have hm : a ∈ v.zipIdx := by
      exact List.mem_iff_getElem.mpr ⟨value, by simpa using hv, by simp [List.getElem_zipIdx, a]⟩
    have hd : v.zipIdx.Nodup := by
      apply List.nodup_iff_injective_get.mpr
      intro i j he
      apply Fin.ext
      have hs := congrArg Prod.snd he
      simpa using hs
    rw [List.prod_map_eq_pow_single a _ (by
      intro b hne hb
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hb
      simp only [List.getElem_zipIdx] at he
      subst b
      have hindex : value ≠ i := by
        intro h
        subst i
        exact hne (by simp [a])
      simp [hindex])]
    have hcount := @List.count_eq_one_of_mem (ℚ × ℕ) (instBEqOfDecidableEq) (by infer_instance) a v.zipIdx hd hm
    simp only [hcount, pow_one]
    simp [a, List.getElem?_eq_getElem hv]
  · have hn : v[value]? = none := List.getElem?_eq_none (by omega)
    rw [List.prod_eq_one]
    · simp [hn]
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ha
      simp only [List.getElem_zipIdx] at he
      subst a
      have hne : value ≠ i := by simp only [List.length_zipIdx] at hi; omega
      simp [hne]

theorem sharedSigns_action (v : List ℚ) (s r q outer value : ℕ)
    (hs : v.length ≤ 2^r) (hv : value < 2^r) :
    ApplyGate (finiteCodeWordMatrix (sharedWidth s r q) (sharedLower
      (sharedSignsNative v (sharedSystem s r q) (sharedPrefix s r q) (sharedWork s r q))))
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer value)) =
      (if v[value]?.getD 0 < 0 then (-1 : ℂ) else 1) • Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer value) := by
  rw [sharedSignsNative, pairs_action _ _ _ _ _ _ hv (by
    intro a ha
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ha
    simp only [List.length_zipIdx] at hi
    simp only [List.getElem_zipIdx] at he
    subst a
    simpa using hi.trans_le hs), sign_product]

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
