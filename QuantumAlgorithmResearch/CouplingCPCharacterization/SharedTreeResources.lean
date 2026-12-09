import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedTree
set_option backward.isDefEq.respectTransparency false
/-! # The complete actual signed preparation pays every node and sign test -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped Classical

def sharedSignsCost {N : ℕ} (v : List ℚ) (system : List (Fin N)) : ℕ :=
  (v.zipIdx.map (fun a => if a.1 < 0 then 2*patternCost system a.2+4 else 0)).sum

theorem sharedSigns_length {N : ℕ} (v : List ℚ) (system : List (Fin N)) (flag : Fin N)
    (ws : List (Fin N)) (hw : system.length-2 ≤ ws.length) :
    (sharedLower (sharedSignsNative v system flag ws)).length = sharedSignsCost v system := by
  have aux (pairs : List (ℚ × ℕ)) :
      (sharedLower (pairs.flatMap (fun (value,j) =>
        if value < 0 then sharedPatternPhaseNative flag system j ws else []))).length =
      (pairs.map (fun a => if a.1 < 0 then 2*patternCost system a.2+4 else 0)).sum := by
    induction pairs with
    | nil => rfl
    | cons a pairs ih =>
      simp only [List.flatMap_cons, sharedLower_append, List.length_append, List.map_cons, List.sum_cons]
      rw [ih]
      congr 1
      split
      · simpa only [patternCost] using sharedPatternPhase_length flag system a.2 ws hw
      · rfl
  exact aux v.zipIdx

theorem sharedSignsCost_le {N : ℕ} (v : List ℚ) (system : List (Fin N)) :
    sharedSignsCost v system ≤ v.length * (2*(32*system.length+1)+4) := by
  have aux (pairs : List (ℚ × ℕ)) :
      (pairs.map (fun a => if a.1 < 0 then 2*patternCost system a.2+4 else 0)).sum ≤
        pairs.length * (2*(32*system.length+1)+4) := by
    induction pairs with
    | nil => simp
    | cons a pairs ih =>
      have hp := patternCost_le system a.2
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      split <;> omega
  simpa only [sharedSignsCost, List.length_zipIdx] using aux v.zipIdx

theorem sharedTreeNodeCost_le {q N : ℕ} (p : ℚ) (target : Fin N) (label : Fin q → Fin N)
    (localFlag c extra : Fin N) (ws cs : List (Fin N)) (value : ℕ) (hw : q-1 ≤ ws.length) :
    sharedTreeNodeCost p target label localFlag ws cs value ≤
      2*(32*cs.length+1)+17*(36*q*(32*q+1)+134*q+186) := by
  have hb := sharedTreeBodyCost_le p label
  unfold sharedTreeNodeCost
  split
  · omega
  · have hp := patternCost_le cs value
    have hc := sharedControl_length_le c extra (sharedTreeBody p target label localFlag ws)
    rw [sharedControl_length, sharedTreeBody_length p target label localFlag ws hw] at hc
    omega

def sharedPreparationCost {q N : ℕ} (v : List ℚ) (system : List (Fin N))
    (label : Fin q → Fin N) (localFlag : Fin N) (ws : List (Fin N)) : ℕ :=
  ((rowPrefixSchedule (directionMass v) system.length).map (fun a => sharedTreeNodeCost a.2.2 (system[a.1]?.getD localFlag) label localFlag ws
      (system.drop (a.1+1)) a.2.1)).sum + sharedSignsCost v system

theorem sharedPreparation_length {q N : ℕ} (v : List ℚ) (system : List (Fin N))
    (label : Fin q → Fin N) (localFlag c extra : Fin N) (ws : List (Fin N))
    (hw : q-1 ≤ ws.length) (ht : system.length-2 ≤ ws.length) :
    (sharedLower (sharedPreparationNative v system label localFlag c extra ws)).length =
      sharedPreparationCost v system label localFlag ws := by
  have aux (rs : List (ℕ × ℕ × ℚ)) :
      (sharedLower (rs.flatMap (fun (bit,pref,p) =>
        sharedTreeNode p (system[bit]?.getD localFlag) label localFlag c extra ws
          (system.drop (bit+1)) pref))).length =
      (rs.map (fun a => sharedTreeNodeCost a.2.2 (system[a.1]?.getD localFlag)
        label localFlag ws (system.drop (a.1+1)) a.2.1)).sum := by
    induction rs with
    | nil => rfl
    | cons a rs ih =>
      simp only [List.flatMap_cons, sharedLower_append, List.length_append, List.map_cons, List.sum_cons]
      rw [sharedTreeNode_length _ _ _ _ _ _ _ _ _ hw (by simp only [List.length_drop]; omega), ih]
  simp only [sharedPreparationNative, sharedLower_append, List.length_append,
    aux, sharedSigns_length v system c ws ht, sharedPreparationCost]

theorem sharedPreparationCost_le {q N : ℕ} (v : List ℚ) (system : List (Fin N))
    (label : Fin q → Fin N) (localFlag c extra : Fin N) (ws : List (Fin N))
    (hw : q-1 ≤ ws.length) :
    sharedPreparationCost v system label localFlag ws ≤
      (2^system.length-1) *
        (2*(32*system.length+1)+17*(36*q*(32*q+1)+134*q+186)) +
      v.length * (2*(32*system.length+1)+4) := by
  let B := 2*(32*system.length+1)+17*(36*q*(32*q+1)+134*q+186)
  have aux (rs : List (ℕ × ℕ × ℚ)) :
      (rs.map (fun a => sharedTreeNodeCost a.2.2 (system[a.1]?.getD localFlag)
        label localFlag ws (system.drop (a.1+1)) a.2.1)).sum ≤ rs.length*B := by
    induction rs with
    | nil => simp
    | cons a rs ih =>
      have h := sharedTreeNodeCost_le a.2.2 (system[a.1]?.getD localFlag) label localFlag c extra ws
        (system.drop (a.1+1)) a.2.1 hw
      have hc : (system.drop (a.1+1)).length ≤ system.length := by simp only [List.length_drop]; omega
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hB : sharedTreeNodeCost a.2.2 (system[a.1]?.getD localFlag) label localFlag ws
          (system.drop (a.1+1)) a.2.1 ≤ B := by
        dsimp [B]
        exact h.trans (Nat.add_le_add
          (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left 32 hc) 1))
          (le_refl _))
      exact (Nat.add_le_add hB ih).trans_eq (Nat.add_comm _ _)
  have hn := rowPrefixSchedule_length_le (directionMass v) system.length
  have hs := sharedSignsCost_le v system
  unfold sharedPreparationCost
  exact Nat.add_le_add ((aux _).trans (Nat.mul_le_mul_right B hn)) hs

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
