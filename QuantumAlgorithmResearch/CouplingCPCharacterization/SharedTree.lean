import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedLayout
import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedMass
import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicPatternResources
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # The actual complete signed-direction preparation word

The positive tree is generated from raw squared masses. The half shortcut,
empty higher-prefix branch, zero-parent skips and ascending sign loop are
the branches of `shared_basis_compiler.preparation`, before lowering.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped Classical

def sharedTreeBody {q N : ℕ} (p : ℚ) (target : Fin N) (label : Fin q → Fin N)
    (localFlag : Fin N) (ws : List (Fin N)) : List (SharedGate N) :=
  if p = 1/2 then sharedHalfNative target else
    (nativeRationalRotation p false false label localFlag target ws).map SharedGate.base

def sharedTreeTest {N : ℕ} (prefixFlag : Fin N) (cs : List (Fin N))
    (value : ℕ) (ws : List (Fin N)) : List (SharedGate N) :=
  (nativeMasked prefixFlag cs (patternNegative cs value) ws).map SharedGate.base

def sharedTreeNode {q N : ℕ} (p : ℚ) (target : Fin N) (label : Fin q → Fin N)
    (localFlag prefixFlag extra : Fin N) (ws cs : List (Fin N)) (value : ℕ) :
    List (SharedGate N) :=
  let body := sharedTreeBody p target label localFlag ws
  if cs = [] then body else
    let test := sharedTreeTest prefixFlag cs value ws
    test ++ sharedControl prefixFlag extra body ++ test.reverse

def sharedSignsNative {N : ℕ} (v : List ℚ) (system : List (Fin N))
    (prefixFlag : Fin N) (ws : List (Fin N)) : List (SharedGate N) :=
  v.zipIdx.flatMap (fun (value,j) =>
    if value < 0 then sharedPatternPhaseNative prefixFlag system j ws else [])

def sharedPreparationNative {q N : ℕ} (v : List ℚ) (system : List (Fin N))
    (label : Fin q → Fin N) (localFlag prefixFlag extra : Fin N) (ws : List (Fin N)) :
    List (SharedGate N) :=
  (rowPrefixSchedule (directionMass v) system.length).flatMap (fun (bit,pref,p) =>
    sharedTreeNode p (system[bit]?.getD localFlag) label localFlag prefixFlag extra ws
      (system.drop (bit+1)) pref) ++ sharedSignsNative v system prefixFlag ws

theorem sharedTreeTest_lower {N : ℕ} (flag : Fin N) (cs : List (Fin N)) (value : ℕ)
    (ws : List (Fin N)) :
    sharedLower (sharedTreeTest flag cs value ws) = patternCode flag cs value ws := by
  rw [sharedTreeTest, sharedLower_base, nativeMasked_lower]
  rfl

theorem sharedTreeTest_reverse {N : ℕ} (flag : Fin N) (cs : List (Fin N)) (value : ℕ)
    (ws : List (Fin N)) : (sharedTreeTest flag cs value ws).reverse =
      sharedTreeTest flag cs value ws := by
  simp only [sharedTreeTest, ← List.map_reverse, nativeMasked_reverse]

theorem sharedTreeBody_lower {q N : ℕ} (p : ℚ) (target : Fin N) (label : Fin q → Fin N)
    (localFlag : Fin N) (ws : List (Fin N)) :
    sharedLower (sharedTreeBody p target label localFlag ws) =
      if p = 1/2 then zCode target ++ [.h target.val]
      else rationalRotationCode p false false label localFlag target ws := by
  unfold sharedTreeBody
  split <;> simp only [sharedHalf_lower, sharedLower_base, nativeRationalRotation_lower]

theorem sharedTreeBody_admissible {q N : ℕ} (p : ℚ) (target : Fin N) (label : Fin q → Fin N)
    (localFlag c extra : Fin N) (ws : List (Fin N))
    (hd : (c :: extra :: target :: localFlag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q-1 ≤ ws.length) :
    SharedAdmissible c extra (sharedTreeBody p target label localFlag ws) := by
  intro g hg
  by_cases hp : p = 1/2
  · have hcases : g = .base (.z target) ∨ g = .base (.h target) := by
      simpa [sharedTreeBody, hp, sharedHalfNative] using hg
    rcases hcases with rfl|rfl <;> simpa [sharedWires, nativeWires] using hd.take (i := 3)
  · simp only [sharedTreeBody, if_neg hp, List.mem_map] at hg
    obtain ⟨a,ha,rfl⟩ := hg
    exact nativeRationalRotation_admissible p false false label c extra localFlag target ws hd hw a ha

def sharedTreeBodyCost {q N : ℕ} (p : ℚ) (label : Fin q → Fin N) : ℕ :=
  if p = 1/2 then 5 else rationalRotationCost p false false label

theorem sharedTreeBody_length {q N : ℕ} (p : ℚ) (target : Fin N) (label : Fin q → Fin N)
    (localFlag : Fin N) (ws : List (Fin N)) (hw : q-1 ≤ ws.length) :
    (sharedLower (sharedTreeBody p target label localFlag ws)).length = sharedTreeBodyCost p label := by
  rw [sharedTreeBody_lower]
  unfold sharedTreeBodyCost
  split
  · rfl
  · exact rationalRotationCode_length p false false label localFlag target ws hw

theorem sharedTreeBodyCost_le {q N : ℕ} (p : ℚ) (label : Fin q → Fin N) :
    sharedTreeBodyCost p label ≤ 36*q*(32*q+1)+134*q+186 := by
  unfold sharedTreeBodyCost
  split
  · omega
  · exact rationalRotationCost_le p false false label

def sharedTreeNodeCost {q N : ℕ} (p : ℚ) (target : Fin N) (label : Fin q → Fin N)
    (localFlag : Fin N) (ws cs : List (Fin N)) (value : ℕ) : ℕ :=
  if cs = [] then sharedTreeBodyCost p label else 2*patternCost cs value +
    ((sharedTreeBody p target label localFlag ws).map sharedControlCost).sum

theorem sharedTreeNode_length {q N : ℕ} (p : ℚ) (target : Fin N) (label : Fin q → Fin N)
    (localFlag c extra : Fin N) (ws cs : List (Fin N)) (value : ℕ)
    (hw : q-1 ≤ ws.length) (ht : cs.length-2 ≤ ws.length) :
    (sharedLower (sharedTreeNode p target label localFlag c extra ws cs value)).length =
      sharedTreeNodeCost p target label localFlag ws cs value := by
  unfold sharedTreeNode sharedTreeNodeCost
  split
  · exact sharedTreeBody_length p target label localFlag ws hw
  · simp only [sharedLower_append, List.length_append, sharedTreeTest_reverse,
      sharedTreeTest_lower, patternCode_length c cs value ws ht, sharedControl_length,
      patternCost]
    omega

theorem sharedTreeNode_legal {q N : ℕ} (p : ℚ) (target : Fin N) (label : Fin q → Fin N)
    (localFlag c extra : Fin N) (ws cs : List (Fin N)) (value : ℕ)
    (hd : (c :: extra :: target :: localFlag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hcs : (c :: (cs ++ ws)).Nodup) (hw : q-1 ≤ ws.length) (ht : cs.length-2 ≤ ws.length) :
    finiteWordLegal N (sharedLower (sharedTreeNode p target label localFlag c extra ws cs value)) = true := by
  have ha := sharedTreeBody_admissible p target label localFlag c extra ws hd hw
  unfold sharedTreeNode
  split
  · exact sharedLower_legal _ (fun g hg => (ha g hg).of_cons.of_cons)
  · have hp := patternCode_legal c cs value ws hcs ht
    have hc := sharedControl_legal c extra _ ha
    simpa only [sharedLower_append, sharedTreeTest_reverse, sharedTreeTest_lower,
      finiteWordLegal, List.all_append, Bool.and_eq_true] using And.intro (And.intro hp hc) hp

theorem sharedSigns_legal {N : ℕ} (v : List ℚ) (system : List (Fin N)) (flag : Fin N)
    (ws : List (Fin N)) (hd : (flag :: (system ++ ws)).Nodup)
    (hw : system.length-2 ≤ ws.length) :
    finiteWordLegal N (sharedLower (sharedSignsNative v system flag ws)) = true := by
  have aux (pairs : List (ℚ × ℕ)) : finiteWordLegal N (sharedLower (pairs.flatMap
      (fun (value,j) => if value < 0 then sharedPatternPhaseNative flag system j ws else []))) = true := by
    induction pairs with
    | nil => rfl
    | cons a pairs ih =>
      simp only [List.flatMap_cons, sharedLower_append, finiteWordLegal, List.all_append, Bool.and_eq_true]
      refine ⟨?_,ih⟩
      split
      · exact sharedPatternPhase_legal flag system a.2 ws hd hw
      · rfl
  exact aux v.zipIdx

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
