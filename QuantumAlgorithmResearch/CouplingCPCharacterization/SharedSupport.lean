import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedEndpoint
set_option backward.isDefEq.respectTransparency false
/-! # Uniform wire support of the actual signed preparation

In particular, every fresh reflection bit is untouched by the preparation,
even on dirty inputs. The support statements concern the emitted word.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Matrix
open scoped Classical

def SharedWithin {N : ℕ} (L : List (Fin N)) (word : List (SharedGate N)) : Prop :=
  ∀ g ∈ word, (sharedWires g).Subset L

@[simp] theorem sharedWithin_append {N : ℕ} (L : List (Fin N)) (u v : List (SharedGate N)) :
    SharedWithin L (u++v) ↔ SharedWithin L u ∧ SharedWithin L v := by
  simp [SharedWithin, List.mem_append, or_imp, forall_and]

@[simp] theorem sharedWithin_reverse {N : ℕ} (L : List (Fin N)) (word : List (SharedGate N)) :
    SharedWithin L word.reverse ↔ SharedWithin L word := by simp [SharedWithin]

theorem sharedWithin_base {N : ℕ} (L : List (Fin N)) (word : List (NativeGate N))
    (h : NativeWithin L word) : SharedWithin L (word.map SharedGate.base) := by
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact h a ha

theorem sharedControlledNative_within {N : ℕ} (L : List (Fin N)) (c extra : Fin N)
    (g : SharedGate N) (hc : c ∈ L) (he : extra ∈ L) (hg : (sharedWires g).Subset L) :
    SharedWithin L (sharedControlledNative c extra g) := by
  cases g with
  | base g => cases g <;> simp_all [sharedControlledNative, SharedWithin, sharedWires, nativeWires, List.Subset]
  | ch a t => simp_all [sharedControlledNative, SharedWithin, sharedWires, nativeWires, List.Subset]

theorem sharedControl_within {N : ℕ} (L : List (Fin N)) (c extra : Fin N)
    (word : List (SharedGate N)) (hc : c ∈ L) (he : extra ∈ L) (hw : SharedWithin L word) :
    SharedWithin L (sharedControl c extra word) := by
  intro g hg
  obtain ⟨a,ha,hg⟩ := List.mem_flatMap.mp hg
  exact sharedControlledNative_within L c extra a hc he (hw a ha) g hg

theorem sharedTreeBody_within {q N : ℕ} (L : List (Fin N)) (p : ℚ) (target : Fin N)
    (label : Fin q → Fin N) (flag : Fin N) (ws : List (Fin N))
    (ht : target ∈ L) (hl : ∀ i, label i ∈ L) (hf : flag ∈ L) (hw : ws.Subset L) :
    SharedWithin L (sharedTreeBody p target label flag ws) := by
  unfold sharedTreeBody
  split
  · simpa [SharedWithin, sharedHalfNative, sharedWires, nativeWires, List.Subset] using ht
  · apply sharedWithin_base
    intro g hg w hwg
    have h := nativeRationalRotation_within p false false label flag target ws g hg hwg
    simp only [List.mem_cons, List.mem_append] at h
    rcases h with rfl|rfl|h|h
    · exact ht
    · exact hf
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact hl i
    · exact hw h

theorem sharedTreeTest_within {N : ℕ} (L : List (Fin N)) (c : Fin N)
    (cs : List (Fin N)) (value : ℕ) (ws : List (Fin N))
    (hc : c ∈ L) (hs : cs.Subset L) (hw : ws.Subset L) :
    SharedWithin L (sharedTreeTest c cs value ws) :=
  sharedWithin_base L _ (nativeMasked_within L c cs _ ws hc hs
    (fun _ hi => hs ((patternNegative_sublist cs value).subset hi)) hw)

theorem sharedTreeNode_within {q N : ℕ} (L : List (Fin N)) (p : ℚ) (target : Fin N)
    (label : Fin q → Fin N) (flag c extra : Fin N) (ws cs : List (Fin N)) (value : ℕ)
    (ht : target ∈ L) (hl : ∀ i, label i ∈ L) (hf : flag ∈ L) (hc : c ∈ L)
    (he : extra ∈ L) (hw : ws.Subset L) (hs : cs.Subset L) :
    SharedWithin L (sharedTreeNode p target label flag c extra ws cs value) := by
  have hb := sharedTreeBody_within L p target label flag ws ht hl hf hw
  unfold sharedTreeNode
  split
  · exact hb
  · simp only [sharedWithin_append, sharedWithin_reverse]
    exact ⟨⟨sharedTreeTest_within L c cs value ws hc hs hw,
      sharedControl_within L c extra _ hc he hb⟩,
      sharedTreeTest_within L c cs value ws hc hs hw⟩

theorem sharedPatternPhase_within {N : ℕ} (L : List (Fin N)) (c : Fin N)
    (cs : List (Fin N)) (value : ℕ) (ws : List (Fin N))
    (hc : c ∈ L) (hs : cs.Subset L) (hw : ws.Subset L) :
    SharedWithin L (sharedPatternPhaseNative c cs value ws) := by
  apply sharedWithin_base
  have ht := nativeMasked_within L c cs _ ws hc hs
    (fun _ hi => hs ((patternNegative_sublist cs value).subset hi)) hw
  simp only [nativeWithin_append, nativeWithin_reverse]
  exact ⟨⟨ht, by simpa [NativeWithin, nativeWires, List.Subset] using hc⟩, ht⟩

theorem sharedPrepared_mem (s r q : ℕ) (w : Fin (sharedWidth s r q)) :
    w ∈ sharedPrepared s r q ↔ s ≤ w.val ∧ w.val < s+sharedPreparedCount r q := by
  rw [sharedPrepared_segment]
  exact sharedSegment_mem _ w

theorem sharedPreparation_within (s r q : ℕ) (v : List ℚ) :
    SharedWithin (sharedPrepared s r q)
      (sharedPreparationNative v (sharedSystem s r q) (sharedLabel s r q) (sharedLocal s r q)
        (sharedPrefix s r q) (sharedExtra s r q) (sharedWork s r q)) := by
  let L := sharedPrepared s r q
  have hs : (sharedSystem s r q).Subset L := by intro w hw; simp [L,sharedPrepared,hw]
  have hl (i : Fin q) : sharedLabel s r q i ∈ L := by simp [L,sharedPrepared]
  have hf : sharedLocal s r q ∈ L := by simp [L,sharedPrepared]
  have hc : sharedPrefix s r q ∈ L := by simp [L,sharedPrepared]
  have he : sharedExtra s r q ∈ L := by simp [L,sharedPrepared]
  have hw : (sharedWork s r q).Subset L := by intro w hw; simp [L,sharedPrepared,hw]
  apply (sharedWithin_append _ _ _).mpr
  constructor
  · intro g hg
    obtain ⟨⟨bit,pref,p⟩,ha,hg⟩ := List.mem_flatMap.mp hg
    have hb := rowPrefixSchedule_bit_lt (directionMass v) r bit pref p (by simpa using ha)
    have ht : (sharedSystem s r q)[bit]?.getD (sharedLocal s r q) ∈ L := by
      apply (sharedPrepared_mem _ _ _ _).mpr
      change s ≤ (sharedTarget s r q bit).val ∧
        (sharedTarget s r q bit).val < s+sharedPreparedCount r q
      rw [sharedTarget_val s r q bit hb]
      unfold sharedPreparedCount
      omega
    exact sharedTreeNode_within L p _ _ _ _ _ _ _ pref ht hl hf hc he hw
      (fun _ hi => hs ((List.drop_sublist _ _).subset hi)) g hg
  · intro g hg
    obtain ⟨⟨value,j⟩,_,hg⟩ := List.mem_flatMap.mp hg
    by_cases hv : value < 0
    · simp only [if_pos hv] at hg
      exact sharedPatternPhase_within L _ _ j _ hc hs hw g hg
    · simp [hv] at hg

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
