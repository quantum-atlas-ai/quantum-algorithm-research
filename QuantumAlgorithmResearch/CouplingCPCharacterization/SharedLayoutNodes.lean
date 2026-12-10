import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedLayout
set_option backward.isDefEq.respectTransparency false
/-! # Actual shared preparation targets, tests and body separation -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped Classical

def sharedTarget (s r q bit : ℕ) : Fin (sharedWidth s r q) :=
  (sharedSystem s r q)[bit]?.getD (sharedLocal s r q)

theorem sharedTarget_val (s r q bit : ℕ) (hb : bit < r) :
    (sharedTarget s r q bit).val = s+bit := by
  simp [sharedTarget, sharedSystem, sharedSegment, hb]

theorem sharedLabel_injective (s r q : ℕ) : Function.Injective (sharedLabel s r q) := by
  intro i j he
  apply Fin.ext
  have hv := congrArg Fin.val he
  dsimp [sharedLabel] at hv
  omega

theorem shared_test_nodup (s r q : ℕ) :
    (sharedPrefix s r q :: (sharedSystem s r q ++ sharedWork s r q)).Nodup := by
  have hs (w : Fin (sharedWidth s r q)) (hw : w ∈ sharedSystem s r q) :
      s ≤ w.val ∧ w.val < s+r := (sharedSegment_mem _ w).mp hw
  have hw (w : Fin (sharedWidth s r q)) (hm : w ∈ sharedWork s r q) :
      s+r+q+3 ≤ w.val := ((sharedSegment_mem _ w).mp hm).1
  apply List.nodup_cons.mpr
  constructor
  · intro hm
    rcases List.mem_append.mp hm with h|h
    · have hh := hs _ h; dsimp [sharedPrefix] at hh; omega
    · have hh := hw _ h; dsimp [sharedPrefix] at hh; omega
  · apply List.nodup_append.mpr
    refine ⟨sharedSegment_nodup _ _ _ _,sharedSegment_nodup _ _ _ _,?_⟩
    intro w h v hm he
    subst v
    have h1 := hs w h
    have h2 := hw w hm
    omega

theorem shared_high_test_nodup (s r q bit : ℕ) :
    (sharedPrefix s r q :: ((sharedSystem s r q).drop (bit+1) ++ sharedWork s r q)).Nodup :=
  (shared_test_nodup s r q).sublist (List.cons_sublist_cons.mpr
    ((List.drop_sublist _ _).append_right _))

theorem shared_body_nodup (s r q bit : ℕ) (hb : bit < r) :
    (sharedPrefix s r q :: sharedExtra s r q :: sharedTarget s r q bit :: sharedLocal s r q ::
      ((List.finRange q).map (sharedLabel s r q) ++ sharedWork s r q)).Nodup := by
  let base := (List.finRange q).map (sharedLabel s r q) ++ sharedWork s r q
  have hlabels (w : Fin (sharedWidth s r q))
      (hw : w ∈ (List.finRange q).map (sharedLabel s r q)) : s+r ≤ w.val ∧ w.val < s+r+q := by
    rw [sharedLabel_segment] at hw
    exact (sharedSegment_mem _ w).mp hw
  have hwork (w : Fin (sharedWidth s r q)) (hw : w ∈ sharedWork s r q) :
      s+r+q+3 ≤ w.val := ((sharedSegment_mem _ w).mp hw).1
  have hbase : base.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨(List.nodup_finRange q).map (sharedLabel_injective s r q),sharedSegment_nodup _ _ _ _,?_⟩
    intro w hl v hw he
    subst v
    have h1 := hlabels w hl
    have h2 := hwork w hw
    omega
  have hmem (w : Fin (sharedWidth s r q)) (hw : w ∈ base) :
      (s+r ≤ w.val ∧ w.val < s+r+q) ∨ s+r+q+3 ≤ w.val := by
    rcases List.mem_append.mp hw with h|h
    · exact Or.inl (hlabels w h)
    · exact Or.inr (hwork w h)
  have ht := sharedTarget_val s r q bit hb
  have hfour : [sharedPrefix s r q,sharedExtra s r q,sharedTarget s r q bit,sharedLocal s r q].Nodup := by
    apply (List.nodup_map_iff Fin.val_injective).mp
    change ([s+r+q+1,s+r+q+2,(sharedTarget s r q bit).val,s+r+q] : List ℕ).Nodup
    rw [ht]
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or, not_false_eq_true, and_true]
    omega
  change ([sharedPrefix s r q,sharedExtra s r q,sharedTarget s r q bit,sharedLocal s r q] ++ base).Nodup
  apply List.nodup_append.mpr
  refine ⟨hfour,hbase,?_⟩
  intro w hw v hm he
  subst v
  have h := hmem w hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl <;>
    simp only [sharedPrefix, sharedExtra, sharedLocal, Fin.val_mk, ht] at h <;> omega

theorem sharedWidth_eq (s r q : ℕ) : sharedWidth s r q = s+2*sharedPreparedCount r q+1 := by
  have hk : 3 ≤ sharedPreparedCount r q := by unfold sharedPreparedCount; omega
  unfold sharedWidth sharedReflectWorkCount
  rw [max_eq_right (by omega)]
  omega

theorem sharedWidth_bound (s r q : ℕ) : sharedWidth s r q ≤ s+4*r+4*q+7 := by
  rw [sharedWidth_eq]
  unfold sharedPreparedCount
  have hm : max q r ≤ q+r := max_le (by omega) (by omega)
  omega

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
