import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicReverseWord
import Mathlib.Data.List.FinRange
set_option backward.isDefEq.respectTransparency false
/-! # The actual dense compiler allocation for arbitrary address/selector widths

All physical positions are the Python offsets. The totalized Nat output
wire is proved untruncated on every emitted bit by the schedule consumer.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped Classical

def compilerWidth (s q : ℕ) : ℕ := 2*s+q+3+max q (2*s)

private def wireSegment (N lo count : ℕ) (h : lo+count ≤ N) : List (Fin N) :=
  List.ofFn (fun i : Fin count => ⟨lo+i.val, by omega⟩)

private theorem segment_length (N lo count : ℕ) (h : lo+count ≤ N) :
    (wireSegment N lo count h).length = count := by simp [wireSegment]

private theorem segment_nodup (N lo count : ℕ) (h : lo+count ≤ N) :
    (wireSegment N lo count h).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j he
  apply Fin.ext
  have hv := congrArg Fin.val he
  dsimp at hv
  omega

private theorem segment_mem {N lo count : ℕ} (h : lo+count ≤ N) (w : Fin N) :
    w ∈ wireSegment N lo count h ↔ lo ≤ w.val ∧ w.val < lo+count := by
  simp only [wireSegment, List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    dsimp
    exact ⟨by omega,by omega⟩
  · rintro ⟨hl,hu⟩
    refine ⟨⟨w.val-lo,by omega⟩,?_⟩
    apply Fin.ext
    dsimp
    omega

def compilerOld (s q : ℕ) : List (Fin (compilerWidth s q)) :=
  wireSegment (compilerWidth s q) 0 s (by unfold compilerWidth; omega)

def compilerOutput (s q bit : ℕ) : Fin (compilerWidth s q) :=
  ⟨(s+bit) % compilerWidth s q, Nat.mod_lt _ (by unfold compilerWidth; omega)⟩

def compilerLabel (s q : ℕ) (i : Fin q) : Fin (compilerWidth s q) :=
  ⟨2*s+i.val, by unfold compilerWidth; omega⟩

def compilerFlag (s q : ℕ) : Fin (compilerWidth s q) :=
  ⟨2*s+q, by unfold compilerWidth; omega⟩

def compilerControl (s q : ℕ) : Fin (compilerWidth s q) :=
  ⟨2*s+q+1, by unfold compilerWidth; omega⟩

def compilerExtra (s q : ℕ) : Fin (compilerWidth s q) :=
  ⟨2*s+q+2, by unfold compilerWidth; omega⟩

def compilerWork (s q : ℕ) : List (Fin (compilerWidth s q)) :=
  wireSegment (compilerWidth s q) (2*s+q+3) (max q (2*s)) (by rfl)

def compilerHigh (s q bit : ℕ) : List (Fin (compilerWidth s q)) :=
  ((List.range s).drop (bit+1)).map (compilerOutput s q)

@[simp] theorem compilerOld_length (s q : ℕ) : (compilerOld s q).length = s :=
  segment_length _ _ _ _

@[simp] theorem compilerWork_length (s q : ℕ) : (compilerWork s q).length = max q (2*s) :=
  segment_length _ _ _ _

theorem compilerOutput_val (s q bit : ℕ) (hb : bit < s) :
    (compilerOutput s q bit).val = s+bit := by
  apply Nat.mod_eq_of_lt
  unfold compilerWidth
  omega

theorem compilerLabel_injective (s q : ℕ) : Function.Injective (compilerLabel s q) := by
  intro i j he
  apply Fin.ext
  have h := congrArg Fin.val he
  dsimp [compilerLabel] at h
  omega

private theorem old_mem (s q : ℕ) (w : Fin (compilerWidth s q)) :
    w ∈ compilerOld s q ↔ w.val < s := by
  simpa only [compilerOld, Nat.zero_add, Nat.zero_le, true_and] using segment_mem (N := compilerWidth s q)
    (lo := 0) (count := s) (by unfold compilerWidth; omega) w

private theorem work_mem (s q : ℕ) (w : Fin (compilerWidth s q)) :
    w ∈ compilerWork s q ↔ 2*s+q+3 ≤ w.val := by
  have h := segment_mem (N := compilerWidth s q) (lo := 2*s+q+3) (count := max q (2*s))
    (by rfl) w
  change (w ∈ compilerWork s q ↔ 2*s+q+3 ≤ w.val ∧ w.val < compilerWidth s q) at h
  simpa only [w.isLt, and_true] using h

private theorem labels_mem (s q : ℕ) (w : Fin (compilerWidth s q)) :
    w ∈ (List.finRange q).map (compilerLabel s q) ↔ 2*s ≤ w.val ∧ w.val < 2*s+q := by
  have he : (List.finRange q).map (compilerLabel s q) =
      wireSegment (compilerWidth s q) (2*s) q (by unfold compilerWidth; omega) := by
    rw [← List.ofFn_eq_map]
    rfl
  rw [he]
  exact segment_mem _ w

private theorem high_nodup (s q bit : ℕ) : (compilerHigh s q bit).Nodup := by
  apply List.Nodup.map_on ?_ ((show (List.range s).Nodup from List.nodup_range).sublist (List.drop_sublist (bit+1) (List.range s)))
  intro i hi j hj he
  have hi' := List.mem_range.mp (List.mem_of_mem_drop hi)
  have hj' := List.mem_range.mp (List.mem_of_mem_drop hj)
  have hv := congrArg Fin.val he
  rw [compilerOutput_val s q i hi', compilerOutput_val s q j hj'] at hv
  omega

private theorem high_mem (s q bit : ℕ) (w : Fin (compilerWidth s q))
    (hw : w ∈ compilerHigh s q bit) : s+bit < w.val ∧ w.val < 2*s := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hw
  have hi' : bit+1+i < s := by
    simp only [compilerHigh, List.length_map, List.length_drop, List.length_range] at hi
    omega
  simp only [compilerHigh, List.getElem_map, List.getElem_drop, List.getElem_range]
  rw [compilerOutput_val s q _ hi']
  omega

/-- The complete body layout, including the actual clean-extra and shared work. -/
theorem compiler_body_nodup (s q bit : ℕ) (hb : bit < s) :
    (compilerControl s q :: compilerExtra s q :: compilerOutput s q bit :: compilerFlag s q ::
      ((List.finRange q).map (compilerLabel s q) ++ compilerWork s q)).Nodup := by
  let base := (List.finRange q).map (compilerLabel s q) ++ compilerWork s q
  have hbase : base.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨(List.nodup_finRange q).map (compilerLabel_injective s q), segment_nodup _ _ _ _, ?_⟩
    intro w hl v hw he
    subst v
    have hl' := (labels_mem s q w).mp hl
    have hw' := (work_mem s q w).mp hw
    omega
  have hv (w : Fin (compilerWidth s q)) (hm : w ∈ base) :
      (2*s ≤ w.val ∧ w.val < 2*s+q) ∨ 2*s+q+3 ≤ w.val := by
    rcases List.mem_append.mp hm with h|h
    · exact Or.inl ((labels_mem s q w).mp h)
    · exact Or.inr ((work_mem s q w).mp h)
  have ht := compilerOutput_val s q bit hb
  have hp : [compilerControl s q,compilerExtra s q,compilerOutput s q bit,compilerFlag s q].Nodup := by
    apply (List.nodup_map_iff Fin.val_injective).mp
    change ([2*s+q+1,2*s+q+2,(compilerOutput s q bit).val,2*s+q] : List ℕ).Nodup
    rw [ht]
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true]
    omega
  change ([compilerControl s q,compilerExtra s q,compilerOutput s q bit,compilerFlag s q] ++ base).Nodup
  apply List.nodup_append.mpr
  refine ⟨hp,hbase,?_⟩
  intro w hw v hm he
  subst v
  have h := hv w hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl <;>
    simp only [compilerControl, compilerExtra, compilerFlag, Fin.val_mk, ht] at h <;> omega

/-- Old, higher-output controls and shared work are mutually disjoint. -/
theorem compiler_test_nodup (s q bit : ℕ) :
    (compilerControl s q :: ((compilerOld s q ++ compilerHigh s q bit) ++ compilerWork s q)).Nodup := by
  have hoh : (compilerOld s q ++ compilerHigh s q bit).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨segment_nodup _ _ _ _,high_nodup s q bit,?_⟩
    intro w ho v hh he
    subst v
    have ho' := (old_mem s q w).mp ho
    have hh' := high_mem s q bit w hh
    omega
  have hb (w : Fin (compilerWidth s q)) (hm : w ∈ compilerOld s q ++ compilerHigh s q bit) : w.val < 2*s := by
    rcases List.mem_append.mp hm with h|h
    · have h' := (old_mem s q w).mp h; omega
    · exact (high_mem s q bit w h).2
  apply List.nodup_cons.mpr
  constructor
  · intro hm
    rcases List.mem_append.mp hm with h|h
    · have h' := hb _ h; dsimp [compilerControl] at h'; omega
    · have h' := (work_mem s q _).mp h; dsimp [compilerControl] at h'; omega
  · apply List.nodup_append.mpr
    refine ⟨hoh,segment_nodup _ _ _ _,?_⟩
    intro w hc v hw he
    subst v
    have hc' := hb w hc
    have hw' := (work_mem s q w).mp hw
    omega

theorem compilerTarget_not_controls (s q bit : ℕ) (hb : bit < s) :
    compilerOutput s q bit ∉ compilerOld s q ++ compilerHigh s q bit := by
  intro hm
  have ht := compilerOutput_val s q bit hb
  rcases List.mem_append.mp hm with h|h
  · have h' := (old_mem s q _).mp h; omega
  · have h' := high_mem s q bit _ h; omega

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
