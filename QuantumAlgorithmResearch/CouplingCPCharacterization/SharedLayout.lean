import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedReflection
import Mathlib.Data.List.FinRange
set_option backward.isDefEq.respectTransparency false
/-! # The actual shared-basis allocation, including reflection scratch

These are `shared_basis_compiler.layout(r,b,s)` offsets. The r system
bits follow the s outer-input bits; they are not the reverse-row layout.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped Classical

def sharedPreparedCount (r q : ℕ) : ℕ := r+q+3+max q r
def sharedReflectWorkCount (r q : ℕ) : ℕ := max 1 (sharedPreparedCount r q-2)
def sharedWidth (s r q : ℕ) : ℕ := s+sharedPreparedCount r q+1+sharedReflectWorkCount r q+2

def sharedSegment (N lo count : ℕ) (h : lo+count ≤ N) : List (Fin N) :=
  List.ofFn (fun i : Fin count => ⟨lo+i.val, by omega⟩)

@[simp] theorem sharedSegment_length (N lo count : ℕ) (h : lo+count ≤ N) :
    (sharedSegment N lo count h).length = count := by simp [sharedSegment]

theorem sharedSegment_nodup (N lo count : ℕ) (h : lo+count ≤ N) :
    (sharedSegment N lo count h).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j he
  apply Fin.ext
  have hv := congrArg Fin.val he
  dsimp at hv
  omega

theorem sharedSegment_mem {N lo count : ℕ} (h : lo+count ≤ N) (w : Fin N) :
    w ∈ sharedSegment N lo count h ↔ lo ≤ w.val ∧ w.val < lo+count := by
  simp only [sharedSegment, List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    dsimp
    exact ⟨by omega,by omega⟩
  · rintro ⟨hl,hu⟩
    refine ⟨⟨w.val-lo,by omega⟩,?_⟩
    apply Fin.ext
    dsimp
    omega

theorem sharedSegment_append (N lo a b : ℕ) (h : lo+(a+b) ≤ N) :
    sharedSegment N lo a (by omega) ++ sharedSegment N (lo+a) b (by omega) =
      sharedSegment N lo (a+b) h := by
  simp [sharedSegment, List.ofFn_add, Nat.add_assoc]

def sharedSystem (s r q : ℕ) : List (Fin (sharedWidth s r q)) :=
  sharedSegment _ s r (by unfold sharedWidth sharedPreparedCount; omega)

def sharedLabel (s r q : ℕ) (i : Fin q) : Fin (sharedWidth s r q) :=
  ⟨s+r+i.val, by unfold sharedWidth sharedPreparedCount; omega⟩

def sharedLocal (s r q : ℕ) : Fin (sharedWidth s r q) :=
  ⟨s+r+q, by unfold sharedWidth sharedPreparedCount; omega⟩
def sharedPrefix (s r q : ℕ) : Fin (sharedWidth s r q) :=
  ⟨s+r+q+1, by unfold sharedWidth sharedPreparedCount; omega⟩
def sharedExtra (s r q : ℕ) : Fin (sharedWidth s r q) :=
  ⟨s+r+q+2, by unfold sharedWidth sharedPreparedCount; omega⟩
def sharedWork (s r q : ℕ) : List (Fin (sharedWidth s r q)) :=
  sharedSegment _ (s+r+q+3) (max q r) (by unfold sharedWidth sharedPreparedCount; omega)

def sharedPrepared (s r q : ℕ) : List (Fin (sharedWidth s r q)) :=
  sharedSystem s r q ++ (List.finRange q).map (sharedLabel s r q) ++
    [sharedLocal s r q,sharedPrefix s r q,sharedExtra s r q] ++ sharedWork s r q

def sharedReflectFlag (s r q : ℕ) : Fin (sharedWidth s r q) :=
  ⟨s+sharedPreparedCount r q, by unfold sharedWidth; omega⟩
def sharedReflectWork (s r q : ℕ) : List (Fin (sharedWidth s r q)) :=
  sharedSegment _ (s+sharedPreparedCount r q+1) (sharedReflectWorkCount r q)
    (by unfold sharedWidth; omega)
def sharedOuterFlag (s r q : ℕ) : Fin (sharedWidth s r q) :=
  ⟨s+sharedPreparedCount r q+1+sharedReflectWorkCount r q, by unfold sharedWidth; omega⟩
def sharedOuterExtra (s r q : ℕ) : Fin (sharedWidth s r q) :=
  ⟨s+sharedPreparedCount r q+1+sharedReflectWorkCount r q+1, by unfold sharedWidth; omega⟩

@[simp] theorem sharedSystem_length (s r q : ℕ) : (sharedSystem s r q).length = r :=
  sharedSegment_length _ _ _ _
@[simp] theorem sharedWork_length (s r q : ℕ) : (sharedWork s r q).length = max q r :=
  sharedSegment_length _ _ _ _
@[simp] theorem sharedReflectWork_length (s r q : ℕ) :
    (sharedReflectWork s r q).length = sharedReflectWorkCount r q := sharedSegment_length _ _ _ _

theorem sharedLabel_segment (s r q : ℕ) :
    (List.finRange q).map (sharedLabel s r q) =
      sharedSegment (sharedWidth s r q) (s+r) q (by unfold sharedWidth sharedPreparedCount; omega) := by
  rw [← List.ofFn_eq_map]
  rfl

theorem sharedPrepared_segment (s r q : ℕ) :
    sharedPrepared s r q = sharedSegment (sharedWidth s r q) s (sharedPreparedCount r q)
      (by unfold sharedWidth; omega) := by
  have three : [sharedLocal s r q,sharedPrefix s r q,sharedExtra s r q] =
      sharedSegment (sharedWidth s r q) (s+r+q) 3 (by unfold sharedWidth sharedPreparedCount; omega) := by
    rfl
  simp only [sharedPrepared, sharedSystem, sharedWork, sharedLabel_segment, three]
  rw [sharedSegment_append]
  simp only [Nat.add_assoc]
  rw [sharedSegment_append]
  simp only [Nat.add_assoc]
  rw [sharedSegment_append]
  simp only [sharedPreparedCount, Nat.add_assoc]
  all_goals unfold sharedWidth sharedPreparedCount; omega

theorem sharedPrepared_nodup (s r q : ℕ) : (sharedPrepared s r q).Nodup := by
  rw [sharedPrepared_segment]
  exact sharedSegment_nodup _ _ _ _

@[simp] theorem sharedPrepared_length (s r q : ℕ) :
    (sharedPrepared s r q).length = sharedPreparedCount r q := by
  rw [sharedPrepared_segment,sharedSegment_length]

theorem sharedReflect_layout (s r q : ℕ) :
    (sharedReflectFlag s r q :: (sharedPrepared s r q ++ sharedReflectWork s r q)).Nodup ∧
    (sharedPrepared s r q).length-2 ≤ (sharedReflectWork s r q).length := by
  have hmem (w : Fin (sharedWidth s r q)) (hw : w ∈ sharedPrepared s r q) :
      s ≤ w.val ∧ w.val < s+sharedPreparedCount r q := by
    rw [sharedPrepared_segment] at hw
    exact (sharedSegment_mem _ w).mp hw
  have hrmem (w : Fin (sharedWidth s r q)) (hw : w ∈ sharedReflectWork s r q) :
      s+sharedPreparedCount r q+1 ≤ w.val := ((sharedSegment_mem _ w).mp hw).1
  constructor
  · apply List.nodup_cons.mpr
    constructor
    · intro hm
      rcases List.mem_append.mp hm with hp|hr
      · have h := hmem _ hp; dsimp [sharedReflectFlag] at h; omega
      · have h := hrmem _ hr; dsimp [sharedReflectFlag] at h; omega
    · apply List.nodup_append.mpr
      refine ⟨sharedPrepared_nodup s r q,sharedSegment_nodup _ _ _ _,?_⟩
      intro w hp v hr he
      subst v
      have hp' := hmem w hp
      have hr' := hrmem w hr
      omega
  · rw [sharedPrepared_segment, sharedSegment_length, sharedReflectWork_length]
    exact Nat.le_max_right _ _

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
