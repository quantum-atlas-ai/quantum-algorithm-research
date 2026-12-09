module

public import QuantumAlgorithmResearch.QlsParallelDepth.BitCopyTape

/-!

A caller's match bank is decoded into the one-hot canonical slot
by gates. Each output bit is toggled precisely at the first match.
-/

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.FirstSlotTape

open PhysicalTape RegisterTape FixedGates

def noEarlier {n s : ℕ} (hits : Register n s) (x : Reg n) (i : Fin s) : Prop :=
  PatternTape.matchesBefore hits 0 x i.val

/-- The canonical predicate retains the first match only. -/
noncomputable def chosen {n s : ℕ} (hits : Register n s) (x : Reg n) (i : Fin s) : Bool :=
  decide (noEarlier hits x i) && x (hits i)

/-- The scan is the same ordered finite search used by the logical
point router. -/
theorem find_iff {s : ℕ} (hits : Fin s → Bool) (i : Fin s) :
    (List.finRange s).find? hits = some i ↔ hits i = true ∧
      ∀ j : Fin s, j.val < i.val → hits j = false := by
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hi, a, ha, he, hnot⟩
    have hval : a = i.val := by
      simpa only [List.getElem_finRange, Fin.val_cast] using congrArg Fin.val he
    refine ⟨hi, fun j hj => ?_⟩
    have hh := hnot j.val (by omega)
    rw [List.getElem_finRange] at hh
    change (!hits j) = true at hh
    simpa using hh
  · rintro ⟨hi, hnot⟩
    refine ⟨hi, i.val, by simpa only [List.length_finRange] using i.isLt, ?_, ?_⟩
    · exact List.getElem_finRange _
    · intro j hj
      rw [List.getElem_finRange]
      let k : Fin s := ⟨j, by omega⟩
      change (!hits k) = true
      rw [hnot k hj]
      rfl

theorem chosen_iff {n s : ℕ} (hits : Register n s) (x : Reg n) (i : Fin s) :
    chosen hits x i = true ↔ (List.finRange s).find? (restrict hits x) = some i := by
  rw [find_iff]
  simp [chosen, restrict, noEarlier, PatternTape.matchesBefore, and_comm]

theorem chosen_pointSlot {n aw s : ℕ} (hits : Register n s) (x : Reg n)
    (table : BitVec aw × Fin s → BitVec aw) (endpoint neighbor : BitVec aw)
    (h : ∀ i, x (hits i) = (table (endpoint, i) == neighbor)) (i : Fin s) :
    chosen hits x i = true ↔ PointRouting.firstSlot table endpoint neighbor = some i := by
  rw [chosen_iff]
  unfold PointRouting.firstSlot restrict
  simp_rw [h, PointRouting.scan_answer]
  have hz (j : Fin s) : SparsePointWalk.pointXor table (endpoint, j) 0#aw = table (endpoint, j) :=
    BitVec.zero_xor
  simp_rw [hz]

/-- Each output wire has its own prefix flag control. The predicate
bank and the prefix work bank are disjoint from every answer wire. -/
def word {n s : ℕ} (hits : Register n s) (work : Register n (s + 1)) (out : Register n s) :
    List (Gate n) :=
  let f := PatternTape.prepare hits work 0
  f ++ BitCopyTape.word (.prefixCarry work) hits out ++ FixedGates.adjoint f

private theorem frame_update {n s : ℕ} (hits : Register n s) (work : Register n (s + 1))
    (out : Register n s) (hd : Disjoint (Set.range hits) (Set.range work))
    (hh : Disjoint (Set.range hits) (Set.range out))
    (hw : Disjoint (Set.range work) (Set.range out)) (x : Reg n) :
    let z := PatternTape.frame hits work 0 x s
    let y := insert out x (fun i => x (out i) ^^ chosen hits x i)
    insert out z (fun i => z (out i) ^^
        (BitCopyTape.enabled (some (work i.castSucc)) z && z (hits i))) =
      PatternTape.frame hits work 0 y s := by
  dsimp only
  let z := PatternTape.frame hits work 0 x s
  let y := insert out x (fun i => x (out i) ^^ chosen hits x i)
  funext k
  by_cases ho : k ∈ Set.range out
  · obtain ⟨i, rfl⟩ := ho
    rw [insert_inside]
    have hk : out i ∉ Set.range work := fun he => Set.disjoint_left.mp hw he ⟨i, rfl⟩
    have hy : PatternTape.frame hits work 0 y s (out i) = y (out i) :=
      insert_outside _ _ _ _ hk
    rw [hy]
    have ho' : y (out i) = (x (out i) ^^ chosen hits x i) := insert_inside _ _ _ _
    rw [ho']
    have hz : z (out i) = x (out i) := insert_outside _ _ _ _ hk
    have hcarry : z (work i.castSucc) = decide (noEarlier hits x i) := by
      unfold z noEarlier
      rw [PatternTape.frame_work]
      simp [Nat.le_of_lt i.isLt]
    change (z (out i) ^^ (z (work i.castSucc) && z (hits i))) = _
    have hhit : z (hits i) = x (hits i) := PatternTape.frame_ctl hd _ _ _ _
    rw [hz, hcarry, hhit]
    rfl
  · rw [insert_outside _ _ _ _ ho]
    by_cases hw' : k ∈ Set.range work
    · obtain ⟨j, rfl⟩ := hw'
      rw [PatternTape.frame_work, PatternTape.frame_work]
      have he : PatternTape.matchesBefore hits 0 y j.val ↔
          PatternTape.matchesBefore hits 0 x j.val := by
        unfold PatternTape.matchesBefore
        have hx (i : Fin s) : y (hits i) = x (hits i) :=
          insert_outside _ _ _ _ (fun he => Set.disjoint_left.mp hh ⟨i, rfl⟩ he)
        simp only [hx]
      change _ = (if j.val ≤ s then
        decide (PatternTape.matchesBefore hits 0 y j.val) else false)
      have hb : decide (PatternTape.matchesBefore hits 0 y j.val) =
          decide (PatternTape.matchesBefore hits 0 x j.val) := by
        exact Bool.eq_iff_iff.mpr ((iff_of_eq decide_eq_true_eq).trans
          (he.trans (iff_of_eq decide_eq_true_eq).symm))
      rw [hb]
    · exact (insert_outside _ _ _ _ hw').trans
        (((insert_outside work y _ k hw').trans (insert_outside _ _ _ _ ho)).symm)

private theorem copy_allowed {n s : ℕ} (hits : Register n s) (work : Register n (s + 1))
    (out : Register n s) (hd : Disjoint (Set.range hits) (Set.range work))
    (hh : Disjoint (Set.range hits) (Set.range out))
    (hw : Disjoint (Set.range work) (Set.range out)) :
    BitCopyTape.Allowed (.prefixCarry work) hits out := by
  refine ⟨hh, ?_⟩
  intro i p hp
  obtain rfl := Option.some.inj hp
  exact ⟨fun he => Set.disjoint_left.mp hd ⟨i, he.symm⟩ ⟨i.castSucc, rfl⟩,
    fun he => Set.disjoint_left.mp hw ⟨i.castSucc, rfl⟩ he⟩

theorem word_legal {n s : ℕ} (hits : Register n s) (work : Register n (s + 1))
    (out : Register n s) (hd : Disjoint (Set.range hits) (Set.range work))
    (hh : Disjoint (Set.range hits) (Set.range out))
    (hw : Disjoint (Set.range work) (Set.range out)) :
    reflectionLegal ((word hits work out).map denote) := by
  have hf := PatternTape.prepare_legal hits work hd 0
  simp only [word, List.map_append, reflectionLegal_append, adjoint_denote]
  exact ⟨⟨hf, BitCopyTape.word_legal _ _ _ (copy_allowed hits work out hd hh hw)⟩,
    reflectionAdjoint_legal _ hf⟩

/-- Run the emitted one-hot canonical decoder on arbitrary dirty
answer flags, with the prefix bank returned to its input zeros. -/
theorem word_correct {n s : ℕ} (hits : Register n s) (work : Register n (s + 1))
    (out : Register n s)
    (hd : Disjoint (Set.range hits) (Set.range work))
    (hh : Disjoint (Set.range hits) (Set.range out))
    (hw : Disjoint (Set.range work) (Set.range out))
    (x : Reg n) (hz : ∀ i, x (work i) = false) :
    FixedGates.run (word hits work out) (Ket x) =
      Ket (insert out x (fun i => x (out i) ^^ chosen hits x i)) := by
  let y := insert out x (fun i => x (out i) ^^ chosen hits x i)
  have hc := copy_allowed hits work out hd hh hw
  have hy (i : Fin (s + 1)) : y (work i) = false :=
    (insert_outside _ _ _ _ (fun he => Set.disjoint_left.mp hw ⟨i, rfl⟩ he)).trans (hz i)
  unfold word
  rw [FixedGates.run_append, FixedGates.run_append, PatternTape.prepare_correct hits work hd _ _ hz,
    BitCopyTape.word_correct _ _ _ hc]
  simp only [BitCopyTape.Mode.control]
  rw [frame_update hits work out hd hh hw, ← PatternTape.prepare_correct hits work hd _ y hy, run_adjoint _ (PatternTape.prepare_legal hits work hd _)]

theorem word_length {n s : ℕ} (hits : Register n s) (work : Register n (s + 1))
    (out : Register n s) (hd : Disjoint (Set.range hits) (Set.range work)) :
    (word hits work out).length ≤ 49 * s + 2 := by
  have h₁ := PatternTape.prepare_length hits work hd 0
  have h₂ := BitCopyTape.word_length_bound (.prefixCarry work) hits out
  simp only [word, List.length_append, FixedGates.adjoint, List.length_map, List.length_reverse]
  omega

end QuantumAlgorithmResearch.QlsParallelDepth.FirstSlotTape
