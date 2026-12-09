module

public import QuantumAlgorithmResearch.QlsParallelDepth.PointSlotTape
public import QuantumAlgorithmResearch.QlsParallelDepth.PatternTape

/-!

Index a physical one-hot bank with a live slot address and XOR the
result into the shared-key tag. Each candidate uses a literal pattern.
-/

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.SlotTag

open PhysicalTape FixedGates

structure Ports (n slots : ℕ) where
  slot : Register n slots
  bank : Register n (2 ^ slots)
  carry : Register n (slots + 1)
  test : Fin n
  tag : Fin n

structure Valid {n slots : ℕ} (p : Ports n slots) : Prop where
  slotCarry : Disjoint (Set.range p.slot) (Set.range p.carry)
  testSlot : p.test ∉ Set.range p.slot
  testCarry : p.test ∉ Set.range p.carry
  testBank : p.test ∉ Set.range p.bank
  tagSlot : p.tag ∉ Set.range p.slot
  tagCarry : p.tag ∉ Set.range p.carry
  tagBank : p.tag ∉ Set.range p.bank
  testTag : p.test ≠ p.tag

/-- One candidate costs only a pattern evaluation, a compiled Toffoli,
and a second evaluation to erase the pattern flag. -/
def cell {n slots : ℕ} (p : Ports n slots) (i : Fin (2 ^ slots)) : List (Gate n) :=
  let check := PatternTape.word p.slot p.carry (BitVec.ofFin i) p.test
  check ++ toffoli p.test (p.bank i) p.tag ++ check

def cells {n slots : ℕ} (p : Ports n slots) : List (Fin (2 ^ slots)) → List (Gate n)
  | [] => []
  | i :: xs => cell p i ++ cells p xs

def word {n slots : ℕ} (p : Ports n slots) : List (Gate n) :=
  cells p (List.finRange (2 ^ slots))

private theorem address_test {n slots : ℕ} (p : Ports n slots) (x : Reg n) (i : Fin (2 ^ slots)) :
    PatternTape.matchesBefore p.slot (BitVec.ofFin i) x slots ↔ (load p.slot x).toFin = i := by
  constructor
  · intro h
    have he := PointSlotTape.load_eq p.slot x (BitVec.ofFin i) (fun j => h j j.isLt)
    rw [he]
  · intro h j _
    rw [← PointSlotTape.load_getLsb p.slot x j]
    have he := congrArg BitVec.ofFin h
    rw [← he]

private theorem load_update {n slots : ℕ} (p : Ports n slots) (x : Reg n) (u : Fin n) (b : Bool)
    (h : u ∉ Set.range p.slot) :
    load p.slot (Function.update x u b) = load p.slot x := by
  apply PointSlotTape.load_eq
  intro j
  rw [PointSlotTape.load_getLsb, Function.update_of_ne (fun he => h ⟨j, he⟩)]

private theorem cell_action {n slots : ℕ} (p : Ports n slots) (h : Valid p)
    (i : Fin (2 ^ slots)) (x : Reg n) (hz : ∀ j, x (p.carry j) = false) (ht : x p.test = false) :
    FixedGates.run (cell p i) (Ket x) =
      Ket (Function.update x p.tag (x p.tag ^^ (decide ((load p.slot x).toFin = i) && x (p.bank i)))) := by
  let b := decide ((load p.slot x).toFin = i)
  let y := Function.update x p.test b
  let z := Function.update y p.tag (x p.tag ^^ (b && x (p.bank i)))
  have hcb : p.test ≠ p.bank i := fun he => h.testBank ⟨i, he.symm⟩
  have hb : p.bank i ≠ p.tag := fun he => h.tagBank ⟨i, he⟩
  have hyt : y p.test = b := Function.update_self _ _ _
  have hyb : y (p.bank i) = x (p.bank i) := Function.update_of_ne hcb.symm _ _
  have hyo : y p.tag = x p.tag := Function.update_of_ne h.testTag.symm _ _
  have hz' (j : Fin (slots + 1)) : z (p.carry j) = false := by
    dsimp only [z, y]
    rw [Function.update_of_ne (fun he => h.tagCarry ⟨j, he⟩),
      Function.update_of_ne (fun he => h.testCarry ⟨j, he⟩), hz]
  have hzt : z p.test = b := (Function.update_of_ne h.testTag _ _).trans hyt
  have hload : load p.slot z = load p.slot x :=
    (load_update p y p.tag _ h.tagSlot).trans (load_update p x p.test b h.testSlot)
  rw [cell, FixedGates.run_append, FixedGates.run_append,
    PatternTape.word_correct p.slot p.carry h.slotCarry _ p.test h.testSlot h.testCarry x hz,
    ht, Bool.false_xor]
  simp only [address_test]
  change FixedGates.run _ (FixedGates.run _ (Ket y)) = _
  rw [PatternTape.toffoli_action _ _ _ hcb h.testTag hb, hyt, hyb, hyo]
  change FixedGates.run _ (Ket z) = _
  rw [PatternTape.word_correct p.slot p.carry h.slotCarry _ p.test h.testSlot h.testCarry z hz',
    hzt]
  simp only [address_test, hload]
  change Ket (Function.update z p.test (b ^^ b)) = _
  rw [Bool.xor_self]
  congr 1
  dsimp only [z, y, b]
  rw [Function.update_comm h.testTag.symm, Function.update_idem, ← ht, Function.update_eq_self]

private theorem cells_correct {n slots : ℕ} (p : Ports n slots) (h : Valid p)
    (xs : List (Fin (2 ^ slots))) (hn : xs.Nodup) (x : Reg n)
    (hz : ∀ j, x (p.carry j) = false) (ht : x p.test = false) :
    FixedGates.run (cells p xs) (Ket x) =
      Ket (Function.update x p.tag
        (x p.tag ^^ (if (load p.slot x).toFin ∈ xs then x (p.bank (load p.slot x).toFin) else false))) := by
  induction xs generalizing x with
  | nil => simp [cells, FixedGates.run, reflectionCompile]
  | cons i xs ih =>
    obtain ⟨hmiss, hnd⟩ := List.nodup_cons.mp hn
    let addr := (load p.slot x).toFin
    let y := Function.update x p.tag (x p.tag ^^ (decide (addr = i) && x (p.bank i)))
    have hyz (j : Fin (slots + 1)) : y (p.carry j) = false :=
      (Function.update_of_ne (fun he => h.tagCarry ⟨j, he⟩) _ _).trans (hz j)
    have hyt : y p.test = false := (Function.update_of_ne h.testTag _ _).trans ht
    have hya : load p.slot y = load p.slot x := load_update p x p.tag _ h.tagSlot
    have hyb (j : Fin (2 ^ slots)) : y (p.bank j) = x (p.bank j) :=
      Function.update_of_ne (fun he => h.tagBank ⟨j, he⟩) _ _
    rw [cells, FixedGates.run_append, cell_action p h i x hz ht]
    change FixedGates.run (cells p xs) (Ket y) = _
    rw [ih hnd y hyz hyt, hya, hyb]
    congr 1
    dsimp only [y]
    rw [Function.update_self, Function.update_idem]
    by_cases he : (load p.slot x).toFin = i
    · simp [addr, he, hmiss]
    · simp [addr, he]

/-- Tag exactly the entry at the original live slot address. The tag can
be dirty and no other wire changes. -/
theorem word_correct {n slots : ℕ} (p : Ports n slots) (h : Valid p) (x : Reg n)
    (hz : ∀ j, x (p.carry j) = false) (ht : x p.test = false) :
    FixedGates.run (word p) (Ket x) =
      Ket (Function.update x p.tag (x p.tag ^^ x (p.bank (load p.slot x).toFin))) := by
  rw [word, cells_correct p h _ (List.nodup_finRange _) x hz ht]
  simp

theorem word_legal {n slots : ℕ} (p : Ports n slots) (h : Valid p) :
    reflectionLegal ((word p).map denote) := by
  have hl (xs : List (Fin (2 ^ slots))) : reflectionLegal ((cells p xs).map denote) := by
    induction xs with
    | nil => simp [cells, reflectionLegal]
    | cons i xs ih =>
      have hc := PatternTape.word_legal p.slot p.carry (BitVec.ofFin i) p.test h.slotCarry h.testCarry
      have hcb : p.test ≠ p.bank i := fun he => h.testBank ⟨i, he.symm⟩
      have hb : p.bank i ≠ p.tag := fun he => h.tagBank ⟨i, he⟩
      simp only [cells, cell, List.map_append, reflectionLegal_append, toffoli_denote]
      exact ⟨⟨⟨hc, toffoliLocalSteps_legal _ _ _ hcb h.testTag hb⟩, hc⟩, ih⟩
  exact hl _

theorem word_length {n slots : ℕ} (p : Ports n slots) (h : Valid p) :
    (word p).length ≤ (68 * slots + 21) * 2 ^ slots := by
  have hc (xs : List (Fin (2 ^ slots))) :
      (cells p xs).length ≤ (68 * slots + 21) * xs.length := by
    induction xs with
    | nil => simp [cells]
    | cons i xs ih =>
      have hi := PatternTape.word_length p.slot p.carry (BitVec.ofFin i) p.test h.slotCarry
      have hw : (toffoli p.test (p.bank i) p.tag).length = 15 := rfl
      simp only [cells, cell, List.length_append, List.length_cons, hw, Nat.mul_succ]
      omega
  simpa only [word, List.length_finRange] using hc (List.finRange (2 ^ slots))

end QuantumAlgorithmResearch.QlsParallelDepth.SlotTag
