module

public import QuantumAlgorithmResearch.QlsParallelDepth.SlotTag
public import QuantumAlgorithmResearch.QlsParallelDepth.PointFirstSlot
public import QuantumAlgorithmResearch.QlsParallelDepth.QuadratureTape

/-!

The shared-key tag tests the canonical slot with the charged location
oracle. It can enable a physical quadrature phase and erase itself.
-/

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.CanonicalTag

open PhysicalTape RegisterTape

structure Ports (n aw slots : ℕ) where
  first : PointFirstSlot.Ports n aw slots
  tag : SlotTag.Ports n slots

structure Valid {n aw slots : ℕ} (p : Ports n aw slots) : Prop where
  first : PointFirstSlot.Valid p.first
  tag : SlotTag.Valid p.tag
  bank : p.tag.bank = p.first.result
  slotBank : Disjoint (Set.range p.tag.slot) (Set.range p.first.result)
  carryBank : Disjoint (Set.range p.tag.carry) (Set.range p.first.result)
  testBank : p.tag.test ∉ Set.range p.first.result
  tagSource : p.tag.tag ∉ Set.range p.first.source
  tagTarget : p.tag.tag ∉ Set.range p.first.compare.target
  tagScanSlot : p.tag.tag ∉ Set.range p.first.slot
  tagSeen : ∀ i, p.tag.tag ∉ Set.range (p.first.compare.seen i)
  tagDiff : p.tag.tag ∉ Set.range p.first.compare.diff
  tagCompareCarry : p.tag.tag ∉ Set.range p.first.compare.carry
  tagHits : p.tag.tag ∉ Set.range p.first.compare.hits
  tagFirstCarry : p.tag.tag ∉ Set.range p.first.carry

structure Clean {n aw slots : ℕ} (p : Ports n aw slots) (x : Reg n) : Prop where
  first : PointFirstSlot.Clean p.first x
  bank : ∀ i, x (p.first.result i) = false
  carry : ∀ i, x (p.tag.carry i) = false
  test : x p.tag.test = false

/-- The reverse pass clears the one-hot bank, including on duplicate
locations and on input addresses with no matching slot. -/
def tape {n aw slots vw : ℕ} (p : Ports n aw slots) (side : Bool) : Tape n aw slots vw :=
  let f := PointFirstSlot.tape p.first side
  f ++ serial (SlotTag.word p.tag) ++ PhysicalTape.adjoint f

/-- The tag's target is in exactly the canonical entry of the original
sparse row or column. -/
def canonical {n aw slots ticks vw : ℕ} (p : Ports n aw slots)
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (side : Bool) (x : Reg n) : Prop :=
  PointRouting.firstSlot (PointRouting.location D side)
    (load p.first.source x) (load p.first.compare.target x) = some (load p.tag.slot x).toFin

private theorem unchanged {n w : ℕ} {r : Register n w} {c : Fin n}
    (hc : c ∉ Set.range r) (x : Reg n) (b : Bool) (j : Fin w) :
    Function.update x c b (r j) = x (r j) :=
  Function.update_of_ne (fun he => hc ⟨j, he⟩) _ _

private theorem load_unchanged {n w : ℕ} {r : Register n w} {c : Fin n}
    (hc : c ∉ Set.range r) (x : Reg n) (b : Bool) :
    load r (Function.update x c b) = load r x := by
  apply PointSlotTape.load_eq
  intro j
  rw [unchanged hc, PointSlotTape.load_getLsb]

/-- The actual tape copies the canonical-match predicate into a
caller tag and restores every other register. -/
theorem tape_correct {n aw slots vw ticks : ℕ} (p : Ports n aw slots) (h : Valid p)
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (side : Bool)
    (x : Reg n) (hz : Clean p x) :
    PhysicalTape.run D (tape p side) (Ket x) =
      Ket (Function.update x p.tag.tag (x p.tag.tag ^^ decide (canonical p D side x))) := by
  let selected := PointRouting.firstSlot (PointRouting.location D side)
    (load p.first.source x) (load p.first.compare.target x)
  let bank := fun i : Fin (2 ^ slots) => decide (selected = some i)
  let y := insert p.first.result x bank
  let bit := decide (canonical p D side x)
  let b := x p.tag.tag ^^ bit
  let z := Function.update x p.tag.tag b
  have he (i : Fin (2 ^ slots)) :
      (x (p.first.result i) ^^ bank i) = bank i := by rw [hz.bank, Bool.false_xor]
  have hf : PhysicalTape.run D (PointFirstSlot.tape p.first side) (Ket x) = Ket y := by
    rw [PointFirstSlot.tape_correct p.first h.first D side x hz.first]
    change Ket (insert p.first.result x (fun i => x (p.first.result i) ^^ bank i)) = _
    simp only [he]
    rfl
  have hca (i : Fin (slots + 1)) : y (p.tag.carry i) = false :=
    (insert_outside _ _ _ _ (fun hi => Set.disjoint_left.mp h.carryBank ⟨i, rfl⟩ hi)).trans (hz.carry i)
  have hte : y p.tag.test = false := (insert_outside _ _ _ _ h.testBank).trans hz.test
  have ha : load p.tag.slot y = load p.tag.slot x := by
    apply PointSlotTape.load_eq
    intro i
    rw [PointSlotTape.load_getLsb]
    exact insert_outside _ _ _ _ (fun hi => Set.disjoint_left.mp h.slotBank ⟨i, rfl⟩ hi)
  have htag : p.tag.tag ∉ Set.range p.first.result := h.bank ▸ h.tag.tagBank
  have hy : y p.tag.tag = x p.tag.tag := insert_outside _ _ _ _ htag
  have hbank (i : Fin (2 ^ slots)) : y (p.tag.bank i) = bank i := by
    rw [h.bank]
    exact insert_inside _ _ _ _
  have hz' : PointFirstSlot.Clean p.first z :=
    ⟨fun i => (unchanged h.tagScanSlot x b i).trans (hz.first.slot i),
      fun i j => (unchanged (h.tagSeen i) x b j).trans (hz.first.seen i j),
      fun i => (unchanged h.tagDiff x b i).trans (hz.first.diff i),
      fun i => (unchanged h.tagCompareCarry x b i).trans (hz.first.compareCarry i),
      fun i => (unchanged h.tagHits x b i).trans (hz.first.hits i),
      fun i => (unchanged h.tagFirstCarry x b i).trans (hz.first.carry i)⟩
  have hf' : PhysicalTape.run D (PointFirstSlot.tape p.first side) (Ket z) =
      Ket (Function.update y p.tag.tag b) := by
    rw [PointFirstSlot.tape_correct p.first h.first D side z hz',
      show load p.first.source z = load p.first.source x from load_unchanged h.tagSource x b,
      show load p.first.compare.target z = load p.first.compare.target x from load_unchanged h.tagTarget x b]
    have hzb (i : Fin (2 ^ slots)) : z (p.first.result i) = false :=
      (unchanged htag x b i).trans (hz.bank i)
    simp only [hzb, Bool.false_xor]
    congr 1
    change insert p.first.result z bank = Function.update y p.tag.tag b
    funext u
    by_cases hu : u ∈ Set.range p.first.result
    · obtain ⟨i, rfl⟩ := hu
      rw [insert_inside, Function.update_of_ne (fun he' => htag ⟨i, he'⟩)]
      exact (insert_inside _ _ _ _).symm
    · rw [insert_outside _ _ _ _ hu]
      by_cases he' : u = p.tag.tag
      · subst u
        simp [z]
      · rw [Function.update_of_ne he']
        exact (Function.update_of_ne he' _ _).trans (insert_outside _ _ _ _ hu).symm
  rw [tape, PhysicalTape.run_append, PhysicalTape.run_append, hf, run_serial,
    SlotTag.word_correct p.tag h.tag y hca hte, hy, ha, hbank]
  have hb : bank (load p.tag.slot x).toFin = bit := by
    exact congrArg (fun inst : Decidable (canonical p D side x) => @decide _ inst)
      (Subsingleton.elim _ _)
  rw [hb]
  change PhysicalTape.run D (PhysicalTape.adjoint (PointFirstSlot.tape p.first side))
    (Ket (Function.update y p.tag.tag b)) = Ket z
  rw [← hf', TapeLaws.run_rewind D _ (PointFirstSlot.tape_legal p.first h.first side)]

theorem tape_resources {n aw slots vw : ℕ} (p : Ports n aw slots) (side : Bool) :
    let r := resources (PointFirstSlot.tape (vw := vw) p.first side)
    let g := (SlotTag.word p.tag).length
    resources (tape (vw := vw) p side) = (2 * r.1 + g, 2 * r.2.1, 2 * r.2.2 + g) := by
  simp only [tape, resources_append, adjoint_resources, serial_resources, Prod.mk.injEq, Nat.add_zero]
  exact ⟨by omega, by omega, by omega⟩

theorem tape_legal {n aw slots vw : ℕ} (p : Ports n aw slots) (h : Valid p) (side : Bool) :
    (tape (vw := vw) p side).Legal := by
  have hf := PointFirstSlot.tape_legal (vw := vw) p.first h.first side
  simp only [tape, TapeLaws.legal_append]
  exact ⟨⟨hf, TapeLaws.legal_serial _ (SlotTag.word_legal _ h.tag)⟩, TapeLaws.legal_adjoint _ hf⟩

/-- The canonical tag enables a quadrature phase, then the inverse
physical tape removes the tag and its dependent workspace. -/
def phaseTape {n aw slots vw : ℕ} (p : Ports n aw slots) (side : Bool) (sg im anc : Fin n) :
    Tape n aw slots vw :=
  let f := tape p side
  f ++ serial (QuadratureTape.guarded p.tag.tag sg im anc) ++ PhysicalTape.adjoint f

theorem phaseTape_correct {n aw slots vw ticks : ℕ} (p : Ports n aw slots) (h : Valid p)
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (side : Bool) (sg im anc : Fin n)
    (hsg : p.tag.tag ≠ sg) (him : p.tag.tag ≠ im) (ha : p.tag.tag ≠ anc)
    (hsa : sg ≠ anc) (hia : im ≠ anc) (x : Reg n) (hz : Clean p x)
    (hzero : x p.tag.tag = false) (hanc : x anc = false) :
    PhysicalTape.run D (phaseTape p side sg im anc) (Ket x) =
      (if canonical p D side x then QuadratureTape.bitsPhase (x sg) (x im) else 1) • Ket x := by
  let f := tape (vw := vw) p side
  let b := decide (canonical p D side x)
  let y := Function.update x p.tag.tag b
  have hf : PhysicalTape.run D f (Ket x) = Ket y := by
    rw [tape_correct p h D side x hz, hzero, Bool.false_xor]
  have hsg' : y sg = x sg := Function.update_of_ne hsg.symm _ _
  have him' : y im = x im := Function.update_of_ne him.symm _ _
  have hanc' : y anc = false := (Function.update_of_ne ha.symm _ _).trans hanc
  have hy : y p.tag.tag = b := Function.update_self _ _ _
  change PhysicalTape.run D (f ++ serial (QuadratureTape.guarded p.tag.tag sg im anc) ++
    PhysicalTape.adjoint f) (Ket x) = _
  rw [PhysicalTape.run_append, PhysicalTape.run_append, hf, run_serial,
    QuadratureTape.guarded_correct _ _ _ _ hsg him ha hsa hia y hanc', hsg', him', hy]
  have hs (c : ℂ) : PhysicalTape.run D (PhysicalTape.adjoint f) (c • Ket y) =
      c • PhysicalTape.run D (PhysicalTape.adjoint f) (Ket y) := by
    simp only [PhysicalTape.run_matrix, ApplyGate, Matrix.mulVec_smul]
  rw [hs, ← hf, TapeLaws.run_rewind D f (tape_legal p h side)]
  by_cases hc : canonical p D side x <;> simp [b, hc]

theorem phaseTape_resources {n aw slots vw : ℕ} (p : Ports n aw slots) (side : Bool)
    (sg im anc : Fin n) :
    let r := resources (tape (vw := vw) p side)
    resources (phaseTape (vw := vw) p side sg im anc) =
      (2 * r.1 + 66, 2 * r.2.1, 2 * r.2.2 + 66) := by
  have hg : (QuadratureTape.guarded p.tag.tag sg im anc).length = 66 := rfl
  simp only [phaseTape, resources_append, adjoint_resources, serial_resources, Prod.mk.injEq, Nat.add_zero, hg]
  exact ⟨by omega, by omega, by omega⟩

end QuantumAlgorithmResearch.QlsParallelDepth.CanonicalTag
