module

public import QuantumAlgorithmResearch.QlsParallelDepth.PointSlotTape
public import QuantumAlgorithmResearch.QlsParallelDepth.EqualityBank
public import QuantumAlgorithmResearch.QlsParallelDepth.FirstSlotTape
public import QuantumAlgorithmResearch.QlsParallelDepth.TapeLaws

/-!

The canonical slot decoder consumes the original row or column location
oracle. Its working banks are prepared, used, and uncomputed by one
charged physical tape.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.PointFirstSlot

open PhysicalTape RegisterTape

structure Ports (n aw slots : ℕ) where
  source : Register n aw
  slot : Register n slots
  compare : EqualityBank.Ports n aw (2 ^ slots)
  carry : Register n (2 ^ slots + 1)
  result : Register n (2 ^ slots)

/-- Every recorded reply is independent, and the output survives the
reverse scan and its equality calculation. -/
structure Valid {n aw slots : ℕ} (p : Ports n aw slots) : Prop where
  query : ∀ i, PortsDisjoint p.source p.slot (p.compare.seen i)
  compare : EqualityBank.Valid p.compare
  hitCarry : Disjoint (Set.range p.compare.hits) (Set.range p.carry)
  hitOut : Disjoint (Set.range p.compare.hits) (Set.range p.result)
  carryOut : Disjoint (Set.range p.carry) (Set.range p.result)
  seenPair : ∀ i j, i ≠ j → Disjoint (Set.range (p.compare.seen i)) (Set.range (p.compare.seen j))
  seenTarget : ∀ i, Disjoint (Set.range (p.compare.seen i)) (Set.range p.compare.target)
  seenCarry : ∀ i, Disjoint (Set.range (p.compare.seen i)) (Set.range p.carry)
  seenOut : ∀ i, Disjoint (Set.range (p.compare.seen i)) (Set.range p.result)
  sourceOut : Disjoint (Set.range p.source) (Set.range p.result)
  slotOut : Disjoint (Set.range p.slot) (Set.range p.result)
  targetOut : Disjoint (Set.range p.compare.target) (Set.range p.result)
  diffOut : Disjoint (Set.range p.compare.diff) (Set.range p.result)
  compareCarryOut : Disjoint (Set.range p.compare.carry) (Set.range p.result)
  seenCompareCarry : ∀ i, Disjoint (Set.range (p.compare.seen i)) (Set.range p.compare.carry)

structure Clean {n aw slots : ℕ} (p : Ports n aw slots) (x : Reg n) : Prop where
  slot : ∀ i, x (p.slot i) = false
  seen : ∀ i j, x (p.compare.seen i j) = false
  diff : ∀ i, x (p.compare.diff i) = false
  compareCarry : ∀ i, x (p.compare.carry i) = false
  hits : ∀ i, x (p.compare.hits i) = false
  carry : ∀ i, x (p.carry i) = false

def visits {n aw slots : ℕ} (p : Ports n aw slots) :
    List (Fin (2 ^ slots) × Register n aw) :=
  (List.finRange (2 ^ slots)).map (fun i => (i, p.compare.seen i))

def prepare {n aw slots vw : ℕ} (p : Ports n aw slots) (side : Bool) : Tape n aw slots vw :=
  PointSlotTape.scan side p.source p.slot (visits p) ++ serial (EqualityBank.word p.compare)

def tape {n aw slots vw : ℕ} (p : Ports n aw slots) (side : Bool) : Tape n aw slots vw :=
  let f := prepare p side
  f ++ serial (FirstSlotTape.word p.compare.hits p.carry p.result) ++ PhysicalTape.adjoint f

private theorem off {n a b : ℕ} {r : Register n a} {s : Register n b}
    (h : Disjoint (Set.range r) (Set.range s)) (i : Fin b) : s i ∉ Set.range r :=
  fun he => Set.disjoint_left.mp h he ⟨i, rfl⟩

private noncomputable def observed {n aw slots vw ticks : ℕ}
    (p : Ports n aw slots) (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (side : Bool) (x : Reg n) : Reg n :=
  (visits p).foldl (fun y (i, target) =>
    toggle target (PointRouting.location D side (load p.source x, i)) y) x

private theorem fold_off {n aw s : ℕ} (seen : Fin s → Register n aw)
    (answer : Fin s → BitVec aw) (xs : List (Fin s)) (x : Reg n) (u : Fin n)
    (h : ∀ i ∈ xs, u ∉ Set.range (seen i)) :
    ((xs.map (fun i => (i, seen i))).foldl (fun y (i, target) => toggle target (answer i) y) x) u =
      x u := by
  induction xs generalizing x with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [ih _ (fun j hj => h j (List.mem_cons_of_mem _ hj)), toggle_off _ _ _ _ (h i List.mem_cons_self)]

private theorem fold_on {n aw s : ℕ} (seen : Fin s → Register n aw)
    (answer : Fin s → BitVec aw) (xs : List (Fin s)) (x : Reg n)
    (hp : ∀ i j, i ≠ j → Disjoint (Set.range (seen i)) (Set.range (seen j)))
    (hn : xs.Nodup) (i : Fin s) (j : Fin aw) :
    ((xs.map (fun k => (k, seen k))).foldl (fun y (k, target) => toggle target (answer k) y) x)
      (seen i j) = if i ∈ xs then x (seen i j) ^^ (answer i).getLsb j else x (seen i j) := by
  induction xs generalizing x with
  | nil => simp
  | cons k xs ih =>
    obtain ⟨hmiss, ht⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons, List.foldl_cons]
    rw [ih _ ht]
    by_cases he : i = k
    · subst k
      simp [hmiss, toggle_at]
    · rw [toggle_off _ _ _ _ (off (hp k i (Ne.symm he)) j)]
      simp [he]

private theorem observed_off {n aw slots vw ticks : ℕ}
    (p : Ports n aw slots) (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (side : Bool) (x : Reg n) (u : Fin n) (h : ∀ i, u ∉ Set.range (p.compare.seen i)) :
    observed p D side x u = x u := by
  unfold observed visits
  exact fold_off p.compare.seen (fun i => PointRouting.location D side (load p.source x, i))
    (List.finRange (2 ^ slots)) x u (fun i _ => h i)

private theorem observed_on {n aw slots vw ticks : ℕ}
    (p : Ports n aw slots) (h : Valid p) (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (side : Bool) (x : Reg n) (hz : Clean p x) (i : Fin (2 ^ slots)) (j : Fin aw) :
    observed p D side x (p.compare.seen i j) =
      (PointRouting.location D side (load p.source x, i)).getLsb j := by
  unfold observed visits
  rw [fold_on p.compare.seen (fun k => PointRouting.location D side (load p.source x, k))
    (List.finRange (2 ^ slots)) x h.seenPair (List.nodup_finRange _) i j]
  simp [hz.seen]

private noncomputable def snapshot {n aw slots vw ticks : ℕ}
    (p : Ports n aw slots) (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (side : Bool) (x : Reg n) : Reg n :=
  let y := observed p D side x
  insert p.compare.hits y (fun i => y (p.compare.hits i) ^^ decide (EqualityBank.equalAddresses p.compare y i))

private theorem prepare_correct {n aw slots vw ticks : ℕ}
    (p : Ports n aw slots) (h : Valid p) (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (side : Bool) (x : Reg n) (hz : Clean p x) :
    PhysicalTape.run D (prepare p side) (Ket x) = Ket (snapshot p D side x) := by
  have hv : ∀ v ∈ visits p, PortsDisjoint p.source p.slot v.2 := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    exact h.query i
  rw [prepare, PhysicalTape.run_append, PointSlotTape.scan_correct D side p.source p.slot _ hv _ hz.slot,
    run_serial]
  change FixedGates.run (EqualityBank.word p.compare) (Ket (observed p D side x)) = _
  exact EqualityBank.word_correct p.compare h.compare _ (fun j =>
    (observed_off p D side x _ (fun i => off (h.compare.2.1 i) j)).trans (hz.diff j))
    (fun j => (observed_off p D side x _ (fun i => off (h.seenCompareCarry i) j)).trans (hz.compareCarry j))

private theorem snapshot_hit {n aw slots vw ticks : ℕ}
    (p : Ports n aw slots) (h : Valid p) (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (side : Bool) (x : Reg n) (hz : Clean p x) (i : Fin (2 ^ slots)) :
    snapshot p D side x (p.compare.hits i) =
      (PointRouting.location D side (load p.source x, i) == load p.compare.target x) := by
  let y := observed p D side x
  have hh : y (p.compare.hits i) = false :=
    (observed_off p D side x _ (fun k => off (h.compare.2.2.2.2.1 k) i)).trans (hz.hits i)
  have hm : EqualityBank.equalAddresses p.compare y i ↔
      load p.compare.target x = PointRouting.location D side (load p.source x, i) := by
    unfold EqualityBank.equalAddresses
    have ht : restrict p.compare.target y = restrict p.compare.target x :=
      funext (fun j => observed_off p D side x _ (fun k => off (h.seenTarget k) j))
    rw [ht]
    constructor
    · intro he
      apply PointSlotTape.load_eq
      intro j
      exact (congrFun he j).trans (observed_on p h D side x hz i j)
    · intro he
      funext j
      rw [restrict, restrict, ← PointSlotTape.load_getLsb p.compare.target x j, he]
      exact (observed_on p h D side x hz i j).symm
  unfold snapshot
  rw [insert_inside]
  change (y (p.compare.hits i) ^^ decide (EqualityBank.equalAddresses p.compare y i)) = _
  rw [hh, Bool.false_xor]
  apply Bool.eq_iff_iff.mpr
  exact (iff_of_eq decide_eq_true_eq).trans (hm.trans (eq_comm.trans beq_iff_eq.symm))

/-- The original tape and the compare bank produce the same canonical
selection as the logical router for every live endpoint and neighbor. -/
private theorem select_bit {n aw slots vw ticks : ℕ}
    (p : Ports n aw slots) (h : Valid p) (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (side : Bool) (x : Reg n) (hz : Clean p x) (i : Fin (2 ^ slots)) :
    FirstSlotTape.chosen p.compare.hits (snapshot p D side x) i = true ↔
      PointRouting.firstSlot (PointRouting.location D side) (load p.source x) (load p.compare.target x) =
        some i :=
  FirstSlotTape.chosen_pointSlot _ _ _ _ _ (snapshot_hit p h D side x hz) i

private theorem live_visits {n aw slots : ℕ} (p : Ports n aw slots) (h : Valid p) :
    ∀ v ∈ visits p, PortsDisjoint p.source p.slot v.2 := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
  exact h.query i

private theorem prepare_legal {n aw slots vw : ℕ} (p : Ports n aw slots) (h : Valid p) (side : Bool) :
    (prepare (vw := vw) p side).Legal :=
  TapeLaws.legal_append _ _ |>.mpr ⟨PointSlotTape.scan_legal _ _ _ _ (live_visits p h),
    TapeLaws.legal_serial _ (EqualityBank.word_legal _ h.compare)⟩

private theorem snapshot_read {n aw slots vw ticks : ℕ}
    (p : Ports n aw slots) (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (side : Bool) (x : Reg n) (u : Fin n) (hh : u ∉ Set.range p.compare.hits)
    (hs : ∀ i, u ∉ Set.range (p.compare.seen i)) :
    snapshot p D side x u = x u := by
  unfold snapshot
  rw [insert_outside _ _ _ _ hh, observed_off p D side x u hs]

private theorem insert_read {n aw slots w : ℕ} (p : Ports n aw slots) (q : Register n w)
    (h : Disjoint (Set.range q) (Set.range p.result)) (x : Reg n)
    (f : Fin (2 ^ slots) → Bool) (i : Fin w) :
    insert p.result x f (q i) = x (q i) :=
  insert_outside _ _ _ _ (off h.symm i)

private theorem load_result {n aw slots : ℕ} (p : Ports n aw slots) (h : Valid p)
    (x : Reg n) (f : Fin (2 ^ slots) → Bool) :
    load p.source (insert p.result x f) = load p.source x := by
  apply PointSlotTape.load_eq
  intro j
  rw [PointSlotTape.load_getLsb, insert_read p p.source h.sourceOut]

private theorem snapshot_insert {n aw slots vw ticks : ℕ}
    (p : Ports n aw slots) (h : Valid p) (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (side : Bool) (x : Reg n) (f : Fin (2 ^ slots) → Bool)
    (hz : Clean p x) (hz' : Clean p (insert p.result x f)) :
    snapshot p D side (insert p.result x f) = insert p.result (snapshot p D side x) f := by
  let y := insert p.result x f
  funext u
  by_cases hou : u ∈ Set.range p.result
  · obtain ⟨i, rfl⟩ := hou
    rw [snapshot_read p D side _ _ (off h.hitOut i) (fun k => off (h.seenOut k) i), insert_inside,
      insert_inside]
  · rw [insert_outside _ _ _ _ hou]
    change snapshot p D side y u = _
    by_cases hhu : u ∈ Set.range p.compare.hits
    · obtain ⟨i, rfl⟩ := hhu
      rw [snapshot_hit p h D side y hz', snapshot_hit p h D side x hz]
      rw [show load p.source y = load p.source x from load_result p h x f]
      rw [show load p.compare.target y = load p.compare.target x from by
        apply PointSlotTape.load_eq
        intro j
        rw [PointSlotTape.load_getLsb]
        exact insert_read p p.compare.target h.targetOut x f j]
    · by_cases hsu : ∃ k, u ∈ Set.range (p.compare.seen k)
      · obtain ⟨k, j, rfl⟩ := hsu
        unfold snapshot
        rw [insert_outside _ _ _ _ hhu, insert_outside _ _ _ _ hhu,
          observed_on p h D side y hz', observed_on p h D side x hz,
          show load p.source y = load p.source x from load_result p h x f]
      · rw [snapshot_read p D side y _ hhu (fun k hk => hsu ⟨k, hk⟩),
          snapshot_read p D side x _ hhu (fun k hk => hsu ⟨k, hk⟩)]
        exact insert_outside _ _ _ _ hou

private theorem clean_insert {n aw slots : ℕ} (p : Ports n aw slots) (h : Valid p) (x : Reg n)
    (f : Fin (2 ^ slots) → Bool) (hz : Clean p x) :
    Clean p (insert p.result x f) :=
  ⟨fun i => (insert_read p p.slot h.slotOut x f i).trans (hz.slot i),
    fun k i => (insert_read p (p.compare.seen k) (h.seenOut k) x f i).trans (hz.seen k i),
    fun i => (insert_read p p.compare.diff h.diffOut x f i).trans (hz.diff i),
    fun i => (insert_read p p.compare.carry h.compareCarryOut x f i).trans (hz.compareCarry i),
    fun i => (insert_read p p.compare.hits h.hitOut x f i).trans (hz.hits i),
    fun i => (insert_read p p.carry h.carryOut x f i).trans (hz.carry i)⟩

/-- On each input basis state the reverse charged scan erases all scratch.
Only the one-hot answer bank changes, by XOR with the logical first slot. -/
theorem tape_correct {n aw slots vw ticks : ℕ}
    (p : Ports n aw slots) (h : Valid p) (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (side : Bool) (x : Reg n) (hz : Clean p x) :
    PhysicalTape.run D (tape p side) (Ket x) =
      Ket (insert p.result x (fun i => x (p.result i) ^^
        decide (PointRouting.firstSlot (PointRouting.location D side)
          (load p.source x) (load p.compare.target x) = some i))) := by
  let y := snapshot p D side x
  let f := fun i => x (p.result i) ^^ decide (PointRouting.firstSlot (PointRouting.location D side)
    (load p.source x) (load p.compare.target x) = some i)
  have hc (j : Fin (2 ^ slots + 1)) : y (p.carry j) = false :=
    (snapshot_read p D side x _ (off h.hitCarry j) (fun k => off (h.seenCarry k) j)).trans (hz.carry j)
  have hf (i : Fin (2 ^ slots)) :
      (y (p.result i) ^^ FirstSlotTape.chosen p.compare.hits y i) = f i := by
    have hy := snapshot_read p D side x _ (off h.hitOut i) (fun k => off (h.seenOut k) i)
    have he : FirstSlotTape.chosen p.compare.hits y i = decide
        (PointRouting.firstSlot (PointRouting.location D side) (load p.source x)
          (load p.compare.target x) = some i) :=
      Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using select_bit p h D side x hz i)
    change (snapshot p D side x (p.result i) ^^ FirstSlotTape.chosen p.compare.hits y i) = _
    rw [hy, he]
  unfold tape
  rw [PhysicalTape.run_append, PhysicalTape.run_append, prepare_correct p h D side x hz,
    run_serial, FirstSlotTape.word_correct _ _ _ h.hitCarry h.hitOut h.carryOut _ hc]
  change PhysicalTape.run D (PhysicalTape.adjoint (prepare p side)) (Ket (insert p.result y _)) =
    Ket (insert p.result x f)
  simp only [hf]
  have hc' := clean_insert p h x f hz
  rw [← snapshot_insert p h D side x f hz hc', ← prepare_correct p h D side _ hc',
    TapeLaws.run_rewind D _ (prepare_legal p h side)]

theorem tape_legal {n aw slots vw : ℕ} (p : Ports n aw slots) (h : Valid p) (side : Bool) :
    (tape (vw := vw) p side).Legal := by
  have hp := prepare_legal (vw := vw) p h side
  simp only [tape, TapeLaws.legal_append]
  exact ⟨⟨hp, TapeLaws.legal_serial _ (FirstSlotTape.word_legal _ _ _ h.hitCarry h.hitOut h.carryOut)⟩,
    TapeLaws.legal_adjoint _ hp⟩

/-- Every instance uses the same fixed resource bounds. The exact query
count includes both passes of the original row or column oracle. -/
theorem tape_resources {n aw slots vw : ℕ} (p : Ports n aw slots) (h : Valid p) (side : Bool) :
    let r := resources (tape (vw := vw) p side)
    let s := 2 ^ slots
    r.1 ≤ 2 * ((2 * slots) * s + (38 * aw + 3) * s) + (49 * s + 2) ∧
      r.2.1 = 2 * s ∧
      r.2.2 ≤ 2 * ((2 * slots + 1) * s + (38 * aw + 3) * s) + (49 * s + 2) := by
  have hv : (visits p).length = 2 ^ slots := by simp [visits]
  have hq := PointSlotTape.scan_queries (vw := vw) side p.source p.slot (visits p)
  have hb := PointSlotTape.scan_bounds (vw := vw) side p.source p.slot (visits p)
  rw [hv] at hq hb
  have he := EqualityBank.word_length p.compare h.compare
  have hs := FirstSlotTape.word_length p.compare.hits p.carry p.result h.hitCarry
  simp only [tape, adjoint_resources, prepare, resources_append, serial_resources, hq, Nat.add_zero]
  obtain ⟨hg, hd⟩ := hb
  exact ⟨by omega, by omega, by omega⟩

end QuantumAlgorithmResearch.QlsParallelDepth.PointFirstSlot
