module

public import QuantumAlgorithmResearch.QlsParallelDepth.TapeLaws

/-!

An original sparse location call on one publicly enumerated slot.
The slot bits are set and cleared by explicit Pauli gates, leaving
one charged original row or column oracle instruction.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.PointSlotTape

open PhysicalTape

private theorem sum_bits (w z : ℕ) (h : z < 2 ^ w) :
    (∑ i : Fin w, if z.testBit i.val then 2 ^ i.val else 0) = z := by
  induction w generalizing z with
  | zero =>
    have hz : z = 0 := by simpa using h
    simp [hz]
  | succ w ih =>
    have hh : z / 2 < 2 ^ w := by
      rw [pow_succ] at h
      exact (Nat.div_lt_iff_lt_mul (by decide)).2 h
    rw [Fin.sum_univ_succ]
    have he : (∑ i : Fin w, if z.testBit i.succ.val then 2 ^ i.succ.val else 0) =
        (∑ i : Fin w, (if (z / 2).testBit i.val then 2 ^ i.val else 0) * 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.val_succ, Nat.testBit_add_one, pow_succ, ite_mul, zero_mul]
    rw [he, ← Finset.sum_mul, ih _ hh, Fin.val_zero, pow_zero, Nat.testBit_zero]
    have hm := Nat.mod_add_div z 2
    rcases Nat.mod_two_eq_zero_or_one z with h₀ | h₁
    · simp [h₀] at hm ⊢
      omega
    · simp [h₁] at hm ⊢
      omega

/-- The port decoder reads the exact little-endian bits of the wire
bank as the original integer argument. -/
theorem load_eq {n w : ℕ} (p : Register n w) (x : Reg n) (z : BitVec w)
    (h : ∀ i, x (p i) = z.getLsb i) : load p x = z := by
  unfold load
  simp_rw [h, BitVec.getLsb]
  rw [sum_bits w z.toNat z.isLt]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt z.isLt]

/-- The raw integer port and the physical register have identical bits. -/
theorem load_getLsb {n w : ℕ} (p : Register n w) (x : Reg n) (i : Fin w) :
    (load p x).getLsb i = x (p i) := by
  let bs := List.ofFn (fun j => x (p j))
  let z := (BitVec.ofBoolListLE bs).setWidth w
  have hz (j : Fin w) : z.getLsb j = x (p j) := by
    change z.getLsbD j.val = x (p j)
    dsimp only [z]
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]
    simp [bs, j.isLt, List.getD_eq_getElem?_getD]
  rw [load_eq p x z (fun j => (hz j).symm), hz]

/-- Emit X only at the one bits of a public slot address. -/
def constantWord {n w : ℕ} (p : Register n w) (z : BitVec w) : List (FixedGates.Gate n) :=
  (List.finRange w).filterMap (fun i => if z.getLsb i then some (.x (p i)) else none)

private theorem x_run {n : ℕ} (i : Fin n) (z : Reg n) :
    FixedGates.run [.x i] (Ket z) = Ket (Function.update z i (!z i)) := by
  change ApplyGate (wireGate n i PauliX) (Ket z) = _
  rw [applyGate_wireGate_ket]
  cases z i <;> simp [PauliX, permMatrix]

private theorem constant_aux {n w : ℕ} (p : Register n w) (z : BitVec w)
    (js : List (Fin w)) (hjs : js.Nodup) (x : Reg n) :
    FixedGates.run (js.filterMap (fun i => if z.getLsb i then some (.x (p i)) else none)) (Ket x) =
      Ket (fun k => if ∃ i ∈ js, p i = k ∧ z.getLsb i = true then !x k else x k) := by
  induction js generalizing x with
  | nil => simp [FixedGates.run, reflectionCompile]
  | cons i js ih =>
    have hn := List.nodup_cons.mp hjs
    have hr (k : Fin n) : (∃ j ∈ i :: js, p j = k ∧ z.getLsb j = true) ↔
        (p i = k ∧ z.getLsb i = true) ∨ ∃ j ∈ js, p j = k ∧ z.getLsb j = true := by
      simp [List.mem_cons, or_and_right, exists_or]
    by_cases hi : z.getLsb i = true
    · simp only [List.filterMap_cons, hi, ite_true]
      rw [show FixedGates.Gate.x (p i) ::
        js.filterMap (fun j => if z.getLsb j then some (.x (p j)) else none) =
        [.x (p i)] ++ js.filterMap (fun j => if z.getLsb j then some (.x (p j)) else none) from rfl,
        FixedGates.run_append, x_run, ih hn.2]
      congr 1
      funext k
      by_cases hk : k = p i
      · subst k
        have he : ¬ (∃ j ∈ js, p j = p i ∧ z.getLsb j = true) := fun ⟨j, hj, hj', _⟩ =>
          hn.1 (p.injective hj' ▸ hj)
        have ha := (hr (p i)).2 (Or.inl ⟨rfl, hi⟩)
        rw [ite_eq_right he, ite_eq_left ha, Function.update_self]
      · rw [Function.update_of_ne hk]
        by_cases ht : ∃ j ∈ js, p j = k ∧ z.getLsb j = true
        · rw [ite_eq_left ht, ite_eq_left ((hr k).2 (Or.inr ht))]
        · have ha : ¬ (∃ j ∈ i :: js, p j = k ∧ z.getLsb j = true) := by
            intro hh
            rcases (hr k).1 hh with hh | hh
            · exact hk hh.1.symm
            · exact ht hh
          rw [ite_eq_right ht, ite_eq_right ha]
    · simp only [List.filterMap_cons, ite_eq_right hi, ih hn.2]
      congr 1
      funext k
      by_cases ht : ∃ j ∈ js, p j = k ∧ z.getLsb j = true
      · rw [ite_eq_left ht, ite_eq_left ((hr k).2 (Or.inr ht))]
      · have ha : ¬ (∃ j ∈ i :: js, p j = k ∧ z.getLsb j = true) := by
          intro hh
          rcases (hr k).1 hh with hh | hh
          · exact hi hh.2
          · exact ht hh
        rw [ite_eq_right ht, ite_eq_right ha]

/-- Constant words toggle the selected wires even for dirty caller
registers, with identity on all other wires. -/
theorem constant_correct {n w : ℕ} (p : Register n w) (z : BitVec w) (x : Reg n) :
    FixedGates.run (constantWord p z) (Ket x) = Ket (toggle p z x) := by
  rw [constantWord, constant_aux p z _ (List.nodup_finRange w)]
  congr 1
  funext k
  by_cases hp : k ∈ Set.range p
  · obtain ⟨i, rfl⟩ := hp
    have he : (∃ j ∈ List.finRange w, p j = p i ∧ z.getLsb j = true) ↔ z.getLsb i = true := by
      constructor
      · rintro ⟨j, _, he, hz⟩
        exact p.injective he ▸ hz
      · intro hz
        exact ⟨i, by simp, rfl, hz⟩
    rw [toggle_at]
    by_cases hz : z.getLsb i = true
    · rw [ite_eq_left (he.mpr hz), hz, Bool.xor_true]
    · rw [ite_eq_right (mt he.mp hz), Bool.eq_false_of_not_eq_true hz, Bool.xor_false]
  · rw [toggle_off _ _ _ _ hp, ite_eq_right (fun ⟨j, _, he, _⟩ => hp ⟨j, he⟩)]

/-- The emitted call always uses an original query, even on an
inactive algebraic branch of later routing. -/
def read {n aw slots vw : ℕ} (side : Bool) (a : Register n aw) (s : Register n slots)
    (t : Register n aw) (k : Fin (2 ^ slots)) : Tape n aw slots vw :=
  let gates := serial (constantWord s (BitVec.ofFin k))
  let q : Read n aw slots vw := if side then Read.col a s t else Read.row a s t
  gates ++ [[.query q]] ++ gates

private theorem load_toggle_other {n a b : ℕ} (i : Register n a) (s : Register n b)
    (h : Disjoint (Set.range i) (Set.range s)) (z : BitVec b) (x : Reg n) :
    load i (toggle s z x) = load i x := by
  unfold load
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [toggle_off _ _ _ _ (fun hj => Set.disjoint_left.mp h ⟨j, rfl⟩ hj)]

private theorem toggle_comm {n a b : ℕ} (i : Register n a) (j : Register n b)
    (h : Disjoint (Set.range i) (Set.range j)) (z : BitVec a) (v : BitVec b) (x : Reg n) :
    toggle i z (toggle j v x) = toggle j v (toggle i z x) := by
  funext k
  by_cases hi : k ∈ Set.range i
  · obtain ⟨s, rfl⟩ := hi
    have hj : i s ∉ Set.range j := fun he => Set.disjoint_left.mp h ⟨s, rfl⟩ he
    rw [toggle_at, toggle_off _ _ _ _ hj, toggle_off _ _ _ _ hj, toggle_at]
  · rw [toggle_off _ _ _ _ hi]
    by_cases hj : k ∈ Set.range j
    · obtain ⟨s, rfl⟩ := hj
      rw [toggle_at, toggle_at, toggle_off _ _ _ _ hi]
    · rw [toggle_off _ _ _ _ hj, toggle_off _ _ _ _ hj, toggle_off _ _ _ _ hi]

/-- The raw basis action reads exactly the designated location into a
dirty answer and returns the shared slot port to zero. -/
theorem read_correct {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (side : Bool) (a : Register n aw) (s : Register n slots) (t : Register n aw)
    (k : Fin (2 ^ slots)) (hp : PortsDisjoint a s t) (x : Reg n)
    (hz : ∀ i, x (s i) = false) :
    PhysicalTape.run D (read (vw := vw) side a s t k) (Ket x) =
      Ket (toggle t (PointRouting.location D side (load a x, k)) x) := by
  let z := BitVec.ofFin k
  let y := toggle s z x
  let q : Read n aw slots vw := if side then Read.col a s t else Read.row a s t
  have ht (i : Fin slots) : y (s i) = z.getLsb i := by
    change toggle s z x (s i) = _
    rw [toggle_at, hz, Bool.false_xor]
  have hsa : load a y = load a x := load_toggle_other a s hp.1 z x
  have hss : (load s y).toFin = k := by rw [load_eq s y z ht]
  have hq : q.Legal := by cases side <;> exact hp
  have hstep : q.step D y = toggle t (PointRouting.location D side (load a x, k)) y := by
    cases side <;> simp only [q, ite_true, ite_false, Bool.false_eq_true,
      Read.step, PointRouting.location, hsa, hss]
  have hquery : PhysicalTape.run D [[.query q]] (Ket y) = Ket (q.step D y) :=
    applyGate_permMatrix_ket (q.involutive D hq) y
  change PhysicalTape.run D (serial (constantWord s z) ++ [[.query q]] ++
    serial (constantWord s z)) (Ket x) = _
  simp only [PhysicalTape.run_append, run_serial]
  rw [constant_correct, hquery, hstep, constant_correct]
  change Ket (toggle s z (toggle t _ (toggle s z x))) = _
  rw [toggle_comm s t hp.2.2, toggle_twice]

/-- Precisely one marked query per slot, with gate work counted from
both copies of its actually emitted initialization word. -/
theorem read_resources {n aw slots vw : ℕ}
    (side : Bool) (a : Register n aw) (s : Register n slots) (t : Register n aw)
    (k : Fin (2 ^ slots)) :
    let gates := (constantWord s (BitVec.ofFin k)).length
    resources (read (vw := vw) side a s t k) = (2 * gates, 1, 2 * gates + 1) := by
  cases side <;>
    simp only [read, resources_append, serial_resources, Bool.false_eq_true,
      ite_true, ite_false, show resources ([[.query (.col a s t)]] : Tape n aw slots vw) =
        (0, 1, 1) from rfl, show resources ([[.query (.row a s t)]] : Tape n aw slots vw) =
        (0, 1, 1) from rfl, Prod.mk.injEq]
  all_goals exact ⟨by omega, by decide, by omega⟩

/-- Each visit specifies the literal slot and the physical reply bank.
The scan is a first-order recursion over these visits. -/
def scan {n aw slots vw : ℕ} (side : Bool) (a : Register n aw) (s : Register n slots) :
    List (Fin (2 ^ slots) × Register n aw) → Tape n aw slots vw
  | [] => []
  | (k, t) :: visits => read side a s t k ++ scan side a s visits

/-- On arbitrary caller reply bits, the scan coherently XORs every
addressed answer. The address is shared and the slot port is reset
after each call. -/
theorem scan_correct {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (side : Bool) (a : Register n aw) (s : Register n slots)
    (visits : List (Fin (2 ^ slots) × Register n aw))
    (hv : ∀ p ∈ visits, PortsDisjoint a s p.2)
    (x : Reg n) (hz : ∀ i, x (s i) = false) :
    PhysicalTape.run D (scan (vw := vw) side a s visits) (Ket x) =
      Ket (visits.foldl (fun y (k, t) =>
        toggle t (PointRouting.location D side (load a x, k)) y) x) := by
  induction visits generalizing x with
  | nil => rfl
  | cons v visits ih =>
    obtain ⟨k, t⟩ := v
    have hp := hv (k, t) List.mem_cons_self
    let answer := PointRouting.location D side (load a x, k)
    let y := toggle t answer x
    have hyz (i : Fin slots) : y (s i) = false := by
      exact (toggle_off t answer x (s i) (fun he => Set.disjoint_left.mp hp.2.2 ⟨i, rfl⟩ he)).trans (hz i)
    have ha : load a y = load a x := load_toggle_other a t hp.2.1 answer x
    rw [scan, PhysicalTape.run_append, read_correct _ _ _ _ _ _ hp _ hz,
      ih (fun p hp => hv p (List.mem_cons_of_mem _ hp)) y hyz, ha]
    rfl

theorem scan_queries {n aw slots vw : ℕ} (side : Bool) (a : Register n aw) (s : Register n slots)
    (visits : List (Fin (2 ^ slots) × Register n aw)) :
    (resources (scan (vw := vw) side a s visits)).2.1 = visits.length := by
  induction visits with
  | nil => rfl
  | cons v visits ih =>
    obtain ⟨k, t⟩ := v
    simp [scan, resources_append, read_resources, ih, Nat.add_comm]

theorem constant_legal {n w : ℕ} (p : Register n w) (z : BitVec w) :
    reflectionLegal ((constantWord p z).map FixedGates.denote) := by
  intro g hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp ha
  split at hi
  · obtain rfl := Option.some.inj hi
    exact pauliX_unitary
  · contradiction

/-- Every original query in the emitted scan uses disjoint live ports. -/
theorem scan_legal {n aw slots vw : ℕ} (side : Bool) (a : Register n aw) (s : Register n slots)
    (visits : List (Fin (2 ^ slots) × Register n aw))
    (h : ∀ p ∈ visits, PortsDisjoint a s p.2) :
    (scan (vw := vw) side a s visits).Legal := by
  induction visits with
  | nil => simp [scan, Tape.Legal]
  | cons p ps ih =>
    obtain ⟨k, t⟩ := p
    have hq : PortsDisjoint a s t := h (k, t) List.mem_cons_self
    rw [scan, TapeLaws.legal_append]
    refine ⟨?_, ih (fun p hp => h p (List.mem_cons_of_mem _ hp))⟩
    simp only [read, TapeLaws.legal_append]
    have he := TapeLaws.legal_serial (aw := aw) (slots := slots) (vw := vw) _
      (constant_legal s (BitVec.ofFin k))
    have hr : (if side then Read.col a s t else Read.row a s t : Read n aw slots vw).Legal := by
      cases side <;> exact hq
    exact ⟨⟨he, TapeLaws.legal_read _ hr⟩, he⟩

/-- At most two X instructions per slot bit and one oracle query per slot. -/
theorem scan_bounds {n aw slots vw : ℕ} (side : Bool) (a : Register n aw) (s : Register n slots)
    (visits : List (Fin (2 ^ slots) × Register n aw)) :
    let r := resources (scan (vw := vw) side a s visits)
    r.1 ≤ (2 * slots) * visits.length ∧
      r.2.2 ≤ (2 * slots + 1) * visits.length := by
  induction visits with
  | nil => simp [scan, resources, countTape]
  | cons p ps ih =>
    obtain ⟨k, t⟩ := p
    have hlen : (constantWord s (BitVec.ofFin k)).length ≤ slots :=
      (List.length_filterMap_le _ _).trans_eq List.length_finRange
    simp only [scan, resources_append, read_resources, List.length_cons, Nat.mul_succ]
    obtain ⟨hg, hd⟩ := ih
    exact ⟨by omega, by omega⟩

end QuantumAlgorithmResearch.QlsParallelDepth.PointSlotTape
