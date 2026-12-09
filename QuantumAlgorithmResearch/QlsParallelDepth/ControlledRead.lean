module

public import QuantumAlgorithmResearch.QlsParallelDepth.PhysicalTape

/-!

Implement a controlled original point oracle using two ordinary reads into
scratch and an exactly compiled controlled register XOR.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.ControlledRead

open PhysicalTape FixedGates

/-- The controlled XOR visits the answer wire of each bit exactly once. -/
def copyWord {n w : ℕ} (flag : Fin n) (src dst : Register n w) : List (Gate n) :=
  List.flatMap (fun i : Fin w => toffoli flag (src i) (dst i)) (List.finRange w)

theorem copy_length {n w : ℕ} (c : Fin n) (s t : Register n w) :
    (copyWord c s t).length = 15 * w := by
  unfold copyWord
  rw [List.length_flatMap]
  simp [toffoli, Nat.mul_comm]

/-- The copied operand comes from the actual temporary answer register.
The caller's dirty answer is XORed only on the enabled fibre. -/
def copyBit {n : ℕ} (c s t : Fin n) (x : Reg n) : Reg n :=
  Function.update x t (x t ^^ (x c && x s))

private theorem copy_cell {n : ℕ} (c s t : Fin n) (hcs : c ≠ s) (hct : c ≠ t) (hst : s ≠ t)
    (x : Reg n) :
    FixedGates.run (toffoli c s t) (Ket x) = Ket (copyBit c s t x) := by
  unfold FixedGates.run
  rw [toffoli_denote]
  exact (local_toffoli_fifteen_exact n c s t hcs hct hst).2.2 x

private theorem copy_aux {n w : ℕ} (c : Fin n) (s t : Register n w)
    (hcs : c ∉ Set.range s) (hct : c ∉ Set.range t)
    (hst : Disjoint (Set.range s) (Set.range t)) (js : List (Fin w)) (hjs : js.Nodup) (x : Reg n) :
    FixedGates.run (js.flatMap (fun i => toffoli c (s i) (t i))) (Ket x) =
      Ket (fun k => if h : ∃ j ∈ js, t j = k then x k ^^ (x c && x (s h.choose)) else x k) := by
  induction js generalizing x with
  | nil => simp [FixedGates.run, reflectionCompile]
  | cons j js ih =>
    have hcs' : c ≠ s j := fun he => hcs ⟨j, he.symm⟩
    have hct' : c ≠ t j := fun he => hct ⟨j, he.symm⟩
    have hst' (i : Fin w) : s i ≠ t j := fun he =>
      Set.disjoint_left.mp hst ⟨i, rfl⟩ ⟨j, he.symm⟩
    rw [List.flatMap_cons, FixedGates.run_append, copy_cell c (s j) (t j) hcs' hct' (hst' j),
      ih (List.nodup_cons.mp hjs).2]
    congr 1
    funext k
    by_cases hk : k = t j
    · subst k
      have hno : ¬ (∃ i ∈ js, t i = t j) := by
        rintro ⟨i, hi, he⟩
        exact (List.nodup_cons.mp hjs).1 (t.injective he ▸ hi)
      have hy : ∃ i ∈ j :: js, t i = t j := ⟨j, by simp, rfl⟩
      have hchoose : hy.choose = j := t.injective hy.choose_spec.2
      simp only [dite_eq_right hno, dite_eq_left hy, hchoose, copyBit, Function.update_self]
    · by_cases hl : ∃ i ∈ js, t i = k
      · obtain ⟨i, hi, he⟩ := hl
        have hl : ∃ i ∈ js, t i = k := ⟨i, hi, he⟩
        have hr : ∃ i ∈ j :: js, t i = k := ⟨i, by simp [hi], he⟩
        have hsame : hl.choose = hr.choose := t.injective (hl.choose_spec.2.trans hr.choose_spec.2.symm)
        simp only [dite_eq_left hl, dite_eq_left hr, copyBit, Function.update_of_ne hk,
          Function.update_of_ne hct', Function.update_of_ne (hst' _), hsame]
      · have hn : ¬ (∃ i ∈ j :: js, t i = k) := by
          rintro ⟨i, hi, he⟩
          rcases List.mem_cons.mp hi with rfl | hi
          · exact hk he.symm
          · exact hl ⟨i, hi, he⟩
        simp only [dite_eq_right hl, dite_eq_right hn, copyBit, Function.update_of_ne hk]

/-- Basis action of the complete controlled register copy. -/
theorem copy_correct {n w : ℕ} (c : Fin n) (s t : Register n w)
    (hcs : c ∉ Set.range s) (hct : c ∉ Set.range t)
    (hst : Disjoint (Set.range s) (Set.range t)) (x : Reg n) :
    FixedGates.run (copyWord c s t) (Ket x) =
      Ket (fun k => if h : ∃ i, t i = k then x k ^^ (x c && x (s h.choose)) else x k) := by
  rw [copyWord, copy_aux c s t hcs hct hst _ (List.nodup_finRange w)]
  congr 1
  funext k
  by_cases h : ∃ i, t i = k
  · obtain ⟨i, hi⟩ := h
    have h : ∃ i, t i = k := ⟨i, hi⟩
    have h' : ∃ i ∈ List.finRange w, t i = k := ⟨i, by simp, hi⟩
    have he : h'.choose = h.choose := t.injective (h'.choose_spec.2.trans h.choose_spec.symm)
    rw [dite_eq_left h, dite_eq_left h', he]
  · rw [dite_eq_right h, dite_eq_right (fun ⟨i, _, hi⟩ => h ⟨i, hi⟩)]

/-- Explicit compile pattern for any of the original three read types.
The operand of the read is already wired to the scratch port. -/
def tape {n aw slots vw w : ℕ} (query : Read n aw slots vw)
    (control : Fin n) (scratch output : Register n w) : Tape n aw slots vw :=
  [[.query query]] ++ serial (copyWord control scratch output) ++ [[.query query]]

/-- Running the controlled read gives the same answer XOR as one
enabled lookup, restores the scratch bits, and fixes every other wire. -/
theorem run_tape {n aw slots vw ticks w : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (q : Read n aw slots vw)
    (c : Fin n) (s t : Register n w) (hc : c ∉ Set.range s) (hc' : c ∉ Set.range t)
    (hst : Disjoint (Set.range s) (Set.range t)) (x : Reg n) (hzero : ∀ i, x (s i) = false)
    (hq : q.Legal) (reply : Reg n → BitVec w)
    (hstep : ∀ y, q.step D y = toggle s (reply y) y)
    (hstable : ∀ y, (∀ k, k ∉ Set.range s → k ∉ Set.range t → y k = x k) → reply y = reply x) :
    PhysicalTape.run D (tape q c s t) (Ket x) = Ket (toggle t (if x c then reply x else 0) x) := by
  let z := reply x
  let read := toggle s z x
  let copied : Reg n := fun k =>
    if h : ∃ i, t i = k then read k ^^ (read c && read (s h.choose)) else read k
  have hr (k : Fin n) (hk : k ∉ Set.range s) : read k = x k :=
    toggle_off s z x k hk
  have hz (i : Fin w) : read (s i) = z.getLsb i := by
    dsimp only [read]
    rw [toggle_at, hzero, Bool.false_xor]
  have hcopied (k : Fin n) (hk : k ∉ Set.range t) : copied k = read k :=
    dite_eq_right hk
  have hcopy_at (i : Fin w) : copied (t i) = (x (t i) ^^ (x c && z.getLsb i)) := by
    have h : ∃ j, t j = t i := ⟨i, rfl⟩
    have hi : h.choose = i := t.injective h.choose_spec
    have ht : t i ∉ Set.range s := fun ht => Set.disjoint_left.mp hst ht ⟨i, rfl⟩
    simp only [copied, dite_eq_left h, hi, hr _ ht, hr _ hc, hz]
  have hmsg : reply copied = z := hstable copied (fun k hs ht => (hcopied k ht).trans (hr k hs))
  have hquery (y : Reg n) :
      PhysicalTape.run D [[.query q]] (Ket y) = Ket (toggle s (reply y) y) := by
    change ApplyGate (permMatrix (q.step D)) (Ket y) = _
    rw [applyGate_permMatrix_ket (q.involutive D hq), hstep]
  rw [tape, PhysicalTape.run_append, PhysicalTape.run_append, hquery, PhysicalTape.run_serial,
    copy_correct c s t hc hc' hst, hquery]
  change Ket (toggle s (reply copied) copied) = _
  rw [hmsg]
  congr 1
  funext k
  by_cases hs : k ∈ Set.range s
  · obtain ⟨i, rfl⟩ := hs
    have ht : s i ∉ Set.range t := fun ht => Set.disjoint_left.mp hst ⟨i, rfl⟩ ht
    rw [toggle_at, toggle_off _ _ _ _ ht, hcopied _ ht, hz, hzero, Bool.xor_self]
  · rw [toggle_off _ _ _ _ hs]
    by_cases ht : k ∈ Set.range t
    · obtain ⟨i, rfl⟩ := ht
      rw [hcopy_at, toggle_at]
      cases x c <;> simp [z]
    · rw [toggle_off _ _ _ _ ht, hcopied _ ht, hr _ hs]

private theorem load_congr_on {n w : ℕ} (src : Register n w) {x y : Reg n}
    (h : ∀ i, x (src i) = y (src i)) : load src x = load src y := by
  unfold load
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by rw [h])

private theorem load_stable {n r a b : ℕ} (src : Register n r) (s : Register n a) (t : Register n b)
    (hs : Disjoint (Set.range src) (Set.range s)) (ht : Disjoint (Set.range src) (Set.range t))
    {x y : Reg n} (h : ∀ k, k ∉ Set.range s → k ∉ Set.range t → y k = x k) :
    load src y = load src x :=
  load_congr_on src fun i => h _ (fun hi => Set.disjoint_left.mp hs ⟨i, rfl⟩ hi)
    (fun hi => Set.disjoint_left.mp ht ⟨i, rfl⟩ hi)

/-- The same controlled-query emitter works for a row or a column
location oracle, wired directly to the two address fields. -/
def location {n aw slots vw : ℕ} (side : Bool) (i : Register n aw) (j : Register n slots)
    (c : Fin n) (s t : Register n aw) : Tape n aw slots vw :=
  tape (if side then .col i j s else .row i j s) c s t

theorem location_correct {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (side : Bool)
    (i : Register n aw) (j : Register n slots) (c : Fin n) (s t : Register n aw)
    (hs : PortsDisjoint i j s) (ht : PortsDisjoint i j t)
    (hc : c ∉ Set.range s) (hc' : c ∉ Set.range t)
    (hst : Disjoint (Set.range s) (Set.range t)) (x : Reg n) (hzero : ∀ k, x (s k) = false) :
    PhysicalTape.run D (location (vw := vw) side i j c s t) (Ket x) =
      Ket (toggle t (if x c then PointRouting.location D side (load i x, (load j x).toFin) else 0) x) := by
  unfold location
  refine run_tape D _ c s t hc hc' hst x hzero ?_
    (fun y => PointRouting.location D side (load i y, (load j y).toFin)) ?_ ?_
  · cases side <;> exact hs
  · intro y
    cases side <;> rfl
  · intro y hy
    rw [load_stable i s t hs.2.1 ht.2.1 hy, load_stable j s t hs.2.2 ht.2.2 hy]

/-- A masked value read uses the same emitted word, with the original
value table wired to two endpoint registers. -/
def value {n aw slots vw : ℕ} (i j : Register n aw) (c : Fin n)
    (s t : Register n vw) : Tape n aw slots vw :=
  tape (.value i j s) c s t

theorem value_correct {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (i j : Register n aw) (c : Fin n) (s t : Register n vw)
    (hs : PortsDisjoint i j s) (ht : PortsDisjoint i j t)
    (hc : c ∉ Set.range s) (hc' : c ∉ Set.range t)
    (hst : Disjoint (Set.range s) (Set.range t)) (x : Reg n) (hzero : ∀ k, x (s k) = false) :
    PhysicalTape.run D (value i j c s t) (Ket x) =
      Ket (toggle t (if x c then D.value (load i x, load j x) else 0) x) := by
  unfold value
  refine run_tape D (.value i j s) c s t hc hc' hst x hzero hs (fun y => D.value (load i y, load j y))
    (fun _ => rfl) ?_
  intro y hy
  rw [load_stable i s t hs.2.1 ht.2.1 hy, load_stable j s t hs.2.2 ht.2.2 hy]

/-- Each controlled call uses exactly two original queries and one
compiled Toffoli per answer bit. All operations here share wires, so
the declared serial depth counts the two query rounds as well. -/
theorem resources {n aw slots vw w : ℕ} (q : Read n aw slots vw)
    (c : Fin n) (s t : Register n w) :
    PhysicalTape.resources (tape q c s t) = (15 * w, 2, 15 * w + 2) := by
  have h : PhysicalTape.resources ([[.query q]] : Tape n aw slots vw) = (0, 1, 1) := rfl
  rw [tape, resources_append, resources_append, serial_resources, copy_length, h]
  simp [Nat.add_comm 1 (15 * w), Nat.add_assoc]

end QuantumAlgorithmResearch.QlsParallelDepth.ControlledRead
