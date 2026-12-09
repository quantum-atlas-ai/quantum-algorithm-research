module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.BatchLookupWords

/-!

The sorter and scan share a finite packet layout. The word allocated to
this layout is the same word used by the clean lookup theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace ExplicitQLS.BatchLookupRegisters

open BooleanSynthesis BitonicWords WordPlacement BatchLookupWords
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

/-- Packet data, comparator workspace, comparator history and the scan's
workspace each have a fixed finite address range. -/
abbrev Register (m w : ℕ) :=
  (Fin (2 ^ m) × Fin (w + 3)) ⊕
    (Fin (w + 2) ⊕ (Fin (sortNetwork m).length ⊕ (Fin (2 ^ m) ⊕ (Fin (w + 1) ⊕ Bool))))

/-- The computational basis consists of the Boolean assignments to the
allocated physical register. -/
noncomputable instance registerStateFintype (m w : ℕ) : Fintype (Register m w → Bool) :=
  @Pi.instFintype (Register m w) (fun _ => Bool) inferInstance inferInstance (fun _ => inferInstance)

/-- Bounds on the index of each symbolic wire in the lookup word. -/
def InRegister (m w : ℕ) : BatchLookupWords.Wire → Prop
  | .inl (.packet row bit) => row < 2 ^ m ∧ bit < w + 3
  | .inl (.scratch bit) => bit ≤ w + 1
  | .inl (.log instruction) => instruction < (sortNetwork m).length
  | .inr (.carry row) => row < 2 ^ m
  | .inr (.equal bit) => bit ≤ w
  | .inr .difference | .inr .control => True

/-- Allocate each active symbolic wire to its physical address. -/
def address {m w : ℕ} (q : BatchLookupWords.Wire) (hq : InRegister m w q) : Register m w :=
  match q with
  | .inl (.packet row bit) => .inl (⟨row, hq.1⟩, ⟨bit, hq.2⟩)
  | .inl (.scratch bit) => .inr (.inl ⟨bit, by exact Nat.lt_succ_of_le hq⟩)
  | .inl (.log instruction) => .inr (.inr (.inl ⟨instruction, hq⟩))
  | .inr (.carry row) => .inr (.inr (.inr (.inl ⟨row, hq⟩)))
  | .inr (.equal bit) => .inr (.inr (.inr (.inr (.inl ⟨bit, Nat.lt_succ_of_le hq⟩))))
  | .inr .difference => .inr (.inr (.inr (.inr (.inr false))))
  | .inr .control => .inr (.inr (.inr (.inr (.inr true))))

/-- The inverse view of an allocated physical address. -/
def wireName {m w : ℕ} : Register m w → BatchLookupWords.Wire
  | .inl (row, bit) => .inl (.packet row.val bit.val)
  | .inr (.inl bit) => .inl (.scratch bit.val)
  | .inr (.inr (.inl instruction)) => .inl (.log instruction.val)
  | .inr (.inr (.inr (.inl row))) => .inr (.carry row.val)
  | .inr (.inr (.inr (.inr (.inl bit)))) => .inr (.equal bit.val)
  | .inr (.inr (.inr (.inr (.inr false)))) => .inr .difference
  | .inr (.inr (.inr (.inr (.inr true)))) => .inr .control

/-- Allocation preserves the wire's name. -/
theorem wireName_address {m w : ℕ} (q : BatchLookupWords.Wire) (hq : InRegister m w q) :
    wireName (address q hq) = q := by
  rcases q with q | q <;> cases q <;> rfl

private theorem wireName_injective {m w : ℕ} : Function.Injective (@wireName m w) := by
  rintro (⟨a, b⟩ | (a | (a | (a | (a | a))))) (⟨c, d⟩ | (c | (c | (c | (c | c))))) h <;>
    cases a <;> cases c <;> simp_all [wireName]
  exact Fin.ext h.2

/-- The billed number of qubits includes every comparison-log bit. -/
theorem register_count (m w : ℕ) :
    Fintype.card (Register m w) = 2 ^ m * (w + 4) + (sortNetwork m).length + 2 * w + 5 := by
  simp [Register, Nat.mul_add]
  omega

private theorem renamed_uses {W V : Type} (place : W → V) (g : Gate W) (q : V)
    (h : ScanWords.uses (rename place g) q) :
    ∃ a, ScanWords.uses g a ∧ q = place a := by
  cases g with
  | x t => exact ⟨t, rfl, h⟩
  | cnot c t =>
    rcases h with h | h
    · exact ⟨c, Or.inl rfl, h⟩
    · exact ⟨t, Or.inr rfl, h⟩
  | toffoli a b t =>
    rcases h with h | h | h
    · exact ⟨a, Or.inl rfl, h⟩
    · exact ⟨b, Or.inr (Or.inl rfl), h⟩
    · exact ⟨t, Or.inr (Or.inr rfl), h⟩

private def LocalBounds (keyWidth payloadWidth : ℕ) : BooleanSynthesis.Wire → Prop
  | .left b | .right b => b < payloadWidth
  | .borrow b => b ≤ keyWidth
  | .flag => True

private theorem borrowWord_bounds (k d : ℕ) (hkd : k ≤ d) (g : Gate BooleanSynthesis.Wire)
    (hg : g ∈ borrowWord k) (q : BooleanSynthesis.Wire) (hq : ScanWords.uses g q) :
    LocalBounds k d q := by
  induction k with
  | zero => simp [borrowWord] at hg
  | succ k ih =>
    rw [borrowWord, List.mem_append] at hg
    rcases hg with hold | hnew
    · have hh := ih (by omega) hold
      cases q <;> simp only [LocalBounds] at hh ⊢ <;> omega
    · simp only [borrowCell, List.mem_cons, List.mem_nil_iff, or_false] at hnew
      rcases hnew with rfl | rfl | rfl | rfl | rfl <;>
        simp only [ScanWords.uses] at hq <;> rcases hq with rfl | rfl | rfl <;>
        simp only [LocalBounds] <;> omega

private theorem local_bounds (k d : ℕ) (hkd : k ≤ d) (g : Gate BooleanSynthesis.Wire)
    (hg : g ∈ comparatorWord k d) (q : BooleanSynthesis.Wire) (hq : ScanWords.uses g q) :
    LocalBounds k d q := by
  simp only [comparatorWord, compareWord, List.mem_append, List.mem_reverse, List.mem_singleton] at hg
  rcases hg with ((hb | rfl) | hb) | hs
  · exact borrowWord_bounds k d hkd g hb q hq
  · rcases hq with rfl | rfl <;> simp [LocalBounds]
  · exact borrowWord_bounds k d hkd g hb q hq
  · obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp hs
    have hid := List.mem_range.mp hi
    simp only [swapCell, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp only [ScanWords.uses] at hq <;>
      rcases hq with rfl | rfl | rfl <;> simp [LocalBounds, hid]

private theorem sort_inRegister (m w : ℕ) (g : Gate BatchLookupWords.Wire)
    (hg : g ∈ (compileSort m (w + 1) (w + 3)).map (rename Sum.inl))
    (q : BatchLookupWords.Wire) (hq : ScanWords.uses g q) : InRegister m w q := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  obtain ⟨u, hu, rfl⟩ := renamed_uses Sum.inl f q hq
  obtain ⟨pair, hp, hf⟩ := List.mem_flatMap.mp hf
  have ha := network_positions m pair.1 (List.fst_mem_of_mem_zipIdx hp)
  have hi := List.snd_lt_of_mem_zipIdx hp
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hf
  have hrename : placeGate pair.1 pair.2 v = rename (placeWire pair.1 pair.2) v := by cases v <;> rfl
  rw [hrename] at hu
  obtain ⟨t, ht, he⟩ := renamed_uses (placeWire pair.1 pair.2) v u hu
  rw [he]
  have hl := local_bounds (w + 1) (w + 3) (by omega) v hv t ht
  cases t with
  | left bit => exact ⟨ha.2.1, hl⟩
  | right bit => exact ⟨ha.1, hl⟩
  | borrow bit => exact hl
  | flag => exact hi

private theorem scan_inRegister (m w : ℕ) (g : Gate BatchLookupWords.Wire)
    (hg : g ∈ (ScanWords.compileScan w (2 ^ m)).map (rename (scanPlace w)))
    (q : BatchLookupWords.Wire) (hq : ScanWords.uses g q) : InRegister m w q := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  obtain ⟨u, hu, rfl⟩ := renamed_uses (scanPlace w) f q hq
  have hh := ScanWords.compileScan_inRegister w (2 ^ m) f hf u hu
  cases u <;> simp only [ScanWords.InRegister] at hh
  · rw [scanPlace_key _ _ _ hh.2]
    exact ⟨hh.1, by omega⟩
  · exact ⟨hh, by omega⟩
  · exact ⟨hh, by omega⟩
  · exact hh
  · exact ⟨hh, by omega⟩
  · exact hh
  · trivial
  · trivial

private theorem tags_inRegister (m w : ℕ) (g : Gate BatchLookupWords.Wire)
    (hg : g ∈ tagWord (2 ^ m)) (q : BatchLookupWords.Wire) (hq : ScanWords.uses g q) :
    InRegister m w q := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  subst q
  exact ⟨List.mem_range.mp hi, by omega⟩

/-- Every emitted gate of the sorter, scan and inverse uses a physical wire
within the same finite allocation. -/
theorem lookupWord_inRegister (m w : ℕ) (g : Gate BatchLookupWords.Wire)
    (hg : g ∈ lookupWord m w) (q : BatchLookupWords.Wire) (hq : ScanWords.uses g q) :
    InRegister m w q := by
  simp only [lookupWord, scanMiddle, List.mem_append, List.mem_reverse] at hg
  rcases hg with (hs | ((ht | hm) | ht)) | hs
  · exact sort_inRegister m w g hs q hq
  · exact tags_inRegister m w g ht q hq
  · exact scan_inRegister m w g hm q hq
  · exact tags_inRegister m w g ht q hq
  · exact sort_inRegister m w g hs q hq

/-- Allocate a primitive without introducing any additional gate. -/
def allocateGate {m w : ℕ} (g : Gate BatchLookupWords.Wire)
    (h : ∀ q, ScanWords.uses g q → InRegister m w q) : Gate (Register m w) :=
  match g with
  | .x t => .x (address t (h t rfl))
  | .cnot c t => .cnot (address c (h c (Or.inl rfl))) (address t (h t (Or.inr rfl)))
  | .toffoli a b t => .toffoli (address a (h a (Or.inl rfl))) (address b (h b (Or.inr (Or.inl rfl))))
      (address t (h t (Or.inr (Or.inr rfl))))

private theorem update_address {m w : ℕ} (s : BatchLookupWords.Wire → Bool) (q : BatchLookupWords.Wire)
    (hq : InRegister m w q) (v : Bool) :
    Function.update (s ∘ wireName) (address q hq) v = Function.update s q v ∘ wireName := by
  funext p
  by_cases hp : p = address q hq
  · subst p
    simp [wireName_address]
  · have h' : wireName p ≠ q := fun he =>
      hp (wireName_injective (he.trans (wireName_address q hq).symm))
    simp [Function.update_of_ne, hp, h']

private theorem allocateGate_eval {m w : ℕ} (g : Gate BatchLookupWords.Wire)
    (h : ∀ q, ScanWords.uses g q → InRegister m w q) (s : BatchLookupWords.Wire → Bool) :
    step (allocateGate g h) (s ∘ wireName) = step g s ∘ wireName := by
  have he (a b : BatchLookupWords.Wire) (ha : InRegister m w a) (hb : InRegister m w b) :
      address a ha = address b hb ↔ a = b := by
    constructor
    · intro hw
      simpa only [wireName_address] using congrArg wireName hw
    · rintro rfl
      rfl
  cases g with
  | x t => simp only [allocateGate, step, Function.comp_apply, wireName_address, update_address]
  | cnot c t =>
    by_cases hc : c = t <;>
      simp [allocateGate, step, he, hc, Function.comp_apply, wireName_address, update_address]
  | toffoli a b t =>
    by_cases ha : a = t <;> by_cases hb : b = t <;>
      simp [allocateGate, step, he, ha, hb, Function.comp_apply, wireName_address, update_address]

/-- Allocate the word in order with no executable bounds or length pass. -/
def allocateWord (m w : ℕ) :
    (word : List (Gate BatchLookupWords.Wire)) →
      (∀ g ∈ word, ∀ q, ScanWords.uses g q → InRegister m w q) → List (Gate (Register m w))
  | [], _ => []
  | g :: word, h => allocateGate g (h g List.mem_cons_self) ::
      allocateWord m w word (fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- Register allocation preserves both the executed state and the number
of primitive gates of the allocated word. -/
theorem allocateWord_eval (m w : ℕ) (word : List (Gate BatchLookupWords.Wire))
    (h : ∀ g ∈ word, ∀ q, ScanWords.uses g q → InRegister m w q) (s : BatchLookupWords.Wire → Bool) :
    run (allocateWord m w word h) (s ∘ wireName) = run word s ∘ wireName ∧
      (allocateWord m w word h).length = word.length := by
  induction word generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons g word ih =>
    let hw := fun (j : Gate BatchLookupWords.Wire) hj => h j (List.mem_cons_of_mem g hj)
    constructor
    · change run (allocateWord m w word hw) (step (allocateGate g (h g List.mem_cons_self))
        (s ∘ wireName)) = run word (step g s) ∘ wireName
      rw [allocateGate_eval]
      exact (ih hw (step g s)).1
    · exact congrArg Nat.succ (ih hw s).2

/-- The emitted lookup word on the finite register. -/
def finiteLookup (m w : ℕ) : List (Gate (Register m w)) :=
  allocateWord m w (lookupWord m w) (lookupWord_inRegister m w)

/-- The quantum circuit uses the unitary linear extension of each fixed
Boolean primitive on the allocated wires. -/
noncomputable def quantumLookup (m w : ℕ) : Circuit (Register m w → Bool) :=
  (finiteLookup m w).map fun g => Step.gate (ScanWords.permGate g)

/-- The actual lookup circuit is unitary. -/
theorem quantumLookup_unitary (m w : ℕ) : IsUnitaryCircuit (quantumLookup m w) := by
  intro U hU
  obtain ⟨g, _, hg⟩ := List.mem_map.mp hU
  rw [← Step.gate.inj hg]
  exact permMatrix_unitary (step_involutive g)

/-- The registered circuit computes the same target XOR on every basis
input with clean lookup workspace. -/
theorem quantumLookup_basis (m w : ℕ) (s : BatchLookupWords.Wire → Bool) (value : ℕ → Bool)
    (hscratch : ∀ i ≤ w + 1, s (.inl (.scratch i)) = false)
    (hlog : ∀ i, s (.inl (.log i)) = false) (haux : ∀ q, s (.inr q) = false)
    (hcover : ∀ i : Fin (2 ^ m), (recordOf w s i).table = false →
      ∃ j : Fin (2 ^ m), (recordOf w s j).table = true ∧ (recordOf w s j).key = (recordOf w s i).key)
    (hvalue : ∀ i : Fin (2 ^ m), (recordOf w s i).table = true →
      (recordOf w s i).value = value (recordOf w s i).key) :
    Run (1 : Matrix (Register m w → Bool) (Register m w → Bool) ℂ)
        (quantumLookup m w) (Ket (s ∘ wireName)) =
      Ket (targetUpdate w (2 ^ m) (fun i => if (recordOf w s i).table
        then false else value (recordOf w s i).key) s ∘ wireName) := by
  rw [quantumLookup, ScanWords.permWord_basis, finiteLookup, (allocateWord_eval m w _ _ s).1,
    lookupWord_eval m w s value hscratch hlog haux hcover hvalue]

/-- Report the gates, serial depth, queries and workspace of the executed
lookup circuit from its emitted word and finite register. -/
theorem quantumLookup_resources (m w : ℕ) :
    Size (quantumLookup m w) ≤
      m * (m + 1) * 2 ^ (m - 1) * (10 * (w + 1) + 1 + 3 * (w + 3)) +
        2 * 2 ^ m + 3 * 2 ^ m * (14 * w + 8) ∧
      QueryCount (quantumLookup m w) = 0 ∧
      Fintype.card (Register m w) = 2 ^ m * (w + 4) + (sortNetwork m).length + 2 * w + 5 := by
  refine ⟨?_, ?_, register_count m w⟩
  · simp only [Size, quantumLookup, List.length_map, finiteLookup,
      (allocateWord_eval m w _ _ (fun _ => false)).2]
    exact lookupWord_count m w
  · unfold quantumLookup
    generalize finiteLookup m w = word
    induction word with
    | nil => rfl
    | cons g word ih => simpa only [List.map_cons, queryCount_gate] using ih

end ExplicitQLS.BatchLookupRegisters
