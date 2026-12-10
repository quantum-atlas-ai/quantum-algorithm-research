import QuantumAlgorithmResearch.DenseHistory.TaylorFiniteInstructions
import QuantumAlgorithmResearch.DenseHistory.TaylorFreshRouting
import Qatlib.Concepts.MatrixAccess.KnownFrameSynth.KnownFrameLocalSynthesis
import Mathlib.Data.List.FinRange
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth

/-!
Actual CNOT words for routing two finite bank slots. Every exchanged bit pair
uses three CNOT instructions, and a coincident pair uses the empty word.
The basis semantics below hold for every input register, including arbitrary
prefix, bank and data bits; no clean or product-state hypothesis is used.

This candidate connects the physical bank/data reads to bankSwapLabel. It does
not yet provide the full register-coordinate Equiv/reindexed-matrix theorem,
and contains no controlled-oracle call or SELECT cost claim.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorPhysicalBankSwap

open Matrix Qatlib TaylorFiniteInstructions TaylorFreshRouting

def swapInstructions {N : ℕ} (u v : Fin N) : List (Instruction N) :=
  if u = v then [] else [.cnot u v, .cnot v u, .cnot u v]

theorem interpret_swapInstructions {N : ℕ} (u v : Fin N) :
    (swapInstructions u v).map interpret = knownSwapSteps u v := by
  by_cases huv : u = v
  · simp [swapInstructions, knownSwapSteps, huv]
  · simp [swapInstructions, knownSwapSteps, huv, interpret]

theorem swapInstructions_length {N : ℕ} (u v : Fin N) :
    (swapInstructions u v).length ≤ 3 := by
  by_cases huv : u = v <;> simp [swapInstructions, huv]

theorem swapInstructions_legal {N : ℕ} (u v : Fin N) :
    reflectionLegal ((swapInstructions u v).map interpret) := by
  rw [interpret_swapInstructions]
  exact (knownSwapSteps_spec u v).1

theorem swapInstructions_basis {N : ℕ} (u v : Fin N) (x : Reg N) :
    Run 1 (reflectionCompile ((swapInstructions u v).map interpret)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (x ∘ Equiv.swap u v) := by
  rw [interpret_swapInstructions]
  exact (knownSwapSteps_spec u v).2.2 x

/-- Prefix, K contiguous a-bit bank slots, then n data bits. -/
def wireCount (offset K a n : ℕ) : ℕ := offset + K*a + n

def bankWire (offset K a n : ℕ) (s : Fin K) (b : Fin a) : Fin (wireCount offset K a n) :=
  ⟨offset+s.val*a+b.val, by
    have h := (finProdFinEquiv (s,b)).isLt
    change b.val+a*s.val < K*a at h
    rw [Nat.mul_comm a s.val] at h
    dsimp only [wireCount]
    omega⟩

theorem bankWire_bounds (offset K a n : ℕ) (s : Fin K) (b : Fin a) :
    offset ≤ (bankWire offset K a n s b).val ∧
      (bankWire offset K a n s b).val < offset+K*a := by
  have h := (finProdFinEquiv (s,b)).isLt
  change b.val+a*s.val < K*a at h
  rw [Nat.mul_comm a s.val] at h
  dsimp only [bankWire]
  omega

theorem bankWire_injective (offset K a n : ℕ) :
    Function.Injective (fun z : Fin K × Fin a => bankWire offset K a n z.1 z.2) := by
  intro s t h
  apply finProdFinEquiv.injective
  apply Fin.ext
  have hv := congrArg Fin.val h
  change offset+s.1.val*a+s.2.val = offset+t.1.val*a+t.2.val at hv
  change s.2.val+a*s.1.val = t.2.val+a*t.1.val
  rw [Nat.mul_comm a s.1.val, Nat.mul_comm a t.1.val]
  omega

theorem bankWire_eq_iff (offset K a n : ℕ) (s t : Fin K) (b c : Fin a) :
    bankWire offset K a n s b = bankWire offset K a n t c ↔ s=t ∧ b=c := by
  constructor
  · intro h
    have he := @bankWire_injective offset K a n (s,b) (t,c) h
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- One bit-pair swap affects exactly that bit in the two selected slots. -/
private theorem bankWire_swap (offset K a n : ℕ) (p j s : Fin K) (k b : Fin a) :
    Equiv.swap (bankWire offset K a n p k) (bankWire offset K a n j k)
      (bankWire offset K a n s b) =
      if b=k then bankWire offset K a n (Equiv.swap p j s) b
      else bankWire offset K a n s b := by
  by_cases hb : b=k
  · subst b
    rw [if_pos rfl]
    by_cases hs : s=p
    · subst s
      simp only [Equiv.swap_apply_left]
    · by_cases hj : s=j
      · subst s
        simp only [Equiv.swap_apply_right]
      · have hpw : bankWire offset K a n s k ≠ bankWire offset K a n p k := by
          simp [bankWire_eq_iff, hs]
        have hjw : bankWire offset K a n s k ≠ bankWire offset K a n j k := by
          simp [bankWire_eq_iff, hj]
        rw [Equiv.swap_apply_of_ne_of_ne hpw hjw,
          Equiv.swap_apply_of_ne_of_ne hs hj]
  · rw [if_neg hb]
    apply Equiv.swap_apply_of_ne_of_ne
    · simp [bankWire_eq_iff, hb]
    · simp [bankWire_eq_iff, hb]

def swapListInstructions (offset K a n : ℕ) (p j : Fin K) (bits : List (Fin a)) :
    List (Instruction (wireCount offset K a n)) :=
  bits.flatMap (fun b => swapInstructions
    (bankWire offset K a n p b) (bankWire offset K a n j b))

/-- Chronological state permutation of the same literal bit-pair list. -/
def swapListState (offset K a n : ℕ) (p j : Fin K) :
    List (Fin a) → Reg (wireCount offset K a n) → Reg (wireCount offset K a n)
  | [], x => x
  | b::bs, x => swapListState offset K a n p j bs
      (x ∘ Equiv.swap (bankWire offset K a n p b) (bankWire offset K a n j b))

theorem swapListInstructions_length (offset K a n : ℕ) (p j : Fin K)
    (bits : List (Fin a)) :
    (swapListInstructions offset K a n p j bits).length ≤ 3*bits.length := by
  induction bits with
  | nil => simp [swapListInstructions]
  | cons b bs ih =>
    have h := swapInstructions_length
      (bankWire offset K a n p b) (bankWire offset K a n j b)
    simp only [swapListInstructions, List.flatMap_cons, List.length_append] at ih ⊢
    simp only [List.length_cons]
    omega

theorem swapListInstructions_legal (offset K a n : ℕ) (p j : Fin K)
    (bits : List (Fin a)) :
    reflectionLegal ((swapListInstructions offset K a n p j bits).map interpret) := by
  simp only [swapListInstructions, List.map_flatMap]
  intro g hg
  obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hg
  exact swapInstructions_legal _ _ g hb

theorem swapListInstructions_basis (offset K a n : ℕ) (p j : Fin K)
    (bits : List (Fin a)) (x : Reg (wireCount offset K a n)) :
    Run 1 (reflectionCompile ((swapListInstructions offset K a n p j bits).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket (swapListState offset K a n p j bits x) := by
  induction bits generalizing x with
  | nil => rfl
  | cons b bs ih =>
    simp only [swapListInstructions, List.flatMap_cons, List.map_append,
      reflectionCompile_append, run_append]
    rw [swapInstructions_basis]
    simpa only [swapListInstructions, swapListState] using
      ih (x ∘ Equiv.swap (bankWire offset K a n p b) (bankWire offset K a n j b))

/-- A nodup schedule exchanges exactly its scheduled bit positions. -/
theorem swapListState_bank (offset K a n : ℕ) (p j : Fin K)
    (bits : List (Fin a)) (hbits : bits.Nodup) (x : Reg (wireCount offset K a n))
    (s : Fin K) (b : Fin a) :
    swapListState offset K a n p j bits x (bankWire offset K a n s b) =
      if b ∈ bits then x (bankWire offset K a n (Equiv.swap p j s) b)
      else x (bankWire offset K a n s b) := by
  induction bits generalizing x with
  | nil => simp [swapListState]
  | cons k bs ih =>
    have hk := (List.nodup_cons.mp hbits).1
    have ht := (List.nodup_cons.mp hbits).2
    simp only [swapListState]
    rw [ih (x := x ∘ Equiv.swap (bankWire offset K a n p k)
      (bankWire offset K a n j k)) ht]
    by_cases hb : b=k
    · subst b
      simp [hk, bankWire_swap]
    · by_cases hm : b ∈ bs
      · simp [hb, hm, bankWire_swap]
      · simp [hb, hm, bankWire_swap]

theorem swapListState_spectator (offset K a n : ℕ) (p j : Fin K)
    (bits : List (Fin a)) (x : Reg (wireCount offset K a n))
    (w : Fin (wireCount offset K a n))
    (hw : ∀ b : Fin a, w ≠ bankWire offset K a n p b ∧ w ≠ bankWire offset K a n j b) :
    swapListState offset K a n p j bits x w = x w := by
  induction bits generalizing x with
  | nil => rfl
  | cons b bs ih =>
    rw [swapListState, ih]
    change x (Equiv.swap (bankWire offset K a n p b) (bankWire offset K a n j b) w) = x w
    rw [Equiv.swap_apply_of_ne_of_ne (hw b).1 (hw b).2]

def bankSwapInstructions (offset K a n : ℕ) (p j : Fin K) :
    List (Instruction (wireCount offset K a n)) :=
  swapListInstructions offset K a n p j (List.finRange a)

def physicalBankSwap (offset K a n : ℕ) (p j : Fin K)
    (x : Reg (wireCount offset K a n)) : Reg (wireCount offset K a n) :=
  swapListState offset K a n p j (List.finRange a) x

theorem bankSwapInstructions_length (offset K a n : ℕ) (p j : Fin K) :
    (bankSwapInstructions offset K a n p j).length ≤ 3*a := by
  simpa only [bankSwapInstructions, List.length_finRange] using
    swapListInstructions_length offset K a n p j (List.finRange a)

theorem bankSwapInstructions_legal (offset K a n : ℕ) (p j : Fin K) :
    reflectionLegal ((bankSwapInstructions offset K a n p j).map interpret) :=
  swapListInstructions_legal offset K a n p j (List.finRange a)

theorem bankSwapInstructions_basis (offset K a n : ℕ) (p j : Fin K)
    (x : Reg (wireCount offset K a n)) :
    Run 1 (reflectionCompile ((bankSwapInstructions offset K a n p j).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket (physicalBankSwap offset K a n p j x) :=
  swapListInstructions_basis offset K a n p j (List.finRange a) x

theorem physicalBankSwap_bank (offset K a n : ℕ) (p j s : Fin K)
    (x : Reg (wireCount offset K a n)) (b : Fin a) :
    physicalBankSwap offset K a n p j x (bankWire offset K a n s b) =
      x (bankWire offset K a n (Equiv.swap p j s) b) := by
  simpa only [physicalBankSwap, List.mem_finRange, if_true] using
    swapListState_bank offset K a n p j (List.finRange a) (List.nodup_finRange a) x s b

/-- Prefix and data are spectators even if their input values are arbitrary. -/
theorem physicalBankSwap_outside (offset K a n : ℕ) (p j : Fin K)
    (x : Reg (wireCount offset K a n)) (w : Fin (wireCount offset K a n))
    (hw : w.val < offset ∨ offset+K*a ≤ w.val) :
    physicalBankSwap offset K a n p j x w = x w := by
  apply swapListState_spectator
  intro b
  constructor
  · intro he
    have hv := congrArg Fin.val he
    have hb := bankWire_bounds offset K a n p b
    omega
  · intro he
    have hv := congrArg Fin.val he
    have hb := bankWire_bounds offset K a n j b
    omega

def prefixWire (offset K a n : ℕ) (i : Fin offset) : Fin (wireCount offset K a n) :=
  ⟨i.val, by have := i.isLt; dsimp only [wireCount]; omega⟩

def dataWire (offset K a n : ℕ) (i : Fin n) : Fin (wireCount offset K a n) :=
  ⟨offset+K*a+i.val, by have := i.isLt; dsimp only [wireCount]; omega⟩

def readBank (offset K a n : ℕ) (x : Reg (wireCount offset K a n)) : Fin K → Reg a :=
  fun s b => x (bankWire offset K a n s b)

def readData (offset K a n : ℕ) (x : Reg (wireCount offset K a n)) : Reg n :=
  fun i => x (dataWire offset K a n i)

def readPrefix (offset K a n : ℕ) (x : Reg (wireCount offset K a n)) : Reg offset :=
  fun i => x (prefixWire offset K a n i)

def readBankData (offset K a n : ℕ) (x : Reg (wireCount offset K a n)) :
    (Fin K → Reg a) × Reg n := (readBank offset K a n x, readData offset K a n x)

theorem physicalBankSwap_prefix (offset K a n : ℕ) (p j : Fin K)
    (x : Reg (wireCount offset K a n)) :
    readPrefix offset K a n (physicalBankSwap offset K a n p j x) = readPrefix offset K a n x := by
  funext i
  exact physicalBankSwap_outside offset K a n p j x (prefixWire offset K a n i)
    (Or.inl i.isLt)

theorem physicalBankSwap_readBankData (offset K a n : ℕ) (p j : Fin K)
    (x : Reg (wireCount offset K a n)) :
    readBankData offset K a n (physicalBankSwap offset K a n p j x) =
      bankSwapLabel p j (readBankData offset K a n x) := by
  apply Prod.ext
  · funext s b
    exact physicalBankSwap_bank offset K a n p j s x b
  · funext i
    apply physicalBankSwap_outside offset K a n p j x (dataWire offset K a n i)
    right
    change offset+K*a ≤ offset+K*a+i.val
    omega

end QuantumAlgorithmResearch.DenseHistory.TaylorPhysicalBankSwap
