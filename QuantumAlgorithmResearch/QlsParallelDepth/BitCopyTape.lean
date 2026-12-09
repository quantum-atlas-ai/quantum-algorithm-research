module

public import QuantumAlgorithmResearch.QlsParallelDepth.PatternTape

/-!

Each copy position uses one CNOT or one compiled Toffoli. Control
ports remain untouched, including when the target register is dirty.
-/

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.BitCopyTape

open PhysicalTape RegisterTape FixedGates

/- Both executable modes refer directly to their physical data. -/
inductive Mode (n k : ℕ) where
  | plain
  | prefixCarry : Register n (k + 1) → Mode n k

def Mode.control {n k : ℕ} (c : Mode n k) (i : Fin k) : Option (Fin n) :=
  match c with
  | .plain => none
  | .prefixCarry w => some (w i.castSucc)

def enabled {n : ℕ} (c : Option (Fin n)) (x : Reg n) : Bool :=
  match c with
  | none => true
  | some i => x i

def cell {n : ℕ} (c : Option (Fin n)) (s t : Fin n) : List (Gate n) :=
  match c with
  | none => [.cx s t]
  | some i => toffoli i s t

/-- Every control is read-only throughout the entire copy word. -/
def Allowed {n k : ℕ} (c : Mode n k) (s t : Register n k) : Prop :=
  Disjoint (Set.range s) (Set.range t) ∧
    ∀ i j, c.control i = some j → j ≠ s i ∧ j ∉ Set.range t

private theorem cell_run {n : ℕ} (c : Option (Fin n)) (s t : Fin n)
    (hst : s ≠ t) (hc : ∀ i, c = some i → i ≠ s ∧ i ≠ t) (x : Reg n) :
    FixedGates.run (cell c s t) (Ket x) =
      Ket (Function.update x t (x t ^^ (enabled c x && x s))) := by
  cases c with
  | none => simpa only [cell, enabled, Bool.true_and] using PatternTape.cx_action s t hst x
  | some i => exact PatternTape.toffoli_action i s t (hc i rfl).1 (hc i rfl).2 hst x

/-- Counted cells for the named wire positions. -/
def cells {n k : ℕ} (c : Mode n k) (s t : Register n k) : List (Fin k) → List (Gate n)
  | [] => []
  | i :: rest => cell (c.control i) (s i) (t i) ++ cells c s t rest

def word {n k : ℕ} (c : Mode n k) (s t : Register n k) : List (Gate n) :=
  cells c s t (List.finRange k)

private theorem enabled_update {n : ℕ} (c : Option (Fin n)) (x : Reg n) (t : Fin n) (b : Bool)
    (hc : ∀ i, c = some i → i ≠ t) :
    enabled c (Function.update x t b) = enabled c x := by
  cases c with
  | none => rfl
  | some j => exact Function.update_of_ne (hc j rfl) _ _

private theorem run_cells {n k : ℕ} (c : Mode n k) (s t : Register n k)
    (h : Allowed c s t) (xs : List (Fin k)) (hn : xs.Nodup) (x : Reg n) :
    FixedGates.run (cells c s t xs) (Ket x) =
      Ket (insert t x fun i =>
        if i ∈ xs then x (t i) ^^ (enabled (c.control i) x && x (s i)) else x (t i)) := by
  induction xs generalizing x with
  | nil =>
    have hx : insert t x (fun i => x (t i)) = x :=
      insert_eq_of_same t (fun _ _ => rfl)
    simpa [cells, FixedGates.run, reflectionCompile] using (congrArg Ket hx).symm
  | cons j xs ih =>
    obtain ⟨hmiss, hns⟩ := List.nodup_cons.mp hn
    have hs (i : Fin k) : s i ≠ t j := fun e => Set.disjoint_left.mp h.1 ⟨i, rfl⟩ ⟨j, e.symm⟩
    have hc (i : Fin k) (v : Fin n) (he : c.control i = some v) : v ≠ t j :=
      fun e => (h.2 i v he).2 ⟨j, e.symm⟩
    let x' := Function.update x (t j) (x (t j) ^^ (enabled (c.control j) x && x (s j)))
    rw [cells, FixedGates.run_append, cell_run _ _ _ (hs j)
      (fun i he => ⟨(h.2 j i he).1, hc j i he⟩),
      ih hns]
    congr 1
    funext u
    by_cases hu : u ∈ Set.range t
    · obtain ⟨i, rfl⟩ := hu
      rw [insert_inside, insert_inside]
      change (if i ∈ xs then x' (t i) ^^ (enabled (c.control i) x' && x' (s i)) else x' (t i)) = _
      by_cases hij : i = j
      · subst i
        simp [hmiss, x']
      · have he : x' (t i) = x (t i) := Function.update_of_ne (t.injective.ne hij) _ _
        have hs' : x' (s i) = x (s i) := Function.update_of_ne (hs i) _ _
        have hc' : enabled (c.control i) x' = enabled (c.control i) x := enabled_update _ _ _ _ (hc i)
        simp [he, hs', hc', hij]
    · rw [insert_outside _ _ _ _ hu, insert_outside _ _ _ _ hu]
      exact Function.update_of_ne (fun he => hu ⟨j, he.symm⟩) _ _

/-- The emitted CNOT/Toffoli word XORs all the enabled source
bits into the physically assigned target bank. -/
theorem word_correct {n k : ℕ} (c : Mode n k) (s t : Register n k)
    (h : Allowed c s t) (x : Reg n) :
    FixedGates.run (word c s t) (Ket x) =
      Ket (insert t x fun i => x (t i) ^^ (enabled (c.control i) x && x (s i))) := by
  rw [word, run_cells c s t h _ (List.nodup_finRange k)]
  simp

private theorem cells_bound {n k : ℕ} (c : Mode n k) (s t : Register n k)
    (xs : List (Fin k)) : (cells c s t xs).length ≤ 15 * xs.length := by
  induction xs with
  | nil => simp [cells]
  | cons i xs ih =>
    have h : (cell (c.control i) (s i) (t i)).length ≤ 15 := by
      cases c.control i with
      | none => exact show 1 ≤ 15 by decide
      | some _ => exact show 15 ≤ 15 by decide
    simp only [cells, List.length_append, List.length_cons, Nat.mul_succ]
    omega

theorem word_length_bound {n k : ℕ} (c : Mode n k) (s t : Register n k) :
    (word c s t).length ≤ 15 * k := by
  simpa only [word, List.length_finRange] using cells_bound c s t (List.finRange k)

theorem cx_word_length {n k : ℕ} (s t : Register n k) :
    (word .plain s t).length = k := by
  have h (xs : List (Fin k)) : (cells .plain s t xs).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp [cells, Mode.control, cell, ih]
  simpa only [word, List.length_finRange] using h (List.finRange k)

theorem word_legal {n k : ℕ} (c : Mode n k) (s t : Register n k)
    (h : Allowed c s t) : reflectionLegal ((word c s t).map denote) := by
  have hc (i : Fin k) : reflectionLegal ((cell (c.control i) (s i) (t i)).map denote) := by
    have hne : s i ≠ t i := fun he => Set.disjoint_left.mp h.1 ⟨i, rfl⟩ ⟨i, he.symm⟩
    cases he : c.control i with
    | none => simp [cell, reflectionLegal, reflectionGateLegal, denote, hne]
    | some u =>
      obtain ⟨hus, hut⟩ := h.2 i u he
      simp only [cell, toffoli_denote]
      exact toffoliLocalSteps_legal _ _ _ hus (fun e => hut ⟨i, e.symm⟩) hne
  have hs (xs : List (Fin k)) : reflectionLegal ((cells c s t xs).map denote) := by
    induction xs with
    | nil => simp [cells, reflectionLegal]
    | cons i xs ih =>
      simp only [cells, List.map_append, reflectionLegal_append]
      exact ⟨hc i, ih⟩
  exact hs _

/-- The control-free special case of the physical copy word. -/
theorem cx_correct {n k : ℕ} (s t : Register n k)
    (h : Disjoint (Set.range s) (Set.range t)) (x : Reg n) :
    FixedGates.run (word .plain s t) (Ket x) =
      Ket (insert t x (fun i => x (t i) ^^ x (s i))) := by
  have he : Allowed .plain s t := ⟨h, fun _ _ he => by cases he⟩
  simpa only [Mode.control, enabled, Bool.true_and] using word_correct .plain s t he x

theorem cx_word_legal {n k : ℕ} (s t : Register n k)
    (h : Disjoint (Set.range s) (Set.range t)) :

    reflectionLegal ((word .plain s t).map denote) :=
  word_legal _ _ _ ⟨h, fun _ _ he => by cases he⟩

end QuantumAlgorithmResearch.QlsParallelDepth.BitCopyTape
