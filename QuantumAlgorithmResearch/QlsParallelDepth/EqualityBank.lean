module

public import QuantumAlgorithmResearch.QlsParallelDepth.EqualityTape

/-!

Compare the target address with each stored location on the same
wire bank. The coherent output flags are the input of the slot decoder.
-/

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.EqualityBank

open PhysicalTape RegisterTape FixedGates

/-- The output bank is disjoint from every operand and reused scratch
bank. The operands themselves need not be disjoint. -/
structure Ports (n w s : ℕ) where
  target : Register n w
  seen : Fin s → Register n w
  diff : Register n w
  carry : Register n (w + 1)
  hits : Register n s

def Valid {n w s : ℕ} (p : Ports n w s) : Prop :=
  Disjoint (Set.range p.target) (Set.range p.diff) ∧
  (∀ i, Disjoint (Set.range (p.seen i)) (Set.range p.diff)) ∧
  Disjoint (Set.range p.diff) (Set.range p.carry) ∧
  Disjoint (Set.range p.target) (Set.range p.hits) ∧
  (∀ i, Disjoint (Set.range (p.seen i)) (Set.range p.hits)) ∧
  Disjoint (Set.range p.diff) (Set.range p.hits) ∧
  Disjoint (Set.range p.carry) (Set.range p.hits)

def equalAddresses {n w s : ℕ} (p : Ports n w s) (x : Reg n) (i : Fin s) : Prop :=
  restrict p.target x = restrict (p.seen i) x

def cells {n w s : ℕ} (p : Ports n w s) : List (Fin s) → List (Gate n)
  | [] => []
  | i :: xs => EqualityTape.word p.target (p.seen i) p.diff p.carry (p.hits i) ++ cells p xs

def word {n w s : ℕ} (p : Ports n w s) : List (Gate n) := cells p (List.finRange s)

private theorem tick_off {n k s : ℕ} {u : Register n k} {v : Register n s}
    (h : Disjoint (Set.range u) (Set.range v)) (i : Fin s) : v i ∉ Set.range u :=
  fun he => Set.disjoint_left.mp h he ⟨i, rfl⟩

private theorem data_off {n k s : ℕ} {u : Register n k} {v : Register n s}
    (h : Disjoint (Set.range u) (Set.range v)) (i : Fin k) (j : Fin s) : u i ≠ v j :=
  fun he => tick_off h j ⟨i, he⟩

private theorem matches_update {n w s : ℕ} (p : Ports n w s) (x : Reg n) (i j : Fin s) (z : Bool)
    (hh : Disjoint (Set.range p.target) (Set.range p.hits))
    (hseen : ∀ k, Disjoint (Set.range (p.seen k)) (Set.range p.hits)) :
    equalAddresses p (Function.update x (p.hits i) z) j ↔ equalAddresses p x j := by
  have ht : restrict p.target (Function.update x (p.hits i) z) = restrict p.target x :=
    funext fun k => Function.update_of_ne (data_off hh k i) _ _
  have hs : restrict (p.seen j) (Function.update x (p.hits i) z) = restrict (p.seen j) x :=
    funext fun k => Function.update_of_ne (data_off (hseen j) k i) _ _
  unfold equalAddresses
  rw [ht, hs]

private theorem cells_correct {n w s : ℕ} (p : Ports n w s) (h : Valid p)
    (xs : List (Fin s)) (hxs : xs.Nodup) (x : Reg n)
    (hz : ∀ j, x (p.diff j) = false) (hc : ∀ j, x (p.carry j) = false) :
    FixedGates.run (cells p xs) (Ket x) =
      Ket (insert p.hits x (fun i => if i ∈ xs then x (p.hits i) ^^ decide (equalAddresses p x i)
        else x (p.hits i))) := by
  obtain ⟨hl, hr, hw, hh, hs, hf, hg⟩ := h
  induction xs generalizing x with
  | nil =>
    have h₀ : insert p.hits x (fun i => x (p.hits i)) = x :=
      insert_eq_of_same _ (fun _ _ => rfl)
    simpa [cells, FixedGates.run, reflectionCompile] using (congrArg Ket h₀).symm
  | cons i xs ih =>
    obtain ⟨hmiss, hnd⟩ := List.nodup_cons.mp hxs
    let y := Function.update x (p.hits i) (x (p.hits i) ^^ decide (equalAddresses p x i))
    have hz' (j : Fin w) : y (p.diff j) = false :=
      (Function.update_of_ne (data_off hf j i) _ _).trans (hz j)
    have hc' (j : Fin (w + 1)) : y (p.carry j) = false :=
      (Function.update_of_ne (data_off hg j i) _ _).trans (hc j)
    rw [cells, FixedGates.run_append, EqualityTape.word_correct p.target (p.seen i) p.diff p.carry
      (p.hits i) hl (hr i) hw (tick_off hh i) (tick_off (hs i) i) (tick_off hf i) (tick_off hg i)
      x hz hc]
    have he : decide (restrict p.target x = restrict (p.seen i) x) =
        decide (equalAddresses p x i) := by
      exact congrArg (fun inst : Decidable (equalAddresses p x i) => @decide _ inst)
        (Subsingleton.elim _ _)
    rw [he]
    change FixedGates.run (cells p xs) (Ket y) = _
    rw [ih hnd y hz' hc']
    congr 1
    funext u
    by_cases hu : u ∈ Set.range p.hits
    · obtain ⟨j, rfl⟩ := hu
      rw [insert_inside, insert_inside]
      by_cases hj : j = i
      · subst j
        simp [hmiss, y]
      · have hy : y (p.hits j) = x (p.hits j) :=
          Function.update_of_ne (p.hits.injective.ne hj) _ _
        have hm : equalAddresses p y j ↔ equalAddresses p x j := matches_update p x i j _ hh hs
        simp [hy, hm, hj]
    · rw [insert_outside _ _ _ _ hu, insert_outside _ _ _ _ hu]
      exact Function.update_of_ne (fun he => hu ⟨i, he.symm⟩) _ _

/-- The original address and all scanned replies remain live. The
equality word produces one hit bit per stored location. -/
theorem word_correct {n w s : ℕ} (p : Ports n w s) (h : Valid p) (x : Reg n)
    (hz : ∀ j, x (p.diff j) = false) (hc : ∀ j, x (p.carry j) = false) :
    FixedGates.run (word p) (Ket x) =
      Ket (insert p.hits x (fun i => x (p.hits i) ^^ decide (equalAddresses p x i))) := by
  rw [word, cells_correct p h _ (List.nodup_finRange s) x hz hc]
  simp

theorem word_legal {n w s : ℕ} (p : Ports n w s) (h : Valid p) :
    reflectionLegal ((word p).map denote) := by
  obtain ⟨hl, hr, hw, _, _, _, hc⟩ := h
  have hl' (xs : List (Fin s)) : reflectionLegal ((cells p xs).map denote) := by
    induction xs with
    | nil => simp [cells, reflectionLegal]
    | cons i xs ih =>
      simp only [cells, List.map_append, reflectionLegal_append]
      exact ⟨EqualityTape.word_legal _ _ _ _ _ hl (hr i) hw (tick_off hc i), ih⟩
  exact hl' _

theorem word_length {n w s : ℕ} (p : Ports n w s) (h : Valid p) :
    (word p).length ≤ (38 * w + 3) * s := by
  have hw : Disjoint (Set.range p.diff) (Set.range p.carry) := h.2.2.1
  have hc (xs : List (Fin s)) : (cells p xs).length ≤ (38 * w + 3) * xs.length := by
    induction xs with
    | nil => simp [cells]
    | cons i xs ih =>
      have h₁ := EqualityTape.word_length p.target (p.seen i) p.diff p.carry (p.hits i) hw
      simp only [cells, List.length_append, List.length_cons, Nat.mul_succ]
      omega
  simpa only [word, List.length_finRange] using hc (List.finRange s)

end QuantumAlgorithmResearch.QlsParallelDepth.EqualityBank
