module

public import QuantumAlgorithmResearch.QlsParallelDepth.BitCopyTape

/-!

Coherent equality of two live bit registers. The exact comparator
uses CNOT, the fixed-literal test, and the inverse CNOT word.
-/

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.EqualityTape

open FixedGates PhysicalTape RegisterTape

def prepare {n w : ℕ} (l r diff : Register n w) : List (Gate n) :=
  BitCopyTape.word .plain l diff ++ BitCopyTape.word .plain r diff

def word {n w : ℕ} (l r diff : Register n w) (work : Register n (w + 1)) (flag : Fin n) :
    List (Gate n) :=
  let f := prepare l r diff
  f ++ PatternTape.word diff work 0 flag ++ FixedGates.adjoint f

/-- The actual two CNOT passes compute the bitwise differences into
the temporary register. -/
theorem prepare_correct {n w : ℕ} (l r diff : Register n w)
    (hl : Disjoint (Set.range l) (Set.range diff))
    (hr : Disjoint (Set.range r) (Set.range diff)) (x : Reg n)
    (hz : ∀ i, x (diff i) = false) :
    FixedGates.run (prepare l r diff) (Ket x) =
      Ket (insert diff x (fun i => x (l i) ^^ x (r i))) := by
  rw [prepare, FixedGates.run_append, BitCopyTape.cx_correct l diff hl,
    BitCopyTape.cx_correct r diff hr]
  congr 1
  funext u
  by_cases hu : u ∈ Set.range diff
  · obtain ⟨i, rfl⟩ := hu
    rw [insert_inside, insert_inside, insert_inside, insert_outside _ _ _ _
      (fun he => Set.disjoint_left.mp hr ⟨i, rfl⟩ he), hz, Bool.false_xor]
  · rw [insert_outside _ _ _ _ hu, insert_outside _ _ _ _ hu, insert_outside _ _ _ _ hu]

private theorem prepare_legal {n w : ℕ} (l r diff : Register n w)
    (hl : Disjoint (Set.range l) (Set.range diff))
    (hr : Disjoint (Set.range r) (Set.range diff)) :
    reflectionLegal ((prepare l r diff).map denote) := by
  rw [prepare, List.map_append, reflectionLegal_append]
  exact ⟨BitCopyTape.cx_word_legal _ _ hl, BitCopyTape.cx_word_legal _ _ hr⟩

/-- A physical equality test preserves the operands and resets the
difference and prefix carries to zero. The caller flag may be dirty. -/
theorem word_correct {n w : ℕ} (l r diff : Register n w)
    (work : Register n (w + 1)) (flag : Fin n)
    (hl : Disjoint (Set.range l) (Set.range diff))
    (hr : Disjoint (Set.range r) (Set.range diff))
    (hw : Disjoint (Set.range diff) (Set.range work))
    (hf₁ : flag ∉ Set.range l) (hf₂ : flag ∉ Set.range r)
    (hf₃ : flag ∉ Set.range diff) (hf₄ : flag ∉ Set.range work)
    (x : Reg n) (hz : ∀ i, x (diff i) = false) (hz' : ∀ i, x (work i) = false) :
    FixedGates.run (word l r diff work flag) (Ket x) =
      Ket (Function.update x flag (x flag ^^ decide (restrict l x = restrict r x))) := by
  let z := insert diff x (fun i => x (l i) ^^ x (r i))
  let b := x flag ^^ decide (restrict l x = restrict r x)
  let y := Function.update x flag b
  have hwz (i : Fin (w + 1)) : z (work i) = false :=
    (insert_outside _ _ _ _ (fun he => Set.disjoint_left.mp hw he ⟨i, rfl⟩)).trans (hz' i)
  have ht : z flag = x flag := insert_outside _ _ _ _ hf₃
  have hp : PatternTape.matchesBefore diff 0 z w ↔ restrict l x = restrict r x := by
    have hzero (i : Fin w) : (0 : BitVec w).getLsb i = false := by
      change (0 : BitVec w).getLsbD i.val = false
      exact BitVec.getLsbD_zero
    simp only [PatternTape.matchesBefore, hzero]
    simp_rw [show ∀ i : Fin w, z (diff i) = (x (l i) ^^ x (r i)) from fun i => insert_inside _ _ _ _]
    have hxor (a b : Bool) : (a ^^ b) = false ↔ a = b := by decide +revert
    constructor
    · intro h
      funext i
      exact (hxor _ _).mp (h i i.isLt)
    · intro h i _
      exact (hxor _ _).mpr (congrFun h i)
  have hy (i : Fin w) : y (diff i) = false :=
    (Function.update_of_ne (show diff i ≠ flag from fun he => hf₃ ⟨i, he⟩) _ _).trans (hz i)
  have hb : Function.update z flag b = insert diff y (fun i => y (l i) ^^ y (r i)) := by
    funext u
    dsimp only [z]
    by_cases hu : u ∈ Set.range diff
    · obtain ⟨i, rfl⟩ := hu
      have hn (p : Register n w) (h : flag ∉ Set.range p) : p i ≠ flag := fun he => h ⟨i, he⟩
      rw [Function.update_of_ne (hn diff hf₃), insert_inside, insert_inside]
      change (x (l i) ^^ x (r i)) = (Function.update x flag b (l i) ^^ Function.update x flag b (r i))
      rw [Function.update_of_ne (hn l hf₁), Function.update_of_ne (hn r hf₂)]
    · rw [insert_outside _ _ _ _ hu]
      by_cases hu' : u = flag
      · subst u
        simp only [Function.update_self, y]
      · rw [Function.update_of_ne hu', insert_outside _ _ _ _ hu]
        exact (Function.update_of_ne hu' _ _).symm
  rw [word, FixedGates.run_append, FixedGates.run_append, prepare_correct l r diff hl hr x hz,
    PatternTape.word_correct diff work hw _ flag hf₃ hf₄ z hwz]
  simp only [ht, hp]
  change FixedGates.run (FixedGates.adjoint (prepare l r diff)) (Ket (Function.update z flag b)) = Ket y
  rw [hb, ← prepare_correct l r diff hl hr y hy, run_adjoint _ (prepare_legal _ _ _ hl hr)]

theorem word_length {n w : ℕ} (l r diff : Register n w) (work : Register n (w + 1))
    (flag : Fin n) (hw : Disjoint (Set.range diff) (Set.range work)) :
    (word l r diff work flag).length ≤ 38 * w + 3 := by
  have hc := PatternTape.word_length diff work 0 flag hw
  simp only [word, prepare, List.length_append, FixedGates.adjoint, List.length_map, List.length_reverse,
    BitCopyTape.cx_word_length]
  omega

theorem word_legal {n w : ℕ} (l r diff : Register n w) (work : Register n (w + 1))
    (flag : Fin n) (hl : Disjoint (Set.range l) (Set.range diff))
    (hr : Disjoint (Set.range r) (Set.range diff))
    (hw : Disjoint (Set.range diff) (Set.range work)) (hf : flag ∉ Set.range work) :
    reflectionLegal ((word l r diff work flag).map denote) := by
  have h := prepare_legal l r diff hl hr
  simp only [word, List.map_append, reflectionLegal_append, FixedGates.adjoint_denote]
  exact ⟨⟨h, PatternTape.word_legal diff work _ flag hw hf⟩, reflectionAdjoint_legal _ h⟩

end QuantumAlgorithmResearch.QlsParallelDepth.EqualityTape
