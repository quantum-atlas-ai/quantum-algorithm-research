module

public import QuantumAlgorithmResearch.QlsParallelDepth.RegisterTape

/-!

A literal register exchange and the compute/exchange/uncompute
realization of an involutive address transformation.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.RegisterSwap

open PhysicalTape RegisterTape FixedGates

/-- Swapping two bits in a fixed alphabet takes three controlled NOTs. -/
def cell {n : ℕ} (i j : Fin n) : List (Gate n) := [.cx i j, .cx j i, .cx i j]

private theorem cx_ket {n : ℕ} (i j : Fin n) (hne : i ≠ j) (x : Reg n) :
    FixedGates.run [.cx i j] (Ket x) = Ket (Function.update x j (x j ^^ x i)) :=
  applyGate_cnotGate_ket n i j hne x

theorem cell_correct {n : ℕ} (i j : Fin n) (hne : i ≠ j) (x : Reg n) :
    FixedGates.run (cell i j) (Ket x) =
      Ket (Function.update (Function.update x i (x j)) j (x i)) := by
  change FixedGates.run ([.cx i j] ++ [.cx j i] ++ [.cx i j]) (Ket x) = _
  rw [FixedGates.run_append, FixedGates.run_append, cx_ket i j hne, cx_ket j i hne.symm,
    cx_ket i j hne]
  congr 1
  funext k
  by_cases hi : k = i
  · subst k
    simp only [Function.update_of_ne hne, Function.update_self]
    cases x i <;> cases x j <;> rfl
  · by_cases hj : k = j
    · subst k
      simp only [Function.update_of_ne hne.symm, Function.update_of_ne hne, Function.update_self]
      cases x i <;> cases x j <;> rfl
    · simp only [Function.update_of_ne hi, Function.update_of_ne hj]

/-- Each register position emits its own three primitive instructions. -/
def word {n w : ℕ} (l r : Register n w) : List (Gate n) :=
  (List.finRange w).flatMap (fun j => cell (l j) (r j))

theorem word_length {n w : ℕ} (l r : Register n w) : (word l r).length = 3 * w := by
  simp [word, List.length_flatMap, cell, Nat.mul_comm]

/-- Simultaneous logical register exchange, used to state the basis
action of the actual fixed-gate word. -/
noncomputable def exchanged {n w : ℕ} (l r : Register n w) (x : Reg n) : Reg n :=
  insert r (insert l x (restrict r x)) (restrict l x)

private theorem off_range {n w : ℕ} {l r : Register n w}
    (h : Disjoint (Set.range l) (Set.range r)) (i : Fin w) : l i ∉ Set.range r :=
  fun hr => Set.disjoint_left.mp h ⟨i, rfl⟩ hr

theorem exchanged_left {n w : ℕ} (l r : Register n w) (x : Reg n)
    (h : Disjoint (Set.range l) (Set.range r)) :
    restrict l (exchanged l r x) = restrict r x := by
  funext i
  exact (insert_outside r _ _ (l i) (off_range h i)).trans (insert_inside _ _ _ _)

theorem exchanged_right {n w : ℕ} (l r : Register n w) (x : Reg n) :
    restrict r (exchanged l r x) = restrict l x :=
  restrict_insert _ _ _

theorem exchanged_outside {n w : ℕ} (l r : Register n w) (x : Reg n)
    (i : Fin n) (hl : i ∉ Set.range l) (hr : i ∉ Set.range r) :
    exchanged l r x i = x i :=
  (insert_outside _ _ _ _ hr).trans (insert_outside _ _ _ _ hl)

private theorem word_aux {n w : ℕ} (l r : Register n w)
    (hd : Disjoint (Set.range l) (Set.range r)) (js : List (Fin w)) (hjs : js.Nodup) (x : Reg n) :
    FixedGates.run (js.flatMap (fun j => cell (l j) (r j))) (Ket x) =
      Ket (fun k => if h : ∃ j ∈ js, l j = k then x (r h.choose)
        else if h : ∃ j ∈ js, r j = k then x (l h.choose) else x k) := by
  induction js generalizing x with
  | nil => simp [FixedGates.run, reflectionCompile]
  | cons j js ih =>
    have hnd := List.nodup_cons.mp hjs
    have hne (i j : Fin w) : l i ≠ r j := fun he => off_range hd i ⟨j, he.symm⟩
    rw [List.flatMap_cons, FixedGates.run_append, cell_correct _ _ (hne j j), ih hnd.2]
    congr 1
    funext k
    by_cases hl : k = l j
    · subst k
      have h₁ : ¬ (∃ i ∈ js, l i = l j) := fun ⟨i, hi, he⟩ => hnd.1 (l.injective he ▸ hi)
      have h₂ : ¬ (∃ i ∈ js, r i = l j) := fun ⟨i, _, he⟩ => hne j i he.symm
      have h₃ : ∃ i ∈ j :: js, l i = l j := ⟨j, by simp, rfl⟩
      have h₄ : h₃.choose = j := l.injective h₃.choose_spec.2
      rw [dite_eq_right h₁, dite_eq_right h₂, dite_eq_left h₃, h₄,
        Function.update_of_ne (hne j j), Function.update_self]
    · by_cases hr : k = r j
      · subst k
        have h₁ : ¬ (∃ i ∈ js, l i = r j) := fun ⟨i, _, he⟩ => hne i j he
        have h₂ : ¬ (∃ i ∈ js, r i = r j) := fun ⟨i, hi, he⟩ => hnd.1 (r.injective he ▸ hi)
        have h₃ : ¬ (∃ i ∈ j :: js, l i = r j) := fun ⟨i, _, he⟩ => hne i j he
        have h₄ : ∃ i ∈ j :: js, r i = r j := ⟨j, by simp, rfl⟩
        have h₅ : h₄.choose = j := r.injective h₄.choose_spec.2
        rw [dite_eq_right h₁, dite_eq_right h₂, dite_eq_right h₃, dite_eq_left h₄, h₅,
          Function.update_self]
      · have hl' : (∃ i ∈ j :: js, l i = k) ↔ ∃ i ∈ js, l i = k := by
          simp [List.mem_cons, or_and_right, exists_or, show l j ≠ k from fun h => hl h.symm]
        have hr' : (∃ i ∈ j :: js, r i = k) ↔ ∃ i ∈ js, r i = k := by
          simp [List.mem_cons, or_and_right, exists_or, show r j ≠ k from fun h => hr h.symm]
        by_cases h₁ : ∃ i ∈ js, l i = k
        · have h₂ := hl'.2 h₁
          have he : h₁.choose = h₂.choose := l.injective (h₁.choose_spec.2.trans h₂.choose_spec.2.symm)
          have hne' : h₁.choose ≠ j := fun e => hnd.1 (e ▸ h₁.choose_spec.1)
          rw [dite_eq_left h₁, dite_eq_left h₂, Function.update_of_ne (r.injective.ne hne'),
            Function.update_of_ne (hne j h₁.choose).symm, he]
        · by_cases h₂ : ∃ i ∈ js, r i = k
          · have h₃ := hr'.2 h₂
            have he : h₂.choose = h₃.choose := r.injective (h₂.choose_spec.2.trans h₃.choose_spec.2.symm)
            have hne' : h₂.choose ≠ j := fun e => hnd.1 (e ▸ h₂.choose_spec.1)
            rw [dite_eq_right h₁, dite_eq_right (mt hl'.1 h₁), dite_eq_left h₂, dite_eq_left h₃,
              Function.update_of_ne (hne h₂.choose j), Function.update_of_ne (l.injective.ne hne'), he]
          · rw [dite_eq_right h₁, dite_eq_right h₂, dite_eq_right (mt hl'.1 h₁),
              dite_eq_right (mt hr'.1 h₂), Function.update_of_ne hr, Function.update_of_ne hl]

/-- The same actual exchange word is correct on the full space,
including arbitrary values in both operand registers. -/
theorem run_word {n w : ℕ} (l r : Register n w) (hd : Disjoint (Set.range l) (Set.range r))
    (x : Reg n) : FixedGates.run (word l r) (Ket x) = Ket (exchanged l r x) := by
  rw [word, word_aux l r hd _ (List.nodup_finRange w)]
  congr 1
  funext k
  by_cases hl : k ∈ Set.range l
  · obtain ⟨i, rfl⟩ := hl
    have h : ∃ j ∈ List.finRange w, l j = l i := ⟨i, by simp, rfl⟩
    have he : h.choose = i := l.injective h.choose_spec.2
    rw [dite_eq_left h, he]
    exact (congrFun (exchanged_left l r x hd) i).symm
  · have hn : ¬ (∃ j ∈ List.finRange w, l j = k) := fun ⟨j, _, he⟩ => hl ⟨j, he⟩
    rw [dite_eq_right hn]
    by_cases hr : k ∈ Set.range r
    · obtain ⟨i, rfl⟩ := hr
      have h : ∃ j ∈ List.finRange w, r j = r i := ⟨i, by simp, rfl⟩
      have he : h.choose = i := r.injective h.choose_spec.2
      rw [dite_eq_left h, he]
      exact (congrFun (exchanged_right l r x) i).symm
    · rw [dite_eq_right (fun ⟨j, _, he⟩ => hr ⟨j, he⟩)]
      exact (exchanged_outside l r x k hl hr).symm

/-- Compile an in-place involution from its XOR-to-answer kernel. Its
query cost is twice the kernel's actual cost. -/
def inPlace {n w aw slots vw : ℕ} (l r : Register n w) (kernel : Tape n aw slots vw) :
    Tape n aw slots vw := kernel ++ serial (word l r) ++ kernel

theorem inPlace_resources {n w aw slots vw : ℕ} (l r : Register n w) (kernel : Tape n aw slots vw) :
    resources (inPlace l r kernel) =
      (2 * (resources kernel).1 + 3 * w, 2 * (resources kernel).2.1,
        2 * (resources kernel).2.2 + 3 * w) := by
  simp only [inPlace, resources_append, serial_resources, word_length, Prod.mk.injEq]
  exact ⟨by omega, by omega, by omega⟩

/-- A computed router and its clean workspace already define a
coherent full-space permutation. The exact XOR circuit is needed on
dirty answer bits because the second invocation erases the old input. -/
theorem inPlace_correct {n w aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (l r : Register n w) (hd : Disjoint (Set.range l) (Set.range r))
    (kernel : Tape n aw slots vw) (f : Reg w → Reg w) (hf : Function.Involutive f)
    (hker : ∀ x : Reg n, PhysicalTape.run D kernel (Ket x) =
      Ket (insert r x (fun i => x (r i) ^^ f (restrict l x) i)))
    (x : Reg n) (hz : ∀ i, x (r i) = false) :
    PhysicalTape.run D (inPlace l r kernel) (Ket x) =
      Ket (insert r (insert l x (f (restrict l x))) (fun _ => false)) := by
  let q := restrict l x
  let y := insert r x (f q)
  have hleft : restrict l y = q := funext fun i =>
    insert_outside _ _ _ _ (off_range hd i)
  have hright : restrict r y = f q := restrict_insert _ _ _
  let v := exchanged l r y
  have hv₁ : restrict l v = f q := (exchanged_left _ _ _ hd).trans hright
  have hv₂ : restrict r v = q := (exchanged_right _ _ _).trans hleft
  have hc₁ : (fun i => x (r i) ^^ f (restrict l x) i) = f q := by
    funext i
    simp [hz, q]
  have hc₂ : (fun i => v (r i) ^^ f (restrict l v) i) = fun _ => false := by
    funext i
    change (restrict r v i ^^ f (restrict l v) i) = false
    rw [hv₁, hv₂, hf, Bool.xor_self]
  rw [inPlace, PhysicalTape.run_append, PhysicalTape.run_append, hker, hc₁, run_serial,
    run_word l r hd, hker, hc₂]
  congr 1
  funext k
  by_cases hr : k ∈ Set.range r
  · obtain ⟨i, rfl⟩ := hr
    simp only [insert_inside]
  · rw [insert_outside _ _ _ _ hr, insert_outside _ _ _ _ hr]
    by_cases hl : k ∈ Set.range l
    · obtain ⟨i, rfl⟩ := hl
      rw [insert_inside]
      exact congrFun hv₁ i
    · rw [insert_outside _ _ _ _ hl, exchanged_outside l r y k hl hr]
      exact insert_outside r x (f q) k hr

end QuantumAlgorithmResearch.QlsParallelDepth.RegisterSwap
