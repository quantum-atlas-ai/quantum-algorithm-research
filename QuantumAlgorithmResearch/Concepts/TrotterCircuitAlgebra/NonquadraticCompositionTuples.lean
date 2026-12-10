module

public import Qatlib.Concepts.TrotterFormula.GeneralOrder.OrderedCommutatorAlpha
public import Mathlib.Data.List.Count

@[expose] public section

/-! Composition words inject into tuples of source positions. The inverse
factorials are bounded before summing; matrix values are never identified. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.TrotterFormula.GeneralOrder
open scoped Classical BigOperators

section

theorem sum_get_positions {α : Type} (xs : List α) (F : α → ℝ) :
    (∑ i : Fin xs.length, F (xs.get i)) = (xs.map F).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (F ∘ xs.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

theorem sum_tuple_cons {ι : Type} [Fintype ι] (n : ℕ)
    (F : (Fin (n+1) → ι) → ℝ) :
    (∑ idx, F idx) = ∑ a, ∑ idx : Fin n → ι, F (Fin.cons a idx) := by
  let e : (Fin (n+1) → ι) ≃ ι × (Fin n → ι) :=
    { toFun := fun f => (f 0, fun i => f i.succ)
      invFun := fun a => Fin.cons a.1 a.2
      left_inv := by
        intro f
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      right_inv := by intro a; simp }
  rw [← Equiv.sum_comp e.symm]
  exact Fintype.sum_prod_type _

end

def compositionPositions (s : ℕ) (q : Fin s → ℕ) : List (Fin s) :=
  (List.finRange s).reverse.flatMap (fun i => List.replicate (q i) i)

theorem compositionPositions_length (s : ℕ) (q : Fin s → ℕ) :
    (compositionPositions s q).length = ∑ i, q i := by
  simp [compositionPositions, List.length_flatMap, List.map_reverse,
    List.finRange, List.map_ofFn, List.sum_ofFn]

theorem compositionPositions_length_of_mem {s p : ℕ} (q : ↥(pfCompositions s p)) :
    (compositionPositions s q.val).length = p := by
  rw [compositionPositions_length]
  exact (pfCompositions_mem q.val).mp q.property

theorem compositionPositions_count (s : ℕ) (q : Fin s → ℕ) (i : Fin s) :
    (compositionPositions s q).count i = q i := by
  simp [compositionPositions, List.count_flatMap, List.count_replicate,
    List.map_reverse, List.finRange, List.map_ofFn, List.sum_ofFn, Function.comp_def]

def compositionTuple {s p : ℕ} (q : ↥(pfCompositions s p)) : Fin p → Fin s :=
  fun i => (compositionPositions s q.val).get
    ⟨i.val, by rw [compositionPositions_length_of_mem q]; exact i.isLt⟩

theorem compositionTuple_ofFn {s p : ℕ} (q : ↥(pfCompositions s p)) :
    List.ofFn (compositionTuple q) = compositionPositions s q.val := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, compositionPositions_length_of_mem]
  · intro i hi hi'
    simp only [List.getElem_ofFn, compositionTuple, List.get_eq_getElem]

theorem compositionTuple_injective (s p : ℕ) :
    Function.Injective (compositionTuple : ↥(pfCompositions s p) → (Fin p → Fin s)) := by
  intro q r he
  apply Subtype.ext
  funext i
  have hl : compositionPositions s q.val = compositionPositions s r.val := by
    rw [← compositionTuple_ofFn q, ← compositionTuple_ofFn r, he]
  have hc := congrArg (List.count i) hl
  simpa only [compositionPositions_count] using hc

theorem composition_weighted_sum_le_tuples (s p : ℕ)
    (f : (Fin p → Fin s) → ℝ) (hf : ∀ v, 0 ≤ f v) :
    (∑ q : ↥(pfCompositions s p),
      (∏ i, ((q.val i).factorial : ℝ))⁻¹ * f (compositionTuple q)) ≤
      ∑ v : Fin p → Fin s, f v := by
  have he := compositionTuple_injective s p
  calc
    _ ≤ ∑ q : ↥(pfCompositions s p), f (compositionTuple q) := by
      apply Finset.sum_le_sum
      intro q _
      have hprod : (1 : ℝ) ≤ ∏ i, ((q.val i).factorial : ℝ) := by
        have hn : (1 : ℕ) ≤ ∏ i : Fin s, (q.val i).factorial := by
          apply Finset.one_le_prod
          intro i _
          exact Nat.factorial_pos (q.val i)
        exact_mod_cast hn
      exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hprod)
        (hf (compositionTuple q))).trans_eq (one_mul _)
    _ = ∑ v ∈ (Finset.univ : Finset ↥(pfCompositions s p)).image compositionTuple, f v :=
      (Finset.sum_image (fun _ _ _ _ h => he h)).symm
    _ ≤ ∑ v : Fin p → Fin s, f v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hf v)

def compositionTagWord {α : Type} (xs : List α) (q : Fin xs.length → ℕ) : List α :=
  (List.ofFn (fun i : Fin xs.length => (xs.get i, q i))).reverse.flatMap
    (fun kc => List.replicate kc.2 kc.1)

theorem compositionPositions_map_get {α : Type} (xs : List α) (q : Fin xs.length → ℕ) :
    (compositionPositions xs.length q).map xs.get = compositionTagWord xs q := by
  simp only [compositionPositions, compositionTagWord, List.map_flatMap,
    List.map_replicate, List.ofFn_eq_map, ← List.map_reverse, List.flatMap_map]

theorem compositionTuple_map_get {α : Type} (xs : List α) (p : ℕ)
    (q : ↥(pfCompositions xs.length p)) :
    List.ofFn (fun i => xs.get (compositionTuple q i)) = compositionTagWord xs q.val := by
  rw [← compositionPositions_map_get xs q.val, ← compositionTuple_ofFn q, List.map_ofFn]
  rfl

theorem compositionTagWord_length {α : Type} (xs : List α) (q : Fin xs.length → ℕ) :
    (compositionTagWord xs q).length = ∑ i, q i := by
  rw [← compositionPositions_map_get, List.length_map, compositionPositions_length]

theorem compositionTagWord_map {α β : Type} (xs : List α) (f : α → β)
    (q : Fin xs.length → ℕ) :
    compositionTagWord (xs.map f)
        (fun i => q (Fin.cast (List.length_map (f := f)) i)) =
      (compositionTagWord xs q).map f := by
  unfold compositionTagWord
  have hp : List.ofFn (fun i : Fin (xs.map f).length =>
      ((xs.map f).get i, q (Fin.cast (List.length_map (f := f)) i))) =
      (List.ofFn (fun i : Fin xs.length => (xs.get i, q i))).map
        (fun z => (f z.1,z.2)) := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_map]
    · intro i hi hi'
      simp
  rw [hp]
  simp only [← List.map_reverse, List.flatMap_map, List.map_flatMap, List.map_replicate]

theorem compositionTagWord_matrix {I : Type} (xs : List (Matrix I I ℂ))
    (q : Fin xs.length → ℕ) :
    compositionTagWord xs q = pfOrderedCompositionWord xs q := rfl

theorem compositionTuple_matrix_word {I : Type} (xs : List (Matrix I I ℂ)) (p : ℕ)
    (q : ↥(pfCompositions xs.length p)) :
    List.ofFn (fun i => xs.get (compositionTuple q i)) = pfOrderedCompositionWord xs q.val :=
  (compositionTuple_map_get xs p q).trans (compositionTagWord_matrix xs q.val)

#print axioms compositionPositions
#print axioms compositionPositions_length
#print axioms compositionPositions_length_of_mem
#print axioms compositionPositions_count
#print axioms compositionTuple
#print axioms compositionTuple_ofFn
#print axioms compositionTuple_injective
#print axioms composition_weighted_sum_le_tuples
#print axioms compositionTagWord
#print axioms compositionPositions_map_get
#print axioms compositionTuple_map_get
#print axioms compositionTagWord_length
#print axioms compositionTagWord_map
#print axioms compositionTagWord_matrix
#print axioms compositionTuple_matrix_word
end TrotterNonquadraticResearch
