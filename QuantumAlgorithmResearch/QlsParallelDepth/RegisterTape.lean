module

public import QuantumAlgorithmResearch.QlsParallelDepth.PhysicalTape

/-!

Wire relabelling for a physical point-access tape. The denotation of
each lifted machine instruction acts only on the specified register
and preserves every spectator bit, even on entangled inputs.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.RegisterTape

open PhysicalTape

/-- A physical register selects a subword of a basis address. -/
def restrict {m n : ℕ} (w : Register m n) (x : Reg m) : Reg n := fun i => x (w i)

/-- Equality of all wires outside the selected register. -/
def SameOutside {m n : ℕ} (w : Register m n) (x y : Reg m) : Prop :=
  ∀ i, i ∉ Set.range w → x i = y i

/-- Basis address with the local word replaced and every spectator
retained. This construction is used only in the semantic proof. -/
noncomputable def insert {m n : ℕ} (w : Register m n) (x : Reg m) (y : Reg n) : Reg m :=
  fun i => if h : ∃ j, w j = i then y h.choose else x i

theorem insert_inside {m n : ℕ} (w : Register m n) (x : Reg m) (y : Reg n) (j : Fin n) :
    insert w x y (w j) = y j := by
  have h : ∃ k, w k = w j := ⟨j, rfl⟩
  rw [insert, dite_eq_left h, w.injective h.choose_spec]

theorem insert_outside {m n : ℕ} (w : Register m n) (x : Reg m) (y : Reg n)
    (i : Fin m) (hi : i ∉ Set.range w) : insert w x y i = x i :=
  dite_eq_right hi

theorem restrict_insert {m n : ℕ} (w : Register m n) (x : Reg m) (y : Reg n) :
    restrict w (insert w x y) = y :=
  funext (insert_inside w x y)

theorem insert_eq_of_same {m n : ℕ} (w : Register m n) {x y : Reg m}
    (h : SameOutside w x y) : insert w x (restrict w y) = y := by
  funext i
  by_cases hi : i ∈ Set.range w
  · obtain ⟨j, rfl⟩ := hi
    exact insert_inside _ _ _ _
  · exact (insert_outside _ _ _ _ hi).trans (h _ hi)

theorem sameOutside_insert {m n : ℕ} (w : Register m n) (x : Reg m) (y : Reg n) :
    SameOutside w x (insert w x y) :=
  fun _ hi => (insert_outside _ _ _ _ hi).symm

/-- The conditional matrix lifting in the proof of register
independence. This is not an instruction of the compiler. -/
noncomputable def liftMatrix {m n : ℕ} (w : Register m n) (U : Matrix (Reg n) (Reg n) ℂ) :
    Matrix (Reg m) (Reg m) ℂ :=
  Matrix.of fun x y => if SameOutside w x y then U (restrict w x) (restrict w y) else 0

private theorem restrict_toggle {m n r : ℕ} (w : Register m n) (e : Register n r)
    (z : BitVec r) (x : Reg m) :
    restrict w (toggle (e.trans w) z x) = toggle e z (restrict w x) := by
  funext j
  by_cases h : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := h
    change toggle (e.trans w) z x ((e.trans w) i) =
      toggle e z (restrict w x) (e i)
    rw [toggle_at, toggle_at]
    rfl
  · exact (toggle_off (e.trans w) z x (w j) (fun ⟨i, hi⟩ => h ⟨i, w.injective hi⟩)).trans
      (toggle_off e z (restrict w x) j h).symm

private theorem query_local {m n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (w : Register m n)
    (r : Read n aw slots vw) (x : Reg m) :
    restrict w ((r.lift w).step D x) = r.step D (restrict w x) ∧
      SameOutside w ((r.lift w).step D x) x := by
  have localize {u : ℕ} (e : Register n u) (z : BitVec u) :
      SameOutside w (toggle (e.trans w) z x) x :=
    fun j hj => toggle_off _ _ _ _ (fun ⟨i, hi⟩ => hj ⟨e i, hi⟩)
  cases r <;> exact ⟨restrict_toggle _ _ _ _, localize _ _⟩

private theorem update_local {m n : ℕ} (w : Register m n) (j : Fin n) (b : Bool) (x : Reg m) :
    restrict w (Function.update x (w j) b) = Function.update (restrict w x) j b := by
  funext i
  by_cases h : i = j
  · subst i
    simp [restrict]
  · simp [restrict, Function.update_of_ne h, Function.update_of_ne (w.injective.ne h)]

private theorem perm_lift {m n : ℕ} (w : Register m n)
    (f : Reg m → Reg m) (g : Reg n → Reg n)
    (hf : ∀ x, restrict w (f x) = g (restrict w x))
    (hout : ∀ x, SameOutside w (f x) x) :
    permMatrix f = liftMatrix w (permMatrix g) := by
  ext x y
  simp only [permMatrix, liftMatrix, Matrix.of_apply]
  by_cases h : x = f y
  · subst x
    rw [ite_eq_left (hout y), ite_eq_left (hf y), ite_eq_left rfl]
  · rw [ite_eq_right h]
    split
    · rename_i hs
      have hn : restrict w x ≠ g (restrict w y) := by
        intro he
        apply h
        have hfx : SameOutside w x (f y) := fun i hi => (hs i hi).trans (hout y i hi).symm
        calc
          x = insert w x (restrict w x) := (insert_eq_of_same w (fun _ _ => rfl)).symm
          _ = insert w x (restrict w (f y)) := congrArg (insert w x) (he.trans (hf y).symm)
          _ = f y := insert_eq_of_same w hfx
      exact (ite_eq_right hn).symm
    · rfl

private theorem wire_lift {m n : ℕ} (w : Register m n) (i : Fin n)
    (U : Matrix Bool Bool ℂ) : wireGate m (w i) U = liftMatrix w (wireGate n i U) := by
  ext x y
  simp only [wireGate_apply, liftMatrix, Matrix.of_apply, restrict]
  have h : (∀ j, j ≠ w i → x j = y j) ↔
      SameOutside w x y ∧ (∀ j, j ≠ i → x (w j) = y (w j)) := by
    constructor
    · intro he
      exact ⟨fun j hj => he j (fun h => hj ⟨i, h.symm⟩),
        fun j hj => he (w j) (w.injective.ne hj)⟩
    · rintro ⟨hout, hin⟩ j hj
      by_cases hj' : j ∈ Set.range w
      · obtain ⟨k, rfl⟩ := hj'
        exact hin k (fun h => hj (congrArg w h))
      · exact hout j hj'
  by_cases ho : SameOutside w x y <;> simp [h, ho]
  rfl

/-- Lifting an instruction preserves exactly its local action and
acts as identity on all other wires. -/
theorem instruction {m n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (w : Register m n)
    (op : Op n aw slots vw) : (op.lift w).matrix D = liftMatrix w (op.matrix D) := by
  cases op with
  | query r =>
    exact perm_lift _ _ _ (fun x => (query_local D w r x).1) (fun x => (query_local D w r x).2)
  | gate g =>
    cases g with
    | h i | x i | t i | tInv i => exact wire_lift w i _
    | cx c t =>
      apply perm_lift
      · intro x
        exact update_local w t _ x
      · intro x i hi
        exact Function.update_of_ne (fun hi' => hi ⟨t, hi'.symm⟩) _ _


/-- Relabel an instruction layer in a single traversal. -/
def liftLayer {m n aw slots vw : ℕ} (w : Register m n) :
    List (Op n aw slots vw) → List (Op m aw slots vw)
  | [] => []
  | op :: tail => op.lift w :: liftLayer w tail

private theorem liftLayer_map {m n aw slots vw : ℕ} (w : Register m n)
    (layer : List (Op n aw slots vw)) : liftLayer w layer = layer.map (Op.lift w) := by
  induction layer with
  | nil => rfl
  | cons op tail ih => simp [liftLayer, ih]

/-- Relabel the whole tape using the same physical register for every
instruction, retaining its gate and query layer boundaries. -/
def lift {m n aw slots vw : ℕ} (w : Register m n) : Tape n aw slots vw → Tape m aw slots vw
  | [] => []
  | layer :: tail => liftLayer w layer :: lift w tail

theorem lift_map {m n aw slots vw : ℕ} (w : Register m n) (t : Tape n aw slots vw) :
    lift w t = t.map (List.map (Op.lift w)) := by
  induction t with
  | nil => rfl
  | cons layer tail ih => simp [lift, liftLayer_map, ih]

theorem lift_resources {m n aw slots vw : ℕ} (w : Register m n) (t : Tape n aw slots vw) :
    resources (lift w t) = resources t := by
  have h (op : Op n aw slots vw) : (op.lift w).units = op.units := by cases op <;> rfl
  simp [lift_map, resources_eq, List.map_map, Function.comp_def, h]

private theorem insert_injective {m n : ℕ} (w : Register m n) (x : Reg m) :
    Function.Injective (insert w x) := by
  intro a b h
  simpa only [restrict_insert] using congrArg (restrict w) h

/-- Apply a lifted matrix on the entire state by summing only over
the selected register. -/
theorem apply_lift {m n : ℕ} (w : Register m n) (U : Matrix (Reg n) (Reg n) ℂ)
    (ψ : QState (Reg m)) (x : Reg m) :
    ApplyGate (liftMatrix w U) ψ x =
      ∑ z : Reg n, U (restrict w x) z * ψ (insert w x z) := by
  let e : Reg n ↪ Reg m := ⟨insert w x, insert_injective w x⟩
  have hf : Finset.univ.map e = Finset.univ.filter (fun y => SameOutside w x y) := by
    ext y
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨z, rfl⟩
      exact sameOutside_insert w x z
    · intro h
      exact ⟨restrict w y, insert_eq_of_same w h⟩
  change (∑ y, liftMatrix w U x y * ψ y) = _
  simp only [liftMatrix, Matrix.of_apply, ite_mul, zero_mul, ← Finset.sum_filter, ← hf, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro z _
  change U (restrict w x) (restrict w (insert w x z)) * ψ (insert w x z) = _
  rw [restrict_insert]

theorem lift_one {m n : ℕ} (w : Register m n) : liftMatrix w 1 = 1 := by
  ext x y
  simp only [liftMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst y
    simp [SameOutside]
  · by_cases ho : SameOutside w x y
    · have hi : restrict w x ≠ restrict w y := by
        intro he
        apply h
        calc
          x = insert w x (restrict w x) := (insert_eq_of_same w (fun _ _ => rfl)).symm
          _ = y := he ▸ insert_eq_of_same w ho
      simp [ho, hi, h]
    · simp [ho, h]

theorem lift_mul {m n : ℕ} (w : Register m n) (U V : Matrix (Reg n) (Reg n) ℂ) :
    liftMatrix w (U * V) = liftMatrix w U * liftMatrix w V := by
  ext x y
  calc
    liftMatrix w (U * V) x y = ApplyGate (liftMatrix w (U * V)) (Ket y) x :=
      (congrFun (apply_ket _ _) x).symm
    _ = ApplyGate (liftMatrix w U * liftMatrix w V) (Ket y) x := by
      rw [applyGate_mul, apply_lift, apply_lift, apply_ket (liftMatrix w V) y]
      have he (z : Reg n) : insert w x z = y ↔ SameOutside w x y ∧ z = restrict w y := by
        constructor
        · intro h
          exact ⟨h ▸ sameOutside_insert w x z,
            (restrict_insert w x z).symm.trans (congrArg (restrict w) h)⟩
        · rintro ⟨h, rfl⟩
          exact insert_eq_of_same w h
      by_cases hs : SameOutside w x y
      · have hh (z : Reg n) : SameOutside w (insert w x z) y :=
          fun i hi => (insert_outside _ _ _ _ hi).trans (hs i hi)
        simp [liftMatrix, hh, restrict_insert, Qatlib.Foundations.PureStateMath.Ket, he, hs,
          mul_ite, Matrix.mul_apply]
      · have hh (z : Reg n) : ¬ SameOutside w (insert w x z) y := by
          intro he
          exact hs (fun i hi => (insert_outside _ _ _ _ hi).symm.trans (he i hi))
        simp [liftMatrix, hh, Qatlib.Foundations.PureStateMath.Ket, he, hs]
    _ = (liftMatrix w U * liftMatrix w V) x y := congrFun (apply_ket _ _) x

/-- Matrix semantics of the emitted word are its local semantics
tensored with the identity on the spectator register. -/
theorem word_matrix {m n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (w : Register m n)
    (t : List (Op n aw slots vw)) :
    wordMatrix D (t.map (Op.lift w)) = liftMatrix w (wordMatrix D t) := by
  induction t with
  | nil => simp [wordMatrix, lift_one]
  | cons op tail ih =>
    simp only [List.map_cons, wordMatrix, ih, instruction D w, lift_mul]

theorem matrix_lift {m n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (w : Register m n)
    (t : Tape n aw slots vw) : matrix D (lift w t) = liftMatrix w (matrix D t) := by
  have h : (lift w t).flatten = t.flatten.map (Op.lift w) := by
    induction t with
    | nil => rfl
    | cons layer tail ih =>
      change (liftLayer w layer) ++ (lift w tail).flatten =
        (layer ++ tail.flatten).map (Op.lift w)
      rw [liftLayer_map, ih, List.map_append]
  unfold matrix
  rw [h, word_matrix]

end QuantumAlgorithmResearch.QlsParallelDepth.RegisterTape
