import QuantumAlgorithmResearch.OutputMarginalsPathRankWidth.Fourier
import Mathlib.Tactic.Push

/-! Exact component evaluation for the edgeless path graph. -/

namespace QuantumAlgorithmResearch.OutputMarginalsPathRankWidth

open scoped BigOperators ComplexConjugate

/-- A binary row with at most two nonzero entries. -/
inductive SparseRow (V : Type*)
  | zero
  | pin (i : V)
  | pair (i j : V)

/-- Row evaluation over the binary field. -/
def SparseRow.eval {V : Type*} : SparseRow V → Bits V → Bit
  | .zero, _ => 0
  | .pin i, d => d i
  | .pair i j, d => d i + d j

/-- The map of an indexed family of sparse rows is additive. -/
def sparseMap {V U : Type*} (rows : U → SparseRow V) : Bits V →+ Bits U where
  toFun d u := (rows u).eval d
  map_zero' := by
    ext u
    cases rows u <;> simp [SparseRow.eval]
  map_add' x y := by
    funext u
    change (rows u).eval (x + y) = (rows u).eval x + (rows u).eval y
    cases rows u <;> simp [SparseRow.eval, add_add_add_comm]

/-- An assignment is constant on the fibers of the given component labels. -/
def ConstantOn {V L : Type*} (label : V → L) (d : Bits V) : Prop :=
  ∀ i j, label i = label j → d i = d j

instance {V L : Type*} [Fintype V] [DecidableEq L] (label : V → L) (d : Bits V) :
    Decidable (ConstantOn label d) := by
  unfold ConstantOn
  infer_instance

instance {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L] (label : V → L) :
    Fintype (Subtype (ConstantOn label)) :=
  Fintype.subtype (Finset.univ.filter (ConstantOn label)) (by simp)

/-- Merge the label of `j` into the label of `i`. -/
def mergeLabels {V : Type*} [DecidableEq V] (label : V → V) (i j : V) : V → V :=
  fun k => if label k = label j then label i else label k

/-- Merging labels imposes exactly one extra binary equality. -/
theorem constantOn_merge {V : Type*} [DecidableEq V]
    (label : V → V) (d : Bits V) (i j : V) :
    ConstantOn (mergeLabels label i j) d ↔ ConstantOn label d ∧ d i = d j := by
  constructor
  · intro h
    refine ⟨fun a b hab => h a b (by simp [mergeLabels, hab]), h i j ?_⟩
    by_cases hij : label i = label j <;> simp [mergeLabels, hij]
  · rintro ⟨h, hij⟩ a b hab
    by_cases ha : label a = label j <;> by_cases hb : label b = label j
    · exact (h a j ha).trans (h b j hb).symm
    · have he : label i = label b := by simpa [mergeLabels, ha, hb] using hab
      exact (h a j ha).trans (hij.symm.trans (h i b he))
    · have he : label a = label i := by simpa [mergeLabels, ha, hb] using hab
      exact (h a i he).trans (hij.trans (h b j hb).symm)
    · exact h a b (by simpa [mergeLabels, ha, hb] using hab)

/-- Scan the rows, merging the endpoints of each pair. The label vector has one entry per path bit. -/
def componentLabelsFrom {V : Type*} [DecidableEq V] :
    List (SparseRow V) → (V → V) → V → V
  | [], label => label
  | .pair i j :: rows, label => componentLabelsFrom rows (mergeLabels label i j)
  | _ :: rows, label => componentLabelsFrom rows label

/-- Extract the vertices pinned by singleton rows. -/
def pinnedVertices {V : Type*} [DecidableEq V] : List (SparseRow V) → Finset V
  | [] => ∅
  | .pin i :: rows => insert i (pinnedVertices rows)
  | _ :: rows => pinnedVertices rows

/-- Pair rows are precisely the equalities represented by the compiled label vector. -/
theorem constantOn_componentLabelsFrom {V : Type*} [DecidableEq V]
    (rows : List (SparseRow V)) (label : V → V) (d : Bits V) :
    ConstantOn (componentLabelsFrom rows label) d ↔
      ConstantOn label d ∧ ∀ i j, SparseRow.pair i j ∈ rows → d i = d j := by
  induction rows generalizing label with
  | nil => simp [componentLabelsFrom]
  | cons row rows ih =>
    cases row with
    | zero => simpa [componentLabelsFrom] using ih label
    | pin k => simpa [componentLabelsFrom] using ih label
    | pair a b =>
      rw [componentLabelsFrom, ih, constantOn_merge]
      simp only [List.mem_cons, SparseRow.pair.injEq]
      constructor
      · rintro ⟨⟨hl, hab⟩, hr⟩
        refine ⟨hl, fun i j h => ?_⟩
        rcases h with ⟨rfl, rfl⟩ | h
        · exact hab
        · exact hr i j h
      · rintro ⟨hl, h⟩
        exact ⟨⟨hl, h a b (Or.inl ⟨rfl, rfl⟩)⟩, fun i j hij => h i j (Or.inr hij)⟩

/-- The executable pin set contains exactly the vertices that occur in singleton rows. -/
theorem mem_pinnedVertices {V : Type*} [DecidableEq V] (rows : List (SparseRow V)) (i : V) :
    i ∈ pinnedVertices rows ↔ SparseRow.pin i ∈ rows := by
  induction rows with
  | nil => simp [pinnedVertices]
  | cons row rows ih => cases row <;> simp [pinnedVertices, ih]

/-- A vanishing pair row is exactly an equality of the endpoint bits. -/
theorem bit_add_eq_zero (a b : Bit) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = a + (a + b) := by rw [h, add_zero]
         _ = b := by rw [← add_assoc, bit_add_self, zero_add]
  · rintro rfl
    exact bit_add_self a

/-- The kernel of a row list imposes component constancy and zero pins. -/
theorem sparseKernel_iff {V : Type*} [DecidableEq V]
    (rows : List (SparseRow V)) (d : Bits V) :
    (∀ r ∈ rows, SparseRow.eval r d = 0) ↔
      ConstantOn (componentLabelsFrom rows id) d ∧ ∀ i ∈ pinnedVertices rows, d i = 0 := by
  rw [constantOn_componentLabelsFrom]
  constructor
  · intro h
    exact ⟨⟨fun _ _ e => congrArg d e, fun i j hij => (bit_add_eq_zero _ _).mp (h _ hij)⟩,
      fun i hi => h _ ((mem_pinnedVertices rows i).mp hi)⟩
  · rintro ⟨⟨_, hpair⟩, hpin⟩ r hr
    cases r with
    | zero => rfl
    | pin i => exact hpin i ((mem_pinnedVertices rows i).mpr hr)
    | pair i j => exact (bit_add_eq_zero _ _).mpr (hpair i j hr)

/-- The finite set of labels of nonempty components. -/
def labels {V : Type*} [Fintype V] [DecidableEq V] (label : V → V) : Finset V :=
  Finset.univ.image label

/-- Every vertex belongs to its labelled component. -/
def componentOf {V : Type*} [Fintype V] [DecidableEq V] (label : V → V) (i : V) :
    ↥(labels label) :=
  ⟨label i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

/-- The assignment obtained by setting one bit per component. -/
def liftComponents {V : Type*} [Fintype V] [DecidableEq V] (label : V → V)
    (z : Bits ↥(labels label)) : Bits V :=
  fun i => z (componentOf label i)

/-- Component assignments biject with the assignments constant on each label fiber. -/
noncomputable def componentAssignments {V : Type*} [Fintype V] [DecidableEq V]
    (label : V → V) : Bits ↥(labels label) ≃ {d : Bits V // ConstantOn label d} :=
  Equiv.ofBijective (fun z => ⟨liftComponents label z,
    fun _ _ h => congrArg z (Subtype.ext h)⟩) (by
    have hs (c : ↥(labels label)) : ∃ i, componentOf label i = c := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp c.property
      exact ⟨i, Subtype.ext hi⟩
    refine ⟨fun z w h => ?_, fun d => ?_⟩
    · funext c
      obtain ⟨i, rfl⟩ := hs c
      exact congrFun (congrArg Subtype.val h) i
    · choose repr hrepr using hs
      refine ⟨fun c => d.val (repr c), Subtype.ext (funext fun i => d.property _ _ ?_)⟩
      exact congrArg Subtype.val (hrepr (componentOf label i)))

/-- A vertex contributes its second weight exactly when its component bit is one. -/
def localWeight {V K : Type*} [Semiring K] (w : V → K) (i : V) (b : Bit) : K :=
  if b = 0 then 1 else w i

/-- Component evaluation takes one factor `1 + product` per nonempty component. -/
def componentProduct {V K : Type*} [Fintype V] [DecidableEq V] [CommSemiring K]
    (label : V → V) (w : V → K) : K :=
  ∏ c ∈ labels label, (1 + ∏ i ∈ Finset.univ.filter (fun i => label i = c), w i)

/-- The label-fiber product evaluates the constrained sum without enumerating assignments. -/
theorem componentProduct_correct {V K : Type*} [Fintype V] [DecidableEq V] [CommSemiring K]
    (label : V → V) (w : V → K) :
    (∑ d : {d : Bits V // ConstantOn label d}, ∏ i, localWeight w i (d.val i)) =
      componentProduct label w := by
  classical
  rw [← (componentAssignments label).sum_comp]
  change (∑ z : Bits ↥(labels label), ∏ i, localWeight w i (z (componentOf label i))) = _
  have fiber (z : Bits ↥(labels label)) :
      (∏ i, localWeight w i (z (componentOf label i))) =
        ∏ c : ↥(labels label), ∏ i ∈ Finset.univ.filter (fun i => label i = c.val),
          localWeight w i (z c) := by
    rw [← Finset.prod_fiberwise Finset.univ (componentOf label)
      (fun i => localWeight w i (z (componentOf label i)))]
    apply Finset.prod_congr rfl
    intro c _
    apply Finset.prod_congr
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    · intro i hi
      have he : componentOf label i = c := Subtype.ext (Finset.mem_filter.mp hi).2
      rw [he]
  simp only [fiber]
  rw [← Fintype.prod_sum (fun (c : ↥(labels label)) (b : Bit) =>
    ∏ i ∈ Finset.univ.filter (fun i => label i = c.val), localWeight w i b)]
  conv_rhs =>
    rw [componentProduct, ← Finset.prod_coe_sort (labels label)]
  apply Finset.prod_congr rfl
  intro c _
  change (∑ b : Fin 2, ∏ i ∈ Finset.univ.filter (fun i => label i = c.val),
    localWeight w i (show Bit from b)) = _
  rw [Fin.sum_univ_two]
  change (∏ i ∈ Finset.univ.filter (fun i => label i = c.val), localWeight w i (0 : Bit)) +
    (∏ i ∈ Finset.univ.filter (fun i => label i = c.val), localWeight w i (1 : Bit)) = _
  simp [localWeight]

/-- A pinned vertex gives zero weight to its component's one assignment. -/
def effectiveWeights {V K : Type*} [DecidableEq V] [Semiring K]
    (pins : Finset V) (weights : V → K) (i : V) : K :=
  if i ∈ pins then 0 else weights i

/-- Exact sparse-row evaluation by a label sweep and one product per component. -/
def widthZeroEvaluate {V K : Type*} [Fintype V] [DecidableEq V] [CommSemiring K]
    (rows : List (SparseRow V)) (weights : V → K) : K :=
  componentProduct (componentLabelsFrom rows id) (effectiveWeights (pinnedVertices rows) weights)

/-- Width-zero contraction with sparse binary rows, including empty instances and duplicate rows. -/
theorem widthZeroEvaluate_correct {V K : Type*} [Fintype V] [DecidableEq V] [CommSemiring K]
    (rows : List (SparseRow V)) (weights : V → K) :
    (∑ d : Bits V, if ∀ r ∈ rows, SparseRow.eval r d = 0
      then ∏ i, localWeight weights i (d i) else 0) =
      widthZeroEvaluate rows weights := by
  classical
  unfold widthZeroEvaluate
  rw [← componentProduct_correct]
  have hs := Finset.sum_subtype (p := ConstantOn (componentLabelsFrom rows id))
    (F := inferInstance)
    (Finset.univ.filter (ConstantOn (componentLabelsFrom rows id)))
    (by simp) (fun d : Bits V => ∏ i, localWeight (effectiveWeights (pinnedVertices rows) weights) i (d i))
  rw [← hs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  simp only [sparseKernel_iff]
  by_cases hc : ConstantOn (componentLabelsFrom rows id) d
  · by_cases hp : ∀ i ∈ pinnedVertices rows, d i = 0
    · rw [ite_eq_left (show ConstantOn (componentLabelsFrom rows id) d ∧
        (∀ i ∈ pinnedVertices rows, d i = 0) from ⟨hc, hp⟩), ite_eq_left hc]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ pinnedVertices rows
      · simp [localWeight, hp i hi]
      · by_cases hb : d i = 0 <;> simp [localWeight, effectiveWeights, hi, hb]
    · push Not at hp
      obtain ⟨i, hi, hn⟩ := hp
      have hfalse : ¬∀ j ∈ pinnedVertices rows, d j = 0 := fun h => hn (h i hi)
      simp only [hc, true_and, hfalse, ite_false, ite_true]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [localWeight, hn, effectiveWeights, hi])
  · simp [hc]

/-- Eager component labels. Each pair row scans a materialized vector of length `m`. -/
def componentLabelsVector {m : ℕ} :
    List (SparseRow (Fin m)) → Vector (Fin m) m → Vector (Fin m) m
  | [], label => label
  | .pair i j :: rows, label =>
    let source := label[j.val]
    let target := label[i.val]
    componentLabelsVector rows (label.map (fun k => if k = source then target else k))
  | _ :: rows, label => componentLabelsVector rows label

/-- The eager sweep has exactly the same labels as the functional specification. -/
theorem componentLabelsVector_correct {m : ℕ} (rows : List (SparseRow (Fin m)))
    (label : Vector (Fin m) m) :
    (fun i : Fin m => (componentLabelsVector rows label)[i.val]) =
      componentLabelsFrom rows (fun i : Fin m => label[i.val]) := by
  induction rows generalizing label with
  | nil => rfl
  | cons row rows ih =>
    cases row with
    | zero => exact ih label
    | pin _ => exact ih label
    | pair i j =>
      unfold componentLabelsVector componentLabelsFrom
      rw [ih]
      congr 1
      funext k
      simp [mergeLabels]

/-- The executable evaluation on numbered vertices uses the eager label sweep. -/
def widthZeroEvaluateFast {m : ℕ} {K : Type*} [CommSemiring K]
    (rows : List (SparseRow (Fin m))) (weights : Fin m → K) : K :=
  let label := componentLabelsVector rows (Vector.ofFn id)
  componentProduct (fun i => label[i.val]) (effectiveWeights (pinnedVertices rows) weights)

/-- The eager evaluator implements the proven component product. -/
theorem widthZeroEvaluateFast_correct {m : ℕ} {K : Type*} [CommSemiring K]
    (rows : List (SparseRow (Fin m))) (weights : Fin m → K) :
    widthZeroEvaluateFast rows weights = widthZeroEvaluate rows weights := by
  simp [widthZeroEvaluateFast, componentLabelsVector_correct, widthZeroEvaluate]
  rfl

end QuantumAlgorithmResearch.OutputMarginalsPathRankWidth
