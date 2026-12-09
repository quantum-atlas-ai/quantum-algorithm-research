module

public import QuantumAlgorithmResearch.SinglePairResistance.POVMReadout

/-!

Attach arbitrary history-dependent terminal POVMs without increasing the query budget.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical

noncomputable section

namespace QuantumAlgorithmResearch.SinglePairResistance.ComplexQuery

variable {A W H O : Type*} {w T : ℕ}
variable [Fintype A] [Fintype (BitVec w)] [Fintype W] [Fintype H] [Fintype O]

/-- A finite adaptive instrument circuit with a final, history-dependent POVM. -/
structure MeasuredProgram (A : Type*) (w : ℕ) (W H O : Type*) [Fintype A] [Fintype (BitVec w)]
    [Fintype W] [Fintype H] [Fintype O] (T : ℕ) where
  circuit : AdaptiveProgram A w W H T
  readout : H → POVM (Registers A w W) O
  output : H → O → ℝ

namespace MeasuredProgram

/-- Retain the original histories and add a fresh label, used only at termination. -/
def labelLive (P : MeasuredProgram A w W H O T) (n : ℕ) : Finset (H × Option O) :=
  (P.circuit.live n).product (if n = T then Finset.univ.erase none else {none})

/-- Insert a blank label before the last call and the POVM outcome after it. -/
def labelTable (P : MeasuredProgram A w W H O T) (n : ℕ) (ψ : BranchTable A w W H) :
    BranchTable A w W (H × Option O) :=
  WithLp.toLp 2 fun (d,h,o) =>
    match o with
    | none => if n = T then 0 else ψ (d,h)
    | some o => if n = T then (P.readout h).kraus o (branch ψ h) d else 0

/-- Recording the fresh label leaves only the selected active layer populated. -/
theorem labelTable_supported (P : MeasuredProgram A w W H O T) (n : ℕ)
    (ψ : BranchTable A w W H) (hψ : ψ ∈ supported (P.circuit.live n)) :
    P.labelTable n ψ ∈ supported (P.labelLive n) := by
  intro ⟨h,o⟩ hh d
  cases o with
  | none =>
    by_cases term : n = T
    · simp [labelTable, term]
    · have hn : h ∉ P.circuit.live n := by simpa [labelLive, term] using hh
      simp [labelTable, term, hψ h hn d]
  | some j =>
    by_cases term : n = T
    · have hn : h ∉ P.circuit.live n := by simpa [labelLive, term] using hh
      have z : branch ψ h = 0 := by ext d'; exact hψ h hn d'
      simp [labelTable, term, z]
    · simp [labelTable, term]

/-- Before termination, the blank register leaves each original branch unchanged. -/
theorem branch_labelTable_none (P : MeasuredProgram A w W H O T) (n : ℕ) (hn : n ≠ T)
    (ψ : BranchTable A w W H) (h : H) :
    branch (P.labelTable n ψ) (h, none) = branch ψ h := by
  ext d
  simp [branch, labelTable, hn]

/-- At termination the branch with an outcome label is the appropriate Kraus image. -/
theorem branch_labelTable_some (P : MeasuredProgram A w W H O T)
    (ψ : BranchTable A w W H) (h : H) (j : O) :
    branch (P.labelTable T ψ) (h, some j) = (P.readout h).kraus j (branch ψ h) := by
  ext d
  simp [branch, labelTable]

/-- Preparing or reading the fresh label preserves the total probability mass. -/
theorem norm_labelTable (P : MeasuredProgram A w W H O T) (n : ℕ) (ψ : BranchTable A w W H) :
    ‖P.labelTable n ψ‖ = ‖ψ‖ := by
  have e : ‖P.labelTable n ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_branches, norm_sq_branches ψ, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hn : n = T
    · subst n
      have z : branch (P.labelTable T ψ) (h, none) = 0 := by ext d; simp [branch, labelTable]
      simp [Fintype.sum_option, z, P.branch_labelTable_some, POVM.kraus_complete]
    · have z (j : O) : branch (P.labelTable n ψ) (h, some j) = 0 := by
        ext d
        simp [branch, labelTable, hn]
      simp [Fintype.sum_option, z, P.branch_labelTable_none n hn]
  nlinarith [norm_nonneg (P.labelTable n ψ), norm_nonneg ψ]

/-- Combine a final instrument and the POVM without an intervening query. -/
def labelledKraus (P : MeasuredProgram A w W H O T) (i : Fin T) (j : H × Option O) :
    Branch A w W →ₗ[ℂ] Branch A w W :=
  j.2.elim (P.circuit.kraus i j.1) (fun o =>
    POVM.appendKraus P.readout (P.circuit.kraus i) (j.1,o))

/-- Kraus completeness for the relabeled histories applies on both kinds of stages. -/
theorem labelled_complete (P : MeasuredProgram A w W H O T) (i : Fin T) (h : H × Option O)
    (hh : h ∈ P.labelLive i.val) (ψ : Branch A w W) :
    (∑ j ∈ (P.labelLive (i.val + 1)).filter
      (fun j => (P.circuit.parent i j.1, (none : Option O)) = h),
      ‖P.labelledKraus i j ψ‖ ^ 2) = ‖ψ‖ ^ 2 := by
  obtain ⟨h, o⟩ := h
  have hi : i.val ≠ T := ne_of_lt i.isLt
  have hm : h ∈ P.circuit.live i.val ∧ none = o := by
    simpa [labelLive, hi] using hh
  obtain ⟨hm,rfl⟩ := hm
  have unpack : (P.labelLive (i.val + 1)).filter
      (fun j => (P.circuit.parent i j.1, (none : Option O)) = (h, none)) =
      ((P.circuit.live (i.val + 1)).filter (fun j => P.circuit.parent i j = h)).product
        (if i.val + 1 = T then Finset.univ.erase none else {none}) := by
    ext ⟨j,o⟩
    simp [labelLive, and_right_comm]
  rw [unpack]
  refine (Finset.sum_product _ _ (fun j => ‖P.labelledKraus i j ψ‖ ^ 2)).trans ?_
  rw [← P.circuit.complete i h hm ψ]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases eq : i.val + 1 = T
  · let emb : O ↪ Option O := ⟨some, fun _ _ h => Option.some.inj h⟩
    have hu : (Finset.univ.erase none : Finset (Option O)) = Finset.univ.map emb := by
      ext o
      cases o with
      | none => simp [emb]
      | some j =>
        simp [emb]
        exact ⟨j,rfl⟩
    simp only [eq, ↓reduceIte, hu, Finset.sum_map]
    exact POVM.appendKraus_complete P.readout (P.circuit.kraus i) j ψ
  · simp [eq, labelledKraus]

/-- Compile a general terminal POVM into the last instrument, with a graph-independent
initial instrument for T = 0. The resulting program has exactly the original T slots. -/
def record (P : MeasuredProgram A w W H O T) : AdaptiveProgram A w W (H × Option O) T where
  live := P.labelLive
  initial := ⟨P.labelTable 0 P.circuit.initial.val, P.labelTable_supported 0 _
    P.circuit.initial.property⟩
  normalized := (P.norm_labelTable 0 _).trans P.circuit.normalized
  enabled i h := P.circuit.enabled i h.1
  parent i h := (P.circuit.parent i h.1, none)
  parent_mem i h hh := by
    have hm := (Finset.mem_product.mp hh).1
    exact Finset.mem_product.mpr ⟨P.circuit.parent_mem i h.1 hm, by simp [ne_of_lt i.isLt]⟩
  kraus := P.labelledKraus
  complete i h hh ψ := by
    convert P.labelled_complete i h hh ψ using 1
    congr 1
    exact Finset.filter_congr_decidable _ _ _
  output h := h.2.elim 0 (P.output h.1)

/-- Coherent reading of each history label agrees with the original run and its terminal
POVM, at all prefixes. -/
theorem record_run (P : MeasuredProgram A w W H O T) (word : A → BitVec w) (n : ℕ)
    (hn : n ≤ T) :
    P.record.run word n = P.labelTable n (P.circuit.run word n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hi : n < T := hn
    have hn' : n ≠ T := hi.ne
    simp only [AdaptiveProgram.run, hi, ↓reduceDIte, ih hi.le]
    let i : Fin T := ⟨n,hi⟩
    ext ⟨d,h,o⟩
    have inner : branch (AdaptiveProgram.queryTable (P.record.enabled i) word
          (P.labelTable n (P.circuit.run word n))) (P.circuit.parent i h, none) =
        branch (AdaptiveProgram.queryTable (P.circuit.enabled i) word
          (P.circuit.run word n)) (P.circuit.parent i h) := by
      ext ⟨a,b,j⟩
      change (if P.circuit.enabled i (P.circuit.parent i h) then _ else _) = _
      by_cases hc : P.circuit.enabled i (P.circuit.parent i h) <;>
        simp [branch, AdaptiveProgram.queryTable, AdaptiveProgram.toTable, AdaptiveProgram.toState,
          controlled, query, labelTable, hn', hc]
    let r := AdaptiveProgram.queryTable (P.circuit.enabled i) word (P.circuit.run word n)
    let l := AdaptiveProgram.queryTable (P.record.enabled i) word (P.labelTable n (P.circuit.run word n))
    change (P.record.step i l) (d,h,o) = (P.labelTable (n + 1) (P.circuit.step i r)) (d,h,o)
    have left : (P.record.step i l) (d,h,o) = if (h,o) ∈ P.labelLive (n + 1) then
        P.labelledKraus i (h,o) (branch r (P.circuit.parent i h)) d else 0 := by
      by_cases hm : (h,o) ∈ P.labelLive (n + 1)
      · have hb := P.record.branch_step i l (h,o) hm
        change branch (P.record.step i l) (h,o) =
          P.labelledKraus i (h,o) (branch l (P.circuit.parent i h, none)) at hb
        rw [inner] at hb
        simp only [hm, ↓reduceIte]
        exact congrArg (fun (b : Branch A w W) => b d) hb
      · simp only [hm, ↓reduceIte]
        exact P.record.step_supported i l (h,o) hm d
    rw [left]
    by_cases hh : h ∈ P.circuit.live (n + 1)
    · have hb := P.circuit.branch_step i r h hh
      have he : (P.circuit.step i r) (d,h) = _ := congrArg (fun (b : Branch A w W) => b d) hb
      by_cases ht : n + 1 = T
      · have hm : h ∈ P.circuit.live T := ht ▸ hh
        cases o <;> simp [labelLive, labelTable, labelledKraus, ht, hm, hb, POVM.appendKraus]
      · cases o <;> simp [labelLive, labelTable, labelledKraus, ht, hh, he]
    · have hzero : branch (P.circuit.step i r) h = 0 := by
        ext d'
        exact P.circuit.step_supported i r h hh d'
      have he : (P.circuit.step i r) (d,h) = 0 := P.circuit.step_supported i r h hh d
      have hm : (h,o) ∉ P.labelLive (n + 1) := fun hm => hh (Finset.mem_product.mp hm).1
      cases o <;> simp [hm, labelTable, hzero, he]

/-- The operational Born law before deferring the adaptive instruments and terminal POVM. -/
def outputProbability (P : MeasuredProgram A w W H O T) (word : A → BitVec w)
    (E : ℝ → Prop) : ℝ :=
  ∑ h, ∑ o, if E (P.output h o) then (P.readout h).born (branch (P.circuit.run word T) h) o else 0

/-- Recording a terminal POVM preserves every event probability. -/
theorem record_probability (P : MeasuredProgram A w W H O T) (word : A → BitVec w)
    (E : ℝ → Prop) : P.record.outputProbability word E = P.outputProbability word E := by
  simp only [AdaptiveProgram.outputProbability, P.record_run word T le_rfl,
    outputProbability, Fintype.sum_prod_type, Fintype.sum_option]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hz : branch (P.labelTable T (P.circuit.run word T)) (h, none) = 0 := by
    ext d
    simp [branch, labelTable]
  simp [hz, P.branch_labelTable_some, POVM.kraus_norm_sq, record]

/-- A general measured complex circuit translates to one real word-query program,
preserving the event law and the original worst-case slot count T. -/
theorem compile_probability (P : MeasuredProgram A w W H O T) {q : ℕ}
    (Q : Query.WordOracle q A (BitVec w × (((W × (H × Option O)) × BitVec w) × Bool)))
    (x : Fin q → Bool) (word : A → BitVec w)
    (physical : ∀ ψ a b, Q.act x ψ a b = ψ a (b.1 ^^^ word a, b.2)) (E : ℝ → Prop) :
    Query.probability P.record.defer.pad.realify.outcome E (P.record.defer.pad.realify.run Q x T) =
      P.outputProbability word E := by
  rw [P.record.compile_probability Q x word physical, P.record_probability]

end MeasuredProgram

end QuantumAlgorithmResearch.SinglePairResistance.ComplexQuery
