import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelControl
import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelThreshold
import Mathlib.Data.List.FinRange
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Literal binary-prefix label comparison on clean work registers -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord

/-- Low-to-high suffix, as in the emitted `label[bit:]`. -/
def termIndices {q : ℕ} (i : Fin q) : List (Fin q) :=
  (List.finRange q).filter (fun j => decide (i.val ≤ j.val))

def termControls {q N : ℕ} (label : Fin q → Fin N) (i : Fin q) : List (Fin N) :=
  (termIndices i).map label

def termNegative {q N : ℕ} (label : Fin q → Fin N) (n : ℕ) (i : Fin q) : List (Fin N) :=
  ((termIndices i).filter (fun j => decide (j = i) || !n.testBit j.val)).map label

private theorem negative_mem {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (n : ℕ) (i j : Fin q) :
    label j ∈ termNegative label n i ↔ i.val ≤ j.val ∧ (j = i ∨ n.testBit j.val = false) := by
  simp only [termNegative, List.mem_map, List.mem_filter, termIndices, List.mem_finRange,
    true_and, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨k, ⟨hk, hp⟩, heq⟩
    have hkj := hinj heq
    subst k
    exact ⟨hk, hp⟩
  · rintro ⟨hj, hp⟩
    exact ⟨j, ⟨hj, hp⟩, rfl⟩

private theorem term_layout {q N : ℕ} (label : Fin q → Fin N) (t : Fin N)
    (ws : List (Fin N)) (hd : (t :: ((List.finRange q).map label ++ ws)).Nodup) (i : Fin q) :
    (t :: (termControls label i ++ ws)).Nodup := by
  have hs : List.Sublist (termIndices i) (List.finRange q) := List.filter_sublist
  exact hd.sublist (List.cons_sublist_cons.mpr ((hs.map label).append_right ws))

private theorem term_work_size {q N : ℕ} (label : Fin q → Fin N) (i : Fin q)
    (ws : List (Fin N)) (hw : q - 1 ≤ ws.length) :
    (termControls label i).length - 1 ≤ ws.length := by
  have h : (termIndices i).length ≤ q := by
    simpa [termIndices] using List.length_filter_le (fun j : Fin q => decide (i.val ≤ j.val))
      (List.finRange q)
  simpa [termControls] using (Nat.sub_le_sub_right h 1).trans hw

private theorem term_mask_condition {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (n value : ℕ) (i : Fin q) (hni : n.testBit i.val = true)
    (x : Reg N) (he : ∀ j : Fin q, x (label j) = value.testBit j.val) :
    (termControls label i).all (fun v => x v ^^ decide (v ∈ termNegative label n i)) =
      decide (thresholdTerm q n value i.val) := by
  have condition (j : Fin q) (hij : i.val ≤ j.val) :
      (x (label j) ^^ decide (label j ∈ termNegative label n i)) = true ↔
        (if j = i then value.testBit j.val = false else value.testBit j.val = n.testBit j.val) := by
    simp only [he, negative_mem label hinj]
    by_cases hji : j = i
    · subst j
      simp
    · simp only [hij, hji, false_or, true_and]
      cases hv : value.testBit j.val <;> cases hn : n.testBit j.val <;> simp
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    have hi := h (label i) (List.mem_map.mpr ⟨i, by simp [termIndices], rfl⟩)
    have hi0 : value.testBit i.val = false := by simpa using (condition i le_rfl).mp hi
    refine ⟨i.isLt, hni, hi0, ?_⟩
    intro j hij
    let k : Fin q := j
    have hki : k ≠ i := by intro hh; have := congrArg Fin.val hh; dsimp [k] at this; omega
    have hm : label k ∈ termControls label i := by
      apply List.mem_map.mpr
      exact ⟨k, by
        simp only [termIndices, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact Nat.le_of_lt hij, rfl⟩
    simpa [hki, k] using (condition k (Nat.le_of_lt hij)).mp (h (label k) hm)
  · intro h v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    have hij : i.val ≤ j.val := by simpa [termIndices] using hj
    apply (condition j hij).mpr
    by_cases hji : j = i
    · subst j
      simpa using h.2.2.1
    · have hlt : i.val < j.val := by
        have hne : i.val ≠ j.val := fun hh => hji (Fin.ext hh.symm)
        omega
      simpa [hji] using h.2.2.2 j hlt

/-- One exact emitted term, when the threshold bit is one. -/
def comparatorTerm {q N : ℕ} (label : Fin q → Fin N) (t : Fin N) (ws : List (Fin N))
    (n : ℕ) (i : Fin q) : List FiniteGateCode :=
  maskedMultiX t (termControls label i) (termNegative label n i) ws

theorem comparatorTerm_action {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (t : Fin N) (ws : List (Fin N))
    (hd : (t :: ((List.finRange q).map label ++ ws)).Nodup) (hw : q - 1 ≤ ws.length)
    (n value : ℕ) (i : Fin q) (hni : n.testBit i.val = true)
    (x : Reg N) (he : ∀ j : Fin q, x (label j) = value.testBit j.val)
    (hc : ∀ w ∈ ws, x w = false) :
    Run 1 (finiteCodeCircuit N (comparatorTerm label t ws n i)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ decide (thresholdTerm q n value i.val))) := by
  have hn : (termNegative label n i).Nodup := by
    exact (((List.nodup_finRange q).filter _).filter _).map hinj
  have hs : termNegative label n i ⊆ termControls label i := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    exact List.mem_map.mpr ⟨j, (List.mem_filter.mp hj).1, rfl⟩
  rw [finite_phase_word_run, comparatorTerm,
    maskedMultiX_action t _ _ ws (term_layout label t ws hd i) hn hs
      (term_work_size label i ws hw) x hc, term_mask_condition label hinj n value i hni x he]

private def foldToggle {α : Type*} (p : α → Bool) : List α → Bool → Bool
  | [], b => b
  | i :: is, b => foldToggle p is (b ^^ p i)

private theorem foldToggle_zero {α : Type*} (p : α → Bool) (is : List α)
    (hz : ∀ i ∈ is, p i = false) (b : Bool) : foldToggle p is b = b := by
  induction is generalizing b with
  | nil => rfl
  | cons i is ih =>
    simp only [foldToggle, hz i (by simp), Bool.xor_false]
    exact ih (fun j hj => hz j (by simp [hj])) b

private theorem foldToggle_single {α : Type*} [DecidableEq α] (p : α → Bool)
    (is : List α) (hn : is.Nodup) (i : α) (hm : i ∈ is) (hi : p i = true)
    (hz : ∀ j ∈ is, j ≠ i → p j = false) (b : Bool) : foldToggle p is b = (!b) := by
  induction is generalizing b with
  | nil => simp at hm
  | cons a is ih =>
    by_cases ha : a = i
    · subst a
      have ht : ∀ j ∈ is, p j = false := by
        intro j hj
        have hji : j ≠ i := by intro h; subst j; exact hn.notMem hj
        exact hz j (by simp [hj]) hji
      simpa [foldToggle, hi] using foldToggle_zero p is ht (!b)
    · have hp := hz a (by simp) ha
      simp only [foldToggle, hp, Bool.xor_false]
      exact ih hn.of_cons ((List.mem_cons.mp hm).resolve_left (Ne.symm ha))
        (fun j hj hji => hz j (by simp [hj]) hji) b

private theorem threshold_fold {q n value : ℕ} (hn : n < 2 ^ q) (hv : value < 2 ^ q)
    (b : Bool) :
    foldToggle (fun i : Fin q => decide (thresholdTerm q n value i.val)) (List.finRange q) b =
      (b ^^ decide (value < n)) := by
  by_cases hlt : value < n
  · obtain ⟨i, hi⟩ := exists_thresholdTerm hn hlt
    let k : Fin q := ⟨i, hi.1⟩
    have hit : decide (thresholdTerm q n value k.val) = true := by simp [k, hi]
    have hz (j : Fin q) (_ : j ∈ List.finRange q) (hjk : j ≠ k) :
        decide (thresholdTerm q n value j.val) = false := by
      have hnot : ¬ thresholdTerm q n value j.val := by
        intro hj
        exact hjk (Fin.ext (thresholdTerm_unique hj hi))
      simp [hnot]
    have h := foldToggle_single _ (List.finRange q) (List.nodup_finRange q) k
      (List.mem_finRange k) hit hz b
    simpa [hlt] using h
  · have hz (j : Fin q) (_ : j ∈ List.finRange q) :
        decide (thresholdTerm q n value j.val) = false := by
      have hnot : ¬ thresholdTerm q n value j.val := fun h => hlt (thresholdTerm_lt hn hv h)
      simp [hnot]
    simpa [hlt] using foldToggle_zero _ (List.finRange q) hz b

/-- Terms are appended in the same low-to-high order as the Python emitter. -/
def thresholdPrefixWord {q N : ℕ} (label : Fin q → Fin N) (t : Fin N)
    (ws : List (Fin N)) (n : ℕ) : List (Fin q) → List FiniteGateCode
  | [] => []
  | i :: is => (if n.testBit i.val then comparatorTerm label t ws n i else []) ++
      thresholdPrefixWord label t ws n is

private theorem target_ne_label {q N : ℕ} (label : Fin q → Fin N) (t : Fin N)
    (ws : List (Fin N)) (hd : (t :: ((List.finRange q).map label ++ ws)).Nodup) (i : Fin q) :
    t ≠ label i := by
  intro h
  exact hd.notMem (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, h.symm⟩))

private theorem target_ne_work {q N : ℕ} (label : Fin q → Fin N) (t : Fin N)
    (ws : List (Fin N)) (hd : (t :: ((List.finRange q).map label ++ ws)).Nodup)
    (w : Fin N) (hw : w ∈ ws) : t ≠ w := by
  intro h
  exact hd.notMem (List.mem_append_right _ (h ▸ hw))

private theorem thresholdPrefixWord_action {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (t : Fin N) (ws : List (Fin N))
    (hd : (t :: ((List.finRange q).map label ++ ws)).Nodup) (hw : q - 1 ≤ ws.length)
    (n value : ℕ) (is : List (Fin q)) (x : Reg N)
    (he : ∀ j : Fin q, x (label j) = value.testBit j.val) (hc : ∀ w ∈ ws, x w = false) :
    ApplyGate (finiteCodeWordMatrix N (thresholdPrefixWord label t ws n is)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t
        (foldToggle (fun i : Fin q => decide (thresholdTerm q n value i.val)) is (x t))) := by
  induction is generalizing x with
  | nil => simp [thresholdPrefixWord, finiteCodeWordMatrix, applyGate_one, foldToggle]
  | cons i is ih =>
    cases hni : n.testBit i.val with
    | false =>
      have hp : decide (thresholdTerm q n value i.val) = false := by
        simp [thresholdTerm, hni]
      simpa [thresholdPrefixWord, hni, foldToggle, hp] using ih x he hc
    | true =>
      have hterm := comparatorTerm_action label hinj t ws hd hw n value i hni x he hc
      rw [finite_phase_word_run] at hterm
      let value' := x t ^^ decide (thresholdTerm q n value i.val)
      have he' : ∀ j : Fin q, Function.update x t value' (label j) = value.testBit j.val := by
        intro j
        rw [Function.update_of_ne (Ne.symm (target_ne_label label t ws hd j)), he]
      have hc' : ∀ w ∈ ws, Function.update x t value' w = false := by
        intro w hm
        rw [Function.update_of_ne (Ne.symm (target_ne_work label t ws hd w hm)), hc w hm]
      rw [thresholdPrefixWord, if_pos hni, finiteWordMatrix_append, applyGate_mul, hterm]
      have hh := ih (Function.update x t value') he' hc'
      simpa only [foldToggle, Function.update_self, Function.update_idem, value'] using hh

/-- Includes the exact-power-of-two branch; no label-padding branch is dropped. -/
def labelComparator {q N : ℕ} (label : Fin q → Fin N) (t : Fin N) (ws : List (Fin N))
    (n : ℕ) : List FiniteGateCode :=
  if n = 2 ^ q then [.x t.val] else thresholdPrefixWord label t ws n (List.finRange q)

/-- Natural label value in the actual low-bit-first wire order. -/
def labelValue {q N : ℕ} (label : Fin q → Fin N) (x : Reg N) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Fin q => x (label i)))).toNat

private theorem labelValue_lt {q N : ℕ} (label : Fin q → Fin N) (x : Reg N) :
    labelValue label x < 2 ^ q := by
  simpa [labelValue] using
    (BitVec.ofBoolListLE (List.ofFn (fun i : Fin q => x (label i)))).isLt

private theorem labelValue_bit {q N : ℕ} (label : Fin q → Fin N) (x : Reg N) (i : Fin q) :
    x (label i) = (labelValue label x).testBit i.val := by
  change x (label i) =
    (BitVec.ofBoolListLE (List.ofFn (fun j : Fin q => x (label j)))).getLsbD i.val
  rw [BitVec.getLsbD_ofBoolListLE]
  simp [List.getD, i.isLt]

/-- Public bit/width bridge for the actual little-endian physical label. -/
theorem labelValue_coordinates {q N : ℕ} (label : Fin q → Fin N) (x : Reg N) :
    labelValue label x < 2 ^ q ∧
      ∀ i : Fin q, x (label i) = (labelValue label x).testBit i.val :=
  ⟨labelValue_lt label x, labelValue_bit label x⟩

/-- Full threshold semantics for every clean physical input basis vector. -/
theorem labelComparator_action {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (t : Fin N) (ws : List (Fin N))
    (hd : (t :: ((List.finRange q).map label ++ ws)).Nodup) (hw : q - 1 ≤ ws.length)
    (n : ℕ) (hn : n ≤ 2 ^ q) (x : Reg N) (hc : ∀ w ∈ ws, x w = false) :
    Run 1 (finiteCodeCircuit N (labelComparator label t ws n)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ decide (labelValue label x < n))) := by
  by_cases hp : n = 2 ^ q
  · subst n
    have hlt := labelValue_lt label x
    have h := rawMultiX_action t [] [] (by simp) (by simp) x (by simp)
    simpa [labelComparator, rawMultiX, finite_phase_word_run, hlt] using h
  · have hnlt : n < 2 ^ q := by omega
    rw [labelComparator, if_neg hp, finite_phase_word_run,
      thresholdPrefixWord_action label hinj t ws hd hw n (labelValue label x)
        (List.finRange q) x (labelValue_bit label x) hc,
      threshold_fold hnlt (labelValue_lt label x)]


private theorem comparatorTerm_legal {q N : ℕ} (label : Fin q → Fin N) (t : Fin N)
    (ws : List (Fin N)) (hd : (t :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (n : ℕ) (i : Fin q) :
    finiteWordLegal N (comparatorTerm label t ws n i) = true :=
  maskedMultiX_legal t _ _ ws (term_layout label t ws hd i) (term_work_size label i ws hw)

private theorem thresholdPrefixWord_legal {q N : ℕ} (label : Fin q → Fin N) (t : Fin N)
    (ws : List (Fin N)) (hd : (t :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (n : ℕ) (is : List (Fin q)) :
    finiteWordLegal N (thresholdPrefixWord label t ws n is) = true := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have ht := comparatorTerm_legal label t ws hd hw n i
    cases hni : n.testBit i.val with
    | false =>
      have hnot : ¬ n.testBit i.val = true := by simp [hni]
      simpa only [thresholdPrefixWord, if_neg hnot, List.nil_append] using ih
    | true =>
      simpa only [thresholdPrefixWord, if_pos hni, finiteWordLegal, List.all_append,
        Bool.and_eq_true] using And.intro ht ih

theorem labelComparator_legal {q N : ℕ} (label : Fin q → Fin N) (t : Fin N)
    (ws : List (Fin N)) (hd : (t :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (n : ℕ) :
    finiteWordLegal N (labelComparator label t ws n) = true := by
  unfold labelComparator
  split
  · simp [finiteWordLegal, finiteCodeLegal, t.isLt]
  · exact thresholdPrefixWord_legal label t ws hd hw n _

def comparatorTermCost {q N : ℕ} (label : Fin q → Fin N) (n : ℕ) (i : Fin q) : ℕ :=
  2 * (termNegative label n i).length +
    (if (termControls label i).length = 2 then 15 else 30 * ((termControls label i).length - 1) + 1)

def labelComparatorCost {q N : ℕ} (label : Fin q → Fin N) (n : ℕ) : ℕ :=
  if n = 2 ^ q then 1 else
    ((List.finRange q).map (fun i => if n.testBit i.val then comparatorTermCost label n i else 0)).sum

private theorem thresholdPrefixWord_length {q N : ℕ} (label : Fin q → Fin N)
    (t : Fin N) (ws : List (Fin N)) (hw : q - 1 ≤ ws.length) (n : ℕ) (is : List (Fin q)) :
    (thresholdPrefixWord label t ws n is).length =
      (is.map (fun i => if n.testBit i.val then comparatorTermCost label n i else 0)).sum := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have ht := maskedMultiX_length t (termControls label i) (termNegative label n i) ws
      (term_work_size label i ws hw)
    cases hni : n.testBit i.val <;>
      simp [thresholdPrefixWord, hni, comparatorTerm, ht, ih, comparatorTermCost]

theorem labelComparator_length {q N : ℕ} (label : Fin q → Fin N) (t : Fin N)
    (ws : List (Fin N)) (hw : q - 1 ≤ ws.length) (n : ℕ) :
    (labelComparator label t ws n).length = labelComparatorCost label n := by
  unfold labelComparator labelComparatorCost
  split
  · rfl
  · exact thresholdPrefixWord_length label t ws hw n _

/-- One emitted word supplies physical validity, exact paid resources and full clean semantics. -/
theorem label_comparator_endpoint {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (t : Fin N) (ws : List (Fin N))
    (hd : (t :: ((List.finRange q).map label ++ ws)).Nodup) (hw : q - 1 ≤ ws.length)
    (n : ℕ) (hn : n ≤ 2 ^ q) :
    finiteWordLegal N (labelComparator label t ws n) = true ∧
      QueryCount (finiteCodeCircuit N (labelComparator label t ws n)) = 0 ∧
      GateCount (finiteCodeCircuit N (labelComparator label t ws n)) = labelComparatorCost label n ∧
      ∀ x : Reg N, (∀ w ∈ ws, x w = false) →
        Run 1 (finiteCodeCircuit N (labelComparator label t ws n)) (Qatlib.Foundations.PureStateMath.Ket x) =
          Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ decide (labelValue label x < n))) := by
  refine ⟨labelComparator_legal label t ws hd hw n,
    (finiteCodeCircuit_counts N _).1, ?_, ?_⟩
  · rw [(finiteCodeCircuit_counts N _).2, labelComparator_length label t ws hw n]
  · intro x hx
    exact labelComparator_action label hinj t ws hd hw n hn x hx

private theorem comparatorTermCost_le {q N : ℕ} (label : Fin q → Fin N) (n : ℕ) (i : Fin q) :
    comparatorTermCost label n i ≤ 32 * q + 1 := by
  have hi : (termIndices i).length ≤ q := by
    simpa [termIndices] using List.length_filter_le (fun j : Fin q => decide (i.val ≤ j.val))
      (List.finRange q)
  have hc : (termControls label i).length ≤ q := by simpa [termControls] using hi
  have hn : (termNegative label n i).length ≤ q := by
    simpa [termNegative] using
      (List.length_filter_le (fun j : Fin q => decide (j = i) || !n.testBit j.val)
        (termIndices i)).trans hi
  have hs : (termControls label i).length - 1 ≤ q := (Nat.sub_le _ _).trans hc
  unfold comparatorTermCost
  split <;> omega

private theorem comparatorBill_sum_le {q N : ℕ} (label : Fin q → Fin N) (n : ℕ)
    (is : List (Fin q)) :
    (is.map (fun i => if n.testBit i.val then comparatorTermCost label n i else 0)).sum ≤
      is.length * (32 * q + 1) := by
  induction is with
  | nil => simp
  | cons i is ih =>
    have ht : (if n.testBit i.val then comparatorTermCost label n i else 0) ≤ 32 * q + 1 := by
      split
      · exact comparatorTermCost_le label n i
      · omega
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    calc
      _ ≤ (32 * q + 1) + is.length * (32 * q + 1) := Nat.add_le_add ht ih
      _ = is.length * (32 * q + 1) + (32 * q + 1) := Nat.add_comm _ _
      _ = (is.length + 1) * (32 * q + 1) := by rw [Nat.add_mul, Nat.one_mul]

/-- A uniform elementary-gate bound, not a unit-cost comparator call. -/
theorem labelComparatorCost_le {q N : ℕ} (label : Fin q → Fin N) (n : ℕ) :
    labelComparatorCost label n ≤ 1 + q * (32 * q + 1) := by
  unfold labelComparatorCost
  split
  · omega
  · have h := comparatorBill_sum_le label n (List.finRange q)
    simp only [List.length_finRange] at h
    exact h.trans (Nat.le_add_left _ _)

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
