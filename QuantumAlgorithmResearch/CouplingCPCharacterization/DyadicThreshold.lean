import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicControl
import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelComparator
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Actual dyadic binary-prefix comparison

Only the binary predicate is reused from the label comparator. The literal
middle word is `mcxCode`, including its internal two-control shortcut.
The workspace bound here is satisfied by the dyadic compiler's b work bits;
`mcx_endpoint` separately retains the sharper q-2 minimal requirement.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle

private theorem negative_action {N : ℕ} (negative : List (Fin N)) (x : Reg N) :
    ApplyGate (finiteCodeWordMatrix N (negativeWord negative)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (flipBasis negative x) := by
  induction negative generalizing x with
  | nil => simp [negativeWord, finiteCodeWordMatrix, flipBasis, applyGate_one]
  | cons w ws ih =>
    have hx := rawMultiX_action w [] [] (by simp) (by simp) x (by simp)
    simp only [rawMultiX, List.all_nil, Bool.xor_true] at hx
    change ApplyGate (finiteCodeWordMatrix N ([.x w.val] ++ negativeWord ws)) (Qatlib.Foundations.PureStateMath.Ket x) = _
    rw [finiteWordMatrix_append, applyGate_mul, hx, ih]
    rfl

private theorem flip_outside {N : ℕ} (negative : List (Fin N)) (x : Reg N)
    (v : Fin N) (hv : v ∉ negative) : flipBasis negative x v = x v := by
  induction negative generalizing x with
  | nil => rfl
  | cons w ws ih =>
    have hne : v ≠ w := by intro h; subst v; exact hv (by simp)
    rw [flipBasis, ih _ (fun h => hv (by simp [h])), Function.update_of_ne hne]

/-- Paid X conjugations around the new, actual middle word. -/
def maskedCode {N : ℕ} (t : Fin N) (cs negative ws : List (Fin N)) : List FiniteGateCode :=
  negativeWord negative ++ mcxCode t cs ws ++ negativeWord negative.reverse

private theorem maskedCode_eq_old {N : ℕ} (t : Fin N) (cs negative ws : List (Fin N))
    (hd : (t :: (cs ++ ws)).Nodup) (hs : negative ⊆ cs)
    (hw : cs.length - 1 ≤ ws.length) (x : Reg N) (hc : ∀ w ∈ ws, x w = false) :
    ApplyGate (finiteCodeWordMatrix N (maskedCode t cs negative ws)) (Qatlib.Foundations.PureStateMath.Ket x) =
      ApplyGate (finiteCodeWordMatrix N (maskedMultiX t cs negative ws)) (Qatlib.Foundations.PureStateMath.Ket x) := by
  have clean : ∀ w ∈ ws, flipBasis negative x w = false := by
    intro w hm
    have hneg : w ∉ negative := by
      intro h
      exact (List.disjoint_left.mp hd.of_cons.disjoint) (hs h) hm
    rw [flip_outside negative x w hneg, hc w hm]
  have hnew := mcxCode_action t cs ws hd (by omega) (flipBasis negative x) clean
  have hold := multiX_action t cs ws hd hw (flipBasis negative x) clean
  simp only [maskedCode, maskedMultiX, finiteWordMatrix_append, applyGate_mul,
    negative_action]
  rw [hnew, hold]

private theorem term_layout {q N : ℕ} (label : Fin q → Fin N) (t : Fin N)
    (ws : List (Fin N)) (hd : (t :: ((List.finRange q).map label ++ ws)).Nodup) (i : Fin q) :
    (t :: (termControls label i ++ ws)).Nodup := by
  have hs : List.Sublist (termIndices i) (List.finRange q) := List.filter_sublist
  exact hd.sublist (List.cons_sublist_cons.mpr ((hs.map label).append_right ws))

private theorem term_work {q N : ℕ} (label : Fin q → Fin N) (i : Fin q)
    (ws : List (Fin N)) (hw : q - 1 ≤ ws.length) :
    (termControls label i).length - 1 ≤ ws.length := by
  have h : (termIndices i).length ≤ q := by
    simpa [termIndices] using List.length_filter_le (fun j : Fin q => decide (i.val ≤ j.val))
      (List.finRange q)
  simpa [termControls] using (Nat.sub_le_sub_right h 1).trans hw

private theorem negative_subset {q N : ℕ} (label : Fin q → Fin N) (n : ℕ) (i : Fin q) :
    termNegative label n i ⊆ termControls label i := by
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
  exact List.mem_map.mpr ⟨j, (List.mem_filter.mp hj).1, rfl⟩

def termCode {q N : ℕ} (label : Fin q → Fin N) (t : Fin N) (ws : List (Fin N))
    (n : ℕ) (i : Fin q) : List FiniteGateCode :=
  maskedCode t (termControls label i) (termNegative label n i) ws

private theorem term_eq_old {q N : ℕ} (label : Fin q → Fin N) (t : Fin N)
    (ws : List (Fin N)) (hd : (t :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (n : ℕ) (i : Fin q)
    (x : Reg N) (hc : ∀ w ∈ ws, x w = false) :
    ApplyGate (finiteCodeWordMatrix N (termCode label t ws n i)) (Qatlib.Foundations.PureStateMath.Ket x) =
      ApplyGate (finiteCodeWordMatrix N (comparatorTerm label t ws n i)) (Qatlib.Foundations.PureStateMath.Ket x) :=
  maskedCode_eq_old t _ _ ws (term_layout label t ws hd i) (negative_subset label n i)
    (term_work label i ws hw) x hc

/-- Same low-to-high suffix order, but the literal dyadic MCX at every term. -/
def prefixCode {q N : ℕ} (label : Fin q → Fin N) (t : Fin N) (ws : List (Fin N))
    (n : ℕ) : List (Fin q) → List FiniteGateCode
  | [] => []
  | i :: is => (if n.testBit i.val then termCode label t ws n i else []) ++
      prefixCode label t ws n is

private theorem prefix_eq_old {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (t : Fin N) (ws : List (Fin N))
    (hd : (t :: ((List.finRange q).map label ++ ws)).Nodup) (hw : q - 1 ≤ ws.length)
    (n : ℕ) (is : List (Fin q)) (x : Reg N) (hc : ∀ w ∈ ws, x w = false) :
    ApplyGate (finiteCodeWordMatrix N (prefixCode label t ws n is)) (Qatlib.Foundations.PureStateMath.Ket x) =
      ApplyGate (finiteCodeWordMatrix N (thresholdPrefixWord label t ws n is)) (Qatlib.Foundations.PureStateMath.Ket x) := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
    cases hni : n.testBit i.val with
    | false => simpa only [prefixCode, thresholdPrefixWord, hni, Bool.false_eq_true,
        if_false, List.nil_append] using ih x hc
    | true =>
      have hterm := comparatorTerm_action label hinj t ws hd hw n (labelValue label x) i hni x
        (labelValue_coordinates label x).2 hc
      rw [finite_phase_word_run] at hterm
      let value := x t ^^ decide (thresholdTerm q n (labelValue label x) i.val)
      have clean : ∀ w ∈ ws, Function.update x t value w = false := by
        intro w hm
        have hwt : w ≠ t := by
          intro h; subst w
          exact hd.notMem (List.mem_append_right _ hm)
        rw [Function.update_of_ne hwt, hc w hm]
      rw [prefixCode, thresholdPrefixWord, if_pos hni, if_pos hni]
      simp only [finiteWordMatrix_append, applyGate_mul]
      rw [term_eq_old label t ws hd hw n i x hc]
      simp only [hterm]
      exact ih _ clean

/-- The full-range branch is one real X; zero width and zero threshold are retained. -/
def comparatorCode {q N : ℕ} (label : Fin q → Fin N) (t : Fin N) (ws : List (Fin N))
    (n : ℕ) : List FiniteGateCode :=
  if n = 2 ^ q then [.x t.val] else prefixCode label t ws n (List.finRange q)

/-- Exact amplitudes for arbitrary initial flag, full register and clean work. -/
theorem comparatorCode_action {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (t : Fin N) (ws : List (Fin N))
    (hd : (t :: ((List.finRange q).map label ++ ws)).Nodup) (hw : q - 1 ≤ ws.length)
    (n : ℕ) (hn : n ≤ 2 ^ q) (x : Reg N) (hc : ∀ w ∈ ws, x w = false) :
    Run 1 (finiteCodeCircuit N (comparatorCode label t ws n)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ decide (labelValue label x < n))) := by
  have eqold : ApplyGate (finiteCodeWordMatrix N (comparatorCode label t ws n)) (Qatlib.Foundations.PureStateMath.Ket x) =
      ApplyGate (finiteCodeWordMatrix N (labelComparator label t ws n)) (Qatlib.Foundations.PureStateMath.Ket x) := by
    unfold comparatorCode labelComparator
    split
    · rfl
    · exact prefix_eq_old label hinj t ws hd hw n _ x hc
  rw [finite_phase_word_run, eqold, ← finite_phase_word_run]
  exact labelComparator_action label hinj t ws hd hw n hn x hc

private theorem negative_legal {N : ℕ} (negative : List (Fin N)) :
    finiteWordLegal N (negativeWord negative) = true := by
  apply List.all_eq_true.mpr
  intro g hg
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
  simp [finiteCodeLegal, w.isLt]

private theorem term_legal {q N : ℕ} (label : Fin q → Fin N) (t : Fin N)
    (ws : List (Fin N)) (hd : (t :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (n : ℕ) (i : Fin q) :
    finiteWordLegal N (termCode label t ws n i) = true := by
  have hw' := term_work label i ws hw
  have hm := mcxCode_legal t (termControls label i) ws (term_layout label t ws hd i) (by omega)
  simpa only [termCode, maskedCode, finiteWordLegal, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro (negative_legal _) hm) (negative_legal _)

private theorem prefix_legal {q N : ℕ} (label : Fin q → Fin N) (t : Fin N)
    (ws : List (Fin N)) (hd : (t :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (n : ℕ) (is : List (Fin q)) :
    finiteWordLegal N (prefixCode label t ws n is) = true := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have ht := term_legal label t ws hd hw n i
    cases hni : n.testBit i.val with
    | false => simpa only [prefixCode, hni, Bool.false_eq_true, if_false, List.nil_append] using ih
    | true => simpa only [prefixCode, hni, if_true, finiteWordLegal, List.all_append,
        Bool.and_eq_true] using And.intro ht ih

theorem comparatorCode_legal {q N : ℕ} (label : Fin q → Fin N) (t : Fin N)
    (ws : List (Fin N)) (hd : (t :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (n : ℕ) :
    finiteWordLegal N (comparatorCode label t ws n) = true := by
  unfold comparatorCode
  split
  · simp [finiteWordLegal, finiteCodeLegal, t.isLt]
  · exact prefix_legal label t ws hd hw n _

def termCost {q N : ℕ} (label : Fin q → Fin N) (n : ℕ) (i : Fin q) : ℕ :=
  2 * (termNegative label n i).length + mcxCost (termControls label i).length

def comparatorCost {q N : ℕ} (label : Fin q → Fin N) (n : ℕ) : ℕ :=
  if n = 2 ^ q then 1 else
    ((List.finRange q).map (fun i => if n.testBit i.val then termCost label n i else 0)).sum

private theorem term_length {q N : ℕ} (label : Fin q → Fin N) (t : Fin N)
    (ws : List (Fin N)) (hw : q - 1 ≤ ws.length) (n : ℕ) (i : Fin q) :
    (termCode label t ws n i).length = termCost label n i := by
  have hw' := term_work label i ws hw
  have hm := mcxCode_length t (termControls label i) ws (by omega)
  simp only [termCode, maskedCode, List.length_append, negativeWord, List.length_map,
    List.length_reverse, hm, termCost]
  omega

private theorem prefix_length {q N : ℕ} (label : Fin q → Fin N) (t : Fin N)
    (ws : List (Fin N)) (hw : q - 1 ≤ ws.length) (n : ℕ) (is : List (Fin q)) :
    (prefixCode label t ws n is).length =
      (is.map (fun i => if n.testBit i.val then termCost label n i else 0)).sum := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    cases hni : n.testBit i.val <;>
      simp [prefixCode, hni, term_length label t ws hw n i, ih]

theorem comparatorCode_length {q N : ℕ} (label : Fin q → Fin N) (t : Fin N)
    (ws : List (Fin N)) (hw : q - 1 ≤ ws.length) (n : ℕ) :
    (comparatorCode label t ws n).length = comparatorCost label n := by
  unfold comparatorCode comparatorCost
  split
  · rfl
  · exact prefix_length label t ws hw n _

/-- The actual dyadic comparator, full amplitude action and literal bill. -/
theorem comparator_endpoint {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (t : Fin N) (ws : List (Fin N))
    (hd : (t :: ((List.finRange q).map label ++ ws)).Nodup) (hw : q - 1 ≤ ws.length)
    (n : ℕ) (hn : n ≤ 2 ^ q) :
    finiteWordLegal N (comparatorCode label t ws n) = true ∧
      QueryCount (finiteCodeCircuit N (comparatorCode label t ws n)) = 0 ∧
      GateCount (finiteCodeCircuit N (comparatorCode label t ws n)) = comparatorCost label n ∧
      ∀ x : Reg N, (∀ w ∈ ws, x w = false) →
        Run 1 (finiteCodeCircuit N (comparatorCode label t ws n)) (Qatlib.Foundations.PureStateMath.Ket x) =
          Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ decide (labelValue label x < n))) := by
  refine ⟨comparatorCode_legal label t ws hd hw n, (finiteCodeCircuit_counts N _).1, ?_, ?_⟩
  · rw [(finiteCodeCircuit_counts N _).2, comparatorCode_length label t ws hw n]
  · exact comparatorCode_action label hinj t ws hd hw n hn

private theorem negative_adjoint {N : ℕ} (negative : List (Fin N)) :
    finiteCodeWordMatrix N (negativeWord negative.reverse) =
      (finiteCodeWordMatrix N (negativeWord negative)).conjTranspose := by
  have hword : negativeWord negative.reverse = finiteWordAdjoint (negativeWord negative) := by
    simp [negativeWord, finiteWordAdjoint, List.map_reverse, List.map_map, finiteCodeAdjoint]
  rw [hword, finiteWordMatrix_adjoint N _ (negative_legal negative)]

private theorem term_selfadjoint {q N : ℕ} (label : Fin q → Fin N) (t : Fin N)
    (ws : List (Fin N)) (hd : (t :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (n : ℕ) (i : Fin q) :
    (finiteCodeWordMatrix N (termCode label t ws n i)).conjTranspose =
      finiteCodeWordMatrix N (termCode label t ws n i) := by
  have hw' := term_work label i ws hw
  have hm := mcxCode_selfadjoint t (termControls label i) ws (term_layout label t ws hd i) (by omega)
  simp only [termCode, maskedCode, finiteWordMatrix_append, negative_adjoint,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hm, Matrix.mul_assoc]

private theorem prefix_append {q N : ℕ} (label : Fin q → Fin N) (t : Fin N)
    (ws : List (Fin N)) (n : ℕ) (is js : List (Fin q)) :
    prefixCode label t ws n (is ++ js) = prefixCode label t ws n is ++ prefixCode label t ws n js := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [List.cons_append, prefixCode, ih, List.append_assoc]

private theorem prefix_reverse {q N : ℕ} (label : Fin q → Fin N) (t : Fin N)
    (ws : List (Fin N)) (hd : (t :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (n : ℕ) (is : List (Fin q)) :
    finiteCodeWordMatrix N (prefixCode label t ws n is.reverse) =
      (finiteCodeWordMatrix N (prefixCode label t ws n is)).conjTranspose := by
  induction is with
  | nil => simp [prefixCode, finiteCodeWordMatrix]
  | cons i is ih =>
    rw [List.reverse_cons, prefix_append, prefixCode, prefixCode]
    cases hni : n.testBit i.val with
    | false => simpa only [hni, Bool.false_eq_true, if_false, List.nil_append,
        prefixCode, List.append_nil] using ih
    | true =>
      simp only [hni, if_true, prefixCode, List.append_nil, finiteWordMatrix_append,
        Matrix.conjTranspose_mul, term_selfadjoint label t ws hd hw n i, ih]

/-- Literal lowering of reverse(native comparator): reverse the term order,
retaining each term's self-adjoint native gates and their positive CCX spelling. -/
def inverseComparatorCode {q N : ℕ} (label : Fin q → Fin N) (t : Fin N)
    (ws : List (Fin N)) (n : ℕ) : List FiniteGateCode :=
  if n = 2 ^ q then [.x t.val] else prefixCode label t ws n (List.finRange q).reverse

/-- Actual native reversal is an adjoint in full matrix semantics, with its
global phase intact. It is not identified with the literal adjoint list. -/
theorem inverseComparatorCode_matrix {q N : ℕ} (label : Fin q → Fin N) (t : Fin N)
    (ws : List (Fin N)) (hd : (t :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (n : ℕ) :
    finiteCodeWordMatrix N (inverseComparatorCode label t ws n) =
      (finiteCodeWordMatrix N (comparatorCode label t ws n)).conjTranspose := by
  unfold inverseComparatorCode comparatorCode
  split
  · simpa only [mcxCode] using (mcxCode_selfadjoint t [] [] (by simp) (by simp)).symm
  · exact prefix_reverse label t ws hd hw n _

theorem inverseComparatorCode_legal {q N : ℕ} (label : Fin q → Fin N) (t : Fin N)
    (ws : List (Fin N)) (hd : (t :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (n : ℕ) :
    finiteWordLegal N (inverseComparatorCode label t ws n) = true := by
  unfold inverseComparatorCode
  split
  · simp [finiteWordLegal, finiteCodeLegal, t.isLt]
  · exact prefix_legal label t ws hd hw n _

theorem inverseComparatorCode_length {q N : ℕ} (label : Fin q → Fin N) (t : Fin N)
    (ws : List (Fin N)) (hw : q - 1 ≤ ws.length) (n : ℕ) :
    (inverseComparatorCode label t ws n).length = comparatorCost label n := by
  unfold inverseComparatorCode comparatorCost
  split
  · rfl
  · rw [prefix_length label t ws hw n _, List.map_reverse, List.sum_reverse]

private theorem termCost_le {q N : ℕ} (label : Fin q → Fin N) (n : ℕ) (i : Fin q) :
    termCost label n i ≤ 32 * q + 1 := by
  have hi : (termIndices i).length ≤ q := by
    simpa [termIndices] using List.length_filter_le (fun j : Fin q => decide (i.val ≤ j.val))
      (List.finRange q)
  have hctrl : (termControls label i).length ≤ q := by simpa [termControls] using hi
  have hneg : (termNegative label n i).length ≤ q := by
    simpa [termNegative] using
      (List.length_filter_le (fun j : Fin q => decide (j = i) || !n.testBit j.val) (termIndices i)).trans hi
  unfold termCost mcxCost
  split_ifs <;> omega

private theorem cost_sum_le {q N : ℕ} (label : Fin q → Fin N) (n : ℕ) (is : List (Fin q)) :
    (is.map (fun i => if n.testBit i.val then termCost label n i else 0)).sum ≤
      is.length * (32 * q + 1) := by
  induction is with
  | nil => simp
  | cons i is ih =>
    have ht : (if n.testBit i.val then termCost label n i else 0) ≤ 32 * q + 1 := by
      split
      · exact termCost_le label n i
      · omega
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    calc
      _ ≤ (32 * q + 1) + is.length * (32 * q + 1) := Nat.add_le_add ht ih
      _ = is.length * (32 * q + 1) + (32 * q + 1) := Nat.add_comm _ _
      _ = (is.length + 1) * (32 * q + 1) := by rw [Nat.add_mul, Nat.one_mul]

theorem comparatorCost_le {q N : ℕ} (label : Fin q → Fin N) (n : ℕ) :
    comparatorCost label n ≤ 1 + q * (32 * q + 1) := by
  unfold comparatorCost
  split
  · omega
  · have h := cost_sum_le label n (List.finRange q)
    simp only [List.length_finRange] at h
    exact h.trans (Nat.le_add_left _ _)

/-- The actual two-control shortcut needs only `controls.length-2` work bits.
This includes the shared-basis emitter's separate reflection workspace. -/
theorem maskedCode_action_minimal {N : ℕ} (t : Fin N) (cs negative ws : List (Fin N))
    (hd : (t :: (cs ++ ws)).Nodup) (hn : negative.Nodup) (hs : negative ⊆ cs)
    (hw : cs.length - 2 ≤ ws.length) (x : Reg N) (hc : ∀ w ∈ ws, x w = false) :
    ApplyGate (finiteCodeWordMatrix N (maskedCode t cs negative ws)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ cs.all (fun v => x v ^^ decide (v ∈ negative)))) := by
  have ht : t ∉ negative := fun h => hd.notMem (List.mem_append_left _ (hs h))
  have clean : ∀ w ∈ ws, flipBasis negative x w = false := by
    intro w hm
    have hneg : w ∉ negative := fun h =>
      (List.disjoint_left.mp hd.of_cons.disjoint) (hs h) hm
    rw [flipBasis_value negative hn]
    simp [hneg, hc w hm]
  have uncompute (value : Bool) :
      flipBasis negative.reverse (Function.update (flipBasis negative x) t value) =
        Function.update x t value := by
    ext v
    rw [flipBasis_value negative.reverse (List.nodup_reverse.mpr hn)]
    simp only [List.mem_reverse]
    by_cases hv : v = t
    · subst v; simp [Function.update, ht]
    · rw [Function.update_of_ne hv, Function.update_of_ne hv, flipBasis_value negative hn]
      simp
  rw [maskedCode, finiteWordMatrix_append, finiteWordMatrix_append,
    applyGate_mul, applyGate_mul, negative_action,
    mcxCode_action t cs ws hd hw _ clean, negative_action, uncompute]
  have heq : flipBasis negative x = fun v => x v ^^ decide (v ∈ negative) :=
    funext (flipBasis_value negative hn x)
  rw [heq]
  simp [ht]

/-- The actual masked word, via the existing proved clean amplitude bridge.
The comparator-style work premise is satisfied by the compiler's paid work. -/
theorem maskedCode_action {N : ℕ} (t : Fin N) (cs negative ws : List (Fin N))
    (hd : (t :: (cs ++ ws)).Nodup) (hn : negative.Nodup) (hs : negative ⊆ cs)
    (hw : cs.length - 1 ≤ ws.length) (x : Reg N) (hc : ∀ w ∈ ws, x w = false) :
    ApplyGate (finiteCodeWordMatrix N (maskedCode t cs negative ws)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ cs.all (fun v => x v ^^ decide (v ∈ negative)))) := by
  rw [maskedCode_eq_old t cs negative ws hd hs hw x hc]
  exact maskedMultiX_action t cs negative ws hd hn hs hw x hc

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
