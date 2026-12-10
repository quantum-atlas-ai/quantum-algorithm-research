import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelLayout
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # The literal bounded label retry as an observed quantum execution

This finite tree denotes the quantum actions of the compact controller. It is
not a polynomial-size representation of that controller. Classical guards after
success have no quantum action and are charged separately in the research proof.
Both measurement outcomes, including zero-mass histories, remain in the tree.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord

def labelReadWire {N : ℕ} (w : Fin N) (x : Reg N) : Fin 2 := if x w then 1 else 0

/-- Every emitted letter is a separate charged observed gate. -/
noncomputable def labelPrepend {N : ℕ} (word : List FiniteGateCode)
    (next : ObservedCircuit (Reg N)) : ObservedCircuit (Reg N) :=
  word.foldr (fun g p => .step (.gate (finiteCodeMatrix N g)) p) next

/-- Actual conditional X following a recorded computational-basis measurement. -/
noncomputable def labelResetMeasured {N : ℕ} (w : Fin N) (o : Fin 2)
    (next : ObservedCircuit (Reg N)) : ObservedCircuit (Reg N) :=
  if o = 0 then next else labelPrepend [.x w.val] next

/-- Measure and reset each failed label bit, in the emitter's order. -/
noncomputable def labelErase {N : ℕ} : List (Fin N) →
    ObservedCircuit (Reg N) → ObservedCircuit (Reg N)
  | [], next => next
  | w :: ws, next => .measure 2 (labelReadWire w)
      (fun o => labelResetMeasured w o (labelErase ws next))

def labelFairWord {q N : ℕ} (label : Fin q → Fin N) : List FiniteGateCode :=
  (List.finRange q).map (fun j => .h (label j).val)

/-- Unroll only for quantum denotation: success halts; final failure remains. -/
noncomputable def labelRetryCore {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (work : List (Fin N)) (n : ℕ) : ℕ → ObservedCircuit (Reg N)
  | 0 => .halt false
  | k + 1 => labelPrepend (labelFairWord label ++ labelComparator label flag work n)
      (.measure 2 (labelReadWire flag) (fun o =>
        if o = 0 then labelErase ((List.finRange q).map label)
          (labelRetryCore label flag work n k)
        else labelResetMeasured flag o (.halt true)))

/-- The actual full-threshold early return emits Hadamards, not a comparator. -/
noncomputable def labelRetryProgram {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (work : List (Fin N)) (n k : ℕ) : ObservedCircuit (Reg N) :=
  if n = 2 ^ q then labelPrepend (labelFairWord label) (.halt true)
  else labelRetryCore label flag work n k

theorem labelFairWord_legal {q N : ℕ} (label : Fin q → Fin N) :
    finiteWordLegal N (labelFairWord label) = true := by
  simp [finiteWordLegal, labelFairWord, List.all_map, Function.comp_def,
    finiteCodeLegal]

@[simp] theorem labelFairWord_length {q N : ℕ} (label : Fin q → Fin N) :
    (labelFairWord label).length = q := by simp [labelFairWord]

theorem labelPrepend_wellFormed {N : ℕ} (word : List FiniteGateCode)
    (next : ObservedCircuit (Reg N)) (hw : finiteWordLegal N word = true)
    (hp : observedWellFormed next) : observedWellFormed (labelPrepend word next) := by
  induction word with
  | nil => exact hp
  | cons g word ih =>
    have h : finiteCodeLegal N g = true ∧ finiteWordLegal N word = true := by
      simpa [finiteWordLegal] using hw
    exact ⟨finiteCodeMatrix_unitary N g h.1, ih h.2⟩

theorem labelResetMeasured_wellFormed {N : ℕ} (w : Fin N) (o : Fin 2)
    (next : ObservedCircuit (Reg N)) (hp : observedWellFormed next) :
    observedWellFormed (labelResetMeasured w o next) := by
  by_cases ho : o = 0
  · simpa [labelResetMeasured, ho] using hp
  · rw [labelResetMeasured, if_neg ho]
    apply labelPrepend_wellFormed _ _ _ hp
    simp [finiteWordLegal, finiteCodeLegal, w.isLt]

theorem labelErase_wellFormed {N : ℕ} (ws : List (Fin N))
    (next : ObservedCircuit (Reg N)) (hp : observedWellFormed next) :
    observedWellFormed (labelErase ws next) := by
  induction ws with
  | nil => exact hp
  | cons w ws ih => exact fun o => labelResetMeasured_wellFormed w o _ ih

theorem labelRetryProgram_wellFormed {q N : ℕ} (label : Fin q → Fin N)
    (flag : Fin N) (work : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (n k : ℕ) :
    observedWellFormed (labelRetryProgram label flag work n k) := by
  have hc := labelComparator_legal label flag work hd hw n
  have hword : finiteWordLegal N (labelFairWord label ++
      labelComparator label flag work n) = true := by
    change (labelFairWord label ++ labelComparator label flag work n).all _ = true
    rw [List.all_append]
    change (finiteWordLegal N (labelFairWord label) &&
      finiteWordLegal N (labelComparator label flag work n)) = true
    rw [labelFairWord_legal, hc]
    rfl
  have hcore : ∀ j, observedWellFormed (labelRetryCore label flag work n j) := by
    intro j
    induction j with
    | zero => trivial
    | succ j ih =>
      apply labelPrepend_wellFormed _ _ hword
      intro o
      by_cases ho : o = 0
      · simpa [ho] using labelErase_wellFormed ((List.finRange q).map label) _ ih
      · simpa [ho] using labelResetMeasured_wellFormed flag o (.halt true) True.intro
  unfold labelRetryProgram
  split
  · exact labelPrepend_wellFormed _ _ (labelFairWord_legal _) True.intro
  · exact hcore k

/-- Keep every actual trace field; in particular zero-probability paths are not removed. -/
theorem labelPrepend_traces {N : ℕ} (word : List FiniteGateCode)
    (next : ObservedCircuit (Reg N)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    observedTraces 1 (labelPrepend word next) ψ =
      (observedTraces 1 next (Run 1 (finiteCodeCircuit N word) ψ)).map
        (fun t => { t with gates := t.gates + word.length }) := by
  induction word generalizing ψ with
  | nil => simp [labelPrepend, finiteCodeCircuit]
  | cons g word ih =>
    simp only [labelPrepend, List.foldr_cons, observedTraces]
    rw [show List.foldr (fun g p => Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit.step (.gate (finiteCodeMatrix N g)) p)
      next word = labelPrepend word next from rfl, ih, List.map_map]
    change (observedTraces 1 next
      (Run 1 (finiteCodeCircuit N word) (ApplyGate (finiteCodeMatrix N g) ψ))).map
        (fun t => {t with gates := (t.gates + word.length) + 1}) =
      (observedTraces 1 next
      (Run 1 (finiteCodeCircuit N word) (ApplyGate (finiteCodeMatrix N g) ψ))).map
        (fun t => {t with gates := t.gates + (word.length + 1)})
    simp only [Nat.add_assoc]

private def labelPathsBound {N : ℕ} (p : ObservedCircuit (Reg N)) (g h : ℕ) : Prop :=
  ∀ ψ t, t ∈ observedTraces 1 p ψ → t.queries = 0 ∧ t.gates ≤ g ∧ t.measurements ≤ h

private theorem halt_bound {N : ℕ} (b : Bool) :
    labelPathsBound (Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit.halt (I := Reg N) b) 0 0 := by
  intro ψ t ht
  simp only [observedTraces, List.mem_singleton] at ht
  subst t
  simp

private theorem prepend_bound {N : ℕ} (word : List FiniteGateCode)
    (p : ObservedCircuit (Reg N)) (g h : ℕ) (hp : labelPathsBound p g h) :
    labelPathsBound (labelPrepend word p) (g + word.length) h := by
  intro ψ t ht
  rw [labelPrepend_traces] at ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  obtain ⟨hq, hg, hh⟩ := hp _ s hs
  exact ⟨hq, Nat.add_le_add_right hg _, hh⟩

private theorem reset_bound {N : ℕ} (w : Fin N) (o : Fin 2)
    (p : ObservedCircuit (Reg N)) (g h : ℕ) (hp : labelPathsBound p g h) :
    labelPathsBound (labelResetMeasured w o p) (g + 1) h := by
  by_cases ho : o = 0
  · intro ψ t ht
    obtain ⟨hq, hg, hh⟩ := hp ψ t (by simpa [labelResetMeasured, ho] using ht)
    exact ⟨hq, by omega, hh⟩
  · simpa [labelResetMeasured, ho] using prepend_bound [.x w.val] p g h hp

private theorem measure_bound {N : ℕ} (w : Fin N)
    (next : Fin 2 → ObservedCircuit (Reg N)) (g h : ℕ)
    (hp : ∀ o, labelPathsBound (next o) g h) :
    labelPathsBound (.measure 2 (labelReadWire w) next) g (h + 1) := by
  intro ψ t ht
  simp only [observedTraces, List.mem_flatten, List.mem_ofFn] at ht
  obtain ⟨ts, ⟨o, rfl⟩, ht⟩ := ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  obtain ⟨hq, hg, hh⟩ := hp o _ s hs
  exact ⟨hq, hg, Nat.add_le_add_right hh 1⟩

private theorem erase_bound {N : ℕ} (ws : List (Fin N))
    (p : ObservedCircuit (Reg N)) (g h : ℕ) (hp : labelPathsBound p g h) :
    labelPathsBound (labelErase ws p) (g + ws.length) (h + ws.length) := by
  induction ws with
  | nil => simpa [labelErase] using hp
  | cons w ws ih =>
    simpa only [labelErase, List.length_cons, Nat.add_assoc] using
      measure_bound w _ (g + ws.length + 1) (h + ws.length)
        (fun o => reset_bound w o _ _ _ ih)

/-- Actual gates followed by measurement/reset: every path, including zero-mass
leaves, pays for each possible reset and contains no oracle call. -/
theorem labelPrependErase_paths {N : ℕ} (word : List FiniteGateCode)
    (ws : List (Fin N)) (b : Bool) :
    ∀ ψ t, t ∈ observedTraces 1 (labelPrepend word (labelErase ws (.halt b))) ψ →
      t.queries = 0 ∧ t.gates ≤ word.length + ws.length ∧ t.measurements ≤ ws.length := by
  simpa only [labelPathsBound, Nat.zero_add, Nat.add_comm ws.length] using
    prepend_bound word _ _ _ (erase_bound ws (.halt b) 0 0 (halt_bound b))

/-- The actual paid word and complete measured/reset erasure can precede any
continuation. Every syntactic path retains the continuation's costs. -/
theorem labelPrependErase_continue_paths {N : ℕ} (word : List FiniteGateCode)
    (ws : List (Fin N)) (p : ObservedCircuit (Reg N)) (g h : ℕ)
    (hp : ∀ ψ t, t ∈ observedTraces 1 p ψ →
      t.queries = 0 ∧ t.gates ≤ g ∧ t.measurements ≤ h) :
    ∀ ψ t, t ∈ observedTraces 1 (labelPrepend word (labelErase ws p)) ψ →
      t.queries = 0 ∧ t.gates ≤ g + word.length + ws.length ∧
        t.measurements ≤ h + ws.length := by
  simpa only [labelPathsBound, Nat.add_assoc, Nat.add_comm ws.length word.length] using
    prepend_bound word _ _ _ (erase_bound ws p g h hp)

/-- Bounds the same full execution, including impossible branches and paid resets. -/
theorem labelRetryProgram_paths {q N : ℕ} (label : Fin q → Fin N)
    (flag : Fin N) (work : List (Fin N)) (hw : q - 1 ≤ work.length) (n k : ℕ) :
    ∀ ψ t, t ∈ observedTraces 1 (labelRetryProgram label flag work n k) ψ →
      t.queries = 0 ∧
      t.gates ≤ (if n = 2 ^ q then q else k * (2 * q + labelComparatorCost label n + 1)) ∧
      t.measurements ≤ (if n = 2 ^ q then 0 else k * (q + 1)) := by
  have hcore : ∀ j, labelPathsBound (labelRetryCore label flag work n j)
      (j * (2 * q + labelComparatorCost label n + 1)) (j * (q + 1)) := by
    intro j
    induction j with
    | zero => simpa [labelRetryCore] using halt_bound (N := N) false
    | succ j ih =>
      have htail : labelPathsBound
          (.measure 2 (labelReadWire flag) (fun o =>
            if o = 0 then labelErase ((List.finRange q).map label)
              (labelRetryCore label flag work n j)
            else labelResetMeasured flag o (.halt true)))
          (j * (2 * q + labelComparatorCost label n + 1) + q + 1)
          (j * (q + 1) + q + 1) := by
        apply measure_bound flag
        intro o
        by_cases ho : o = 0
        · have hb := erase_bound ((List.finRange q).map label) _ _ _ ih
          intro ψ t ht
          obtain ⟨hq, hg, hh⟩ := hb ψ t (by simpa [ho] using ht)
          simp only [List.length_map, List.length_finRange] at hg hh
          exact ⟨hq, by omega, hh⟩
        · have hb := reset_bound flag o (.halt true) 0 0 (halt_bound true)
          intro ψ t ht
          obtain ⟨hq, hg, hh⟩ := hb ψ t (by simpa [ho] using ht)
          exact ⟨hq, by omega, by omega⟩
      have hb := prepend_bound (labelFairWord label ++ labelComparator label flag work n)
        _ _ _ htail
      intro ψ t ht
      obtain ⟨hq, hg, hh⟩ := hb ψ t ht
      simp only [List.length_append, labelFairWord_length,
        labelComparator_length label flag work hw n] at hg
      refine ⟨hq, hg.trans (le_of_eq ?_), hh.trans (le_of_eq ?_)⟩ <;> ring
  unfold labelRetryProgram
  split
  · rename_i hn
    have hb := prepend_bound (N := N) (labelFairWord label) (.halt true) 0 0 (halt_bound true)
    intro ψ t ht
    simpa only [if_pos hn, labelFairWord_length, Nat.zero_add] using hb ψ t ht
  · rename_i hn
    intro ψ t ht
    simpa only [if_neg hn] using hcore k ψ t ht

/-- Literal layout of the growing-graph emitter; retry count is kept explicit. -/
noncomputable def compilerLabelProgram (n degree k : ℕ) :
    ObservedCircuit (Reg (compilerQubits n (labelBits n) degree)) :=
  labelRetryProgram (compilerLabelWire n (labelBits n) degree)
    (compilerFlag n (labelBits n) degree) (compilerWork n (labelBits n) degree) n k

/-- The actual finite observed program is legal and every path pays its letters,
measurements and resets. This is a quantum execution bound, not controller storage. -/
theorem compiler_label_observed_endpoint (n degree k : ℕ) :
    let q := labelBits n
    let label := compilerLabelWire n q degree
    observedWellFormed (compilerLabelProgram n degree k) ∧
      ∀ ψ t, t ∈ observedTraces 1 (compilerLabelProgram n degree k) ψ →
        t.queries = 0 ∧
        t.gates ≤ (if n = 2 ^ q then q else k * (2 * q + labelComparatorCost label n + 1)) ∧
        t.measurements ≤ (if n = 2 ^ q then 0 else k * (q + 1)) := by
  obtain ⟨hd, hw⟩ := compiler_label_layout n (labelBits n) degree
  exact ⟨labelRetryProgram_wellFormed _ _ _ hd hw n k,
    labelRetryProgram_paths _ _ _ hw n k⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
