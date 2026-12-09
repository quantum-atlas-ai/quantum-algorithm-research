import QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualProgramCore
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Literal program legality and complete executed-path costs

This proves structural properties of the actual emitted adaptive program. It
is not yet its all-matrix source-channel comparison or approximation theorem.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

/-- Checked from the finite tags and addresses, not assumed as a gate-model field. -/
theorem contextual_word_legal (site : Bool) :
    finiteWordLegal 11 (contextualWord site) = true := by
  cases site <;> decide +kernel

/-- Count every inverse letter and every scaffold instruction. -/
theorem contextual_word_length (site : Bool) :
    (contextualWord site).length = if site then 976 else 975 := by
  cases site <;> decide +kernel

private theorem prependWord_wellFormed (word : List FiniteGateCode)
    (next : ObservedCircuit (Reg 11))
    (hword : finiteWordLegal 11 word = true) (hnext : observedWellFormed next) :
    observedWellFormed (prependWord word next) := by
  induction word with
  | nil => exact hnext
  | cons letter word ih =>
    have h : finiteCodeLegal 11 letter = true ∧ finiteWordLegal 11 word = true := by
      simpa [finiteWordLegal] using hword
    exact ⟨finiteCodeMatrix_unitary 11 letter h.1, ih h.2⟩

private theorem resetMeasured_wellFormed (wire : Fin 11) (outcome : Fin 2)
    (next : ObservedCircuit (Reg 11)) (hnext : observedWellFormed next) :
    observedWellFormed (resetMeasured wire.val outcome next) := by
  by_cases h : outcome = 0
  · simpa [resetMeasured, h] using hnext
  · simp only [resetMeasured, if_neg h]
    apply prependWord_wellFormed _ _ _ hnext
    simp [finiteWordLegal, finiteCodeLegal, wire.isLt]

/-- The actual one-wire measurements and all generated fixed gates are physical. -/
theorem contextual_program_wellFormed : observedWellFormed contextualProgram := by
  have henv : observedWellFormed eraseEnvironment := by
    intro a
    apply resetMeasured_wellFormed 5 a
    intro b
    exact resetMeasured_wellFormed 6 b _ True.intro
  intro site
  exact prependWord_wellFormed _ _ (contextual_word_legal _) henv

private theorem prependWord_traces (word : List FiniteGateCode)
    (next : ObservedCircuit (Reg 11)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg 11)) :
    observedTraces 1 (prependWord word next) ψ =
      (observedTraces 1 next (Run 1 (finiteCodeCircuit 11 word) ψ)).map
        (fun trace => { trace with gates := trace.gates + word.length }) := by
  induction word generalizing ψ with
  | nil => simp [prependWord, finiteCodeCircuit]
  | cons letter word ih =>
    rw [show prependWord (letter :: word) next =
      .step (.gate (finiteCodeMatrix 11 letter)) (prependWord word next) from rfl]
    rw [observedTraces, ih, List.map_map]
    change (observedTraces 1 next
        (Run 1 (finiteCodeCircuit 11 word) (ApplyGate (finiteCodeMatrix 11 letter) ψ))).map
          (fun trace => { trace with gates := (trace.gates + word.length) + 1 }) =
      (observedTraces 1 next
        (Run 1 (finiteCodeCircuit 11 word) (ApplyGate (finiteCodeMatrix 11 letter) ψ))).map
          (fun trace => { trace with gates := trace.gates + (word.length + 1) })
    simp only [Nat.add_assoc]

private def metadata (trace : BranchTrace (Reg 11)) : ℕ × ℕ × ℕ :=
  (trace.queries, trace.gates, trace.measurements)

private theorem eraseEnvironment_metadata (ψ : Qatlib.Foundations.PureStateMath.QState (Reg 11)) :
    (observedTraces 1 eraseEnvironment ψ).map metadata =
      [(0,0,2),(0,1,2),(0,1,2),(0,2,2)] := by
  simp [eraseEnvironment, resetMeasured, prependWord, observedTraces,
    List.ofFn_succ, metadata]

/-- Eight paths, including impossible zero-mass paths; no hidden reset or inverse fees. -/
theorem contextual_program_metadata (ψ : Qatlib.Foundations.PureStateMath.QState (Reg 11)) :
    ((observedTraces 1 contextualProgram ψ).map
      (fun trace => (trace.queries, trace.gates, trace.measurements))) =
      [(0,975,3),(0,976,3),(0,976,3),(0,977,3),
       (0,976,3),(0,977,3),(0,977,3),(0,978,3)] := by
  simp only [contextualProgram, observedTraces, List.ofFn_succ, List.ofFn_zero,
    List.flatten_cons, List.flatten_nil]
  simp only [prependWord_traces, List.map_map, Function.comp_def]
  change ((observedTraces 1 eraseEnvironment _).map (fun t =>
      (t.queries, t.gates + (contextualWord false).length, t.measurements + 1))) ++
    ((observedTraces 1 eraseEnvironment _).map (fun t =>
      (t.queries, t.gates + (contextualWord true).length, t.measurements + 1))) = _
  have hmap (φ : Qatlib.Foundations.PureStateMath.QState (Reg 11)) (k : ℕ) :
      (observedTraces 1 eraseEnvironment φ).map
          (fun t => (t.queries, t.gates+k, t.measurements+1)) =
        [(0,k,3),(0,k+1,3),(0,k+1,3),(0,k+2,3)] := by
    have h := congrArg (List.map (fun t : ℕ × ℕ × ℕ =>
      (t.1,t.2.1+k,t.2.2+1))) (eraseEnvironment_metadata φ)
    simpa [List.map_map, Function.comp_def, metadata, Nat.add_comm] using h
  rw [hmap, hmap, contextual_word_length, contextual_word_length]
  rfl

/-- Full frozen structural endpoint; no source-equivalence or error premise is inserted. -/
theorem program_endpoint :
    (∀ site : Bool,
      finiteWordLegal 11 (contextualWord site) = true ∧
      (contextualWord site).length = if site then 976 else 975) ∧
    observedWellFormed contextualProgram ∧
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Reg 11),
      ((observedTraces 1 contextualProgram ψ).map
        (fun trace => (trace.queries, trace.gates, trace.measurements))) =
        [(0,975,3),(0,976,3),(0,976,3),(0,977,3),
         (0,976,3),(0,977,3),(0,977,3),(0,978,3)]) :=
  ⟨fun site => ⟨contextual_word_legal site, contextual_word_length site⟩,
    contextual_program_wellFormed, contextual_program_metadata⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
