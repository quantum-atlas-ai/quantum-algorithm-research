import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanController
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanControllerStorage
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-!
# Repeat-counter fuel conservation for the registered scan controller

This module defines the repeat-counter fuel of tasks, task lists and controller
states, identifies positive-repeat expansion states, and proves the exact
stepwise and multi-step repeat-fuel conservation laws along controller
executions.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanController
set_option autoImplicit false
set_option maxHeartbeats 500000
open FixedWord

variable {N : ℕ}

/-- Repeat-counter fuel carried by a single controller task. -/
def taskRepeatFuel : Task N → ℕ
  | .repeat j => j
  | _ => 0

@[simp] theorem taskRepeatFuel_word (w : List FiniteGateCode) :
    taskRepeatFuel (.word w : Task N) = 0 := rfl

@[simp] theorem taskRepeatFuel_erase (ws : List (Fin N)) :
    taskRepeatFuel (.erase ws : Task N) = 0 := rfl

@[simp] theorem taskRepeatFuel_repeat (j : ℕ) :
    taskRepeatFuel (.repeat j : Task N) = j := rfl

/-- Total repeat-counter fuel across a task list. -/
def tasksRepeatFuel (ts : List (Task N)) : ℕ :=
  ts.foldr (fun t acc => taskRepeatFuel t + acc) 0

@[simp] theorem tasksRepeatFuel_nil :
    tasksRepeatFuel ([] : List (Task N)) = 0 := rfl

@[simp] theorem tasksRepeatFuel_cons (t : Task N) (ts : List (Task N)) :
    tasksRepeatFuel (t :: ts) = taskRepeatFuel t + tasksRepeatFuel ts := rfl

theorem tasksRepeatFuel_append (xs ys : List (Task N)) :
    tasksRepeatFuel (xs ++ ys) = tasksRepeatFuel xs + tasksRepeatFuel ys := by
  induction xs with
  | nil => simp [tasksRepeatFuel]
  | cons x xs ih =>
    simp only [List.cons_append, tasksRepeatFuel_cons, ih]
    omega

@[simp] theorem tasksRepeatFuel_supply (w : Fin N) (o : Fin 2) (tail : List (Task N)) :
    tasksRepeatFuel (supply w o tail) = tasksRepeatFuel tail := by
  by_cases ho : o = 0 <;> simp [supply, ho]

/-- Repeat-counter fuel of a controller state. -/
def stateRepeatFuel : State N → ℕ
  | .running ts => tasksRepeatFuel ts
  | .pending _ ts => tasksRepeatFuel ts
  | .finished => 0

@[simp] theorem stateRepeatFuel_running (ts : List (Task N)) :
    stateRepeatFuel (.running ts : State N) = tasksRepeatFuel ts := rfl

@[simp] theorem stateRepeatFuel_pending (w : Fin N) (ts : List (Task N)) :
    stateRepeatFuel (.pending w ts : State N) = tasksRepeatFuel ts := rfl

@[simp] theorem stateRepeatFuel_finished :
    stateRepeatFuel (.finished : State N) = 0 := rfl

@[simp] theorem stateRepeatFuel_initial (j : ℕ) :
    stateRepeatFuel (initial j : State N) = j := by
  simp [initial]

/-- Boolean indicator of a state whose next `advance` step expands a positive
repeat counter (including `initial (k + 1) = .running [.repeat (k + 1)]`). -/
def isPositiveRepeatState : State N → Bool
  | .running (.repeat (_ + 1) :: _) => true
  | _ => false

@[simp] theorem isPositiveRepeatState_initial_zero :
    isPositiveRepeatState (initial 0 : State N) = false := rfl

@[simp] theorem isPositiveRepeatState_initial_succ (k : ℕ) :
    isPositiveRepeatState (initial (k + 1) : State N) = true := rfl

@[simp] theorem isPositiveRepeatState_repeat_zero (ts : List (Task N)) :
    isPositiveRepeatState (.running (.repeat 0 :: ts) : State N) = false := rfl

@[simp] theorem isPositiveRepeatState_repeat_succ (k : ℕ) (ts : List (Task N)) :
    isPositiveRepeatState (.running (.repeat (k + 1) :: ts) : State N) = true := rfl

@[simp] theorem isPositiveRepeatState_running_nil :
    isPositiveRepeatState (.running [] : State N) = false := rfl

@[simp] theorem isPositiveRepeatState_word (w : List FiniteGateCode) (ts : List (Task N)) :
    isPositiveRepeatState (.running (.word w :: ts) : State N) = false := rfl

@[simp] theorem isPositiveRepeatState_erase (ws : List (Fin N)) (ts : List (Task N)) :
    isPositiveRepeatState (.running (.erase ws :: ts) : State N) = false := rfl

@[simp] theorem isPositiveRepeatState_pending (w : Fin N) (ts : List (Task N)) :
    isPositiveRepeatState (.pending w ts : State N) = false := rfl

@[simp] theorem isPositiveRepeatState_finished :
    isPositiveRepeatState (.finished : State N) = false := rfl

/-- Universal one-step repeat-fuel conservation law for `advance`. -/
theorem advance_repeatFuel_step (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) {s next : State N} {feedback : Option (Fin 2)}
    {event : Event N} (h : advance W ws V s feedback = .ok (event, next)) :
    (if isPositiveRepeatState s then 1 else 0) + stateRepeatFuel next = stateRepeatFuel s := by
  cases s with
  | finished => cases feedback <;> simp [advance] at h
  | pending w tail =>
    cases feedback with
    | none => simp [advance] at h
    | some o =>
      simp only [advance, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [isPositiveRepeatState, stateRepeatFuel, tasksRepeatFuel_supply]
  | running tasks =>
    cases feedback with
    | some o => simp [advance] at h
    | none =>
      cases tasks with
      | nil =>
        simp only [advance, tick, tickResult, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
      | cons task tail =>
        cases task with
        | word w =>
          cases w with
          | nil =>
            simp only [advance, tick, tickResult, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp [isPositiveRepeatState, stateRepeatFuel]
          | cons g gs =>
            simp only [advance, tick, tickResult, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp [isPositiveRepeatState, stateRepeatFuel]
        | erase wires =>
          cases wires with
          | nil =>
            simp only [advance, tick, tickResult, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp [isPositiveRepeatState, stateRepeatFuel]
          | cons w rest =>
            simp only [advance, tick, tickResult, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp [isPositiveRepeatState, stateRepeatFuel]
        | «repeat» j =>
          cases j with
          | zero =>
            simp only [advance, tick, tickResult, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp [isPositiveRepeatState, stateRepeatFuel]
          | succ k =>
            simp only [advance, tick, tickResult, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp [isPositiveRepeatState, stateRepeatFuel]
            omega

theorem advance_initial_zero (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) {event : Event N} {next : State N}
    (h : advance W ws V (initial 0) none = .ok (event, next)) :
    isPositiveRepeatState (initial 0 : State N) = false ∧
      stateRepeatFuel next = 0 := by
  simp only [initial, advance, tick, tickResult, Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

theorem advance_initial_succ (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (k : ℕ) {event : Event N} {next : State N}
    (h : advance W ws V (initial (k + 1)) none = .ok (event, next)) :
    isPositiveRepeatState (initial (k + 1) : State N) = true ∧
      1 + stateRepeatFuel next = k + 1 := by
  simp only [initial, advance, tick, tickResult, Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  refine ⟨rfl, ?_⟩
  simp [stateRepeatFuel]
  omega

theorem advance_repeat_zero (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (ts : List (Task N)) {event : Event N} {next : State N}
    (h : advance W ws V (.running (.repeat 0 :: ts)) none = .ok (event, next)) :
    isPositiveRepeatState (.running (.repeat 0 :: ts) : State N) = false ∧
      stateRepeatFuel next = tasksRepeatFuel ts := by
  simp only [advance, tick, tickResult, Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

theorem advance_repeat_succ (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (k : ℕ) (ts : List (Task N)) {event : Event N} {next : State N}
    (h : advance W ws V (.running (.repeat (k + 1) :: ts)) none = .ok (event, next)) :
    isPositiveRepeatState (.running (.repeat (k + 1) :: ts) : State N) = true ∧
      1 + stateRepeatFuel next = (k + 1) + tasksRepeatFuel ts := by
  simp only [advance, tick, tickResult, Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  refine ⟨rfl, ?_⟩
  simp [stateRepeatFuel]
  omega

theorem advance_empty_word (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (ts : List (Task N)) {event : Event N} {next : State N}
    (h : advance W ws V (.running (.word [] :: ts)) none = .ok (event, next)) :
    isPositiveRepeatState (.running (.word [] :: ts) : State N) = false ∧
      stateRepeatFuel next = stateRepeatFuel (.running (.word [] :: ts) : State N) := by
  simp only [advance, tick, tickResult, Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  simp

theorem advance_gate (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (g : FiniteGateCode) (gs : List FiniteGateCode)
    (ts : List (Task N)) {event : Event N} {next : State N}
    (h : advance W ws V (.running (.word (g :: gs) :: ts)) none = .ok (event, next)) :
    isPositiveRepeatState (.running (.word (g :: gs) :: ts) : State N) = false ∧
      stateRepeatFuel next = stateRepeatFuel (.running (.word (g :: gs) :: ts) : State N) := by
  simp only [advance, tick, tickResult, Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  simp

theorem advance_empty_erase (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (ts : List (Task N)) {event : Event N} {next : State N}
    (h : advance W ws V (.running (.erase [] :: ts)) none = .ok (event, next)) :
    isPositiveRepeatState (.running (.erase [] :: ts) : State N) = false ∧
      stateRepeatFuel next = stateRepeatFuel (.running (.erase [] :: ts) : State N) := by
  simp only [advance, tick, tickResult, Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  simp

theorem advance_measure (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (w : Fin N) (rest : List (Fin N))
    (ts : List (Task N)) {event : Event N} {next : State N}
    (h : advance W ws V (.running (.erase (w :: rest) :: ts)) none = .ok (event, next)) :
    isPositiveRepeatState (.running (.erase (w :: rest) :: ts) : State N) = false ∧
      stateRepeatFuel next = stateRepeatFuel (.running (.erase (w :: rest) :: ts) : State N) := by
  simp only [advance, tick, tickResult, Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  simp

theorem advance_pending_supply (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (w : Fin N) (ts : List (Task N)) (o : Fin 2)
    {event : Event N} {next : State N}
    (h : advance W ws V (.pending w ts) (some o) = .ok (event, next)) :
    isPositiveRepeatState (.pending w ts : State N) = false ∧
      stateRepeatFuel next = stateRepeatFuel (.pending w ts : State N) := by
  simp only [advance, Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  simp

theorem advance_finish (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) {event : Event N} {next : State N}
    (h : advance W ws V (.running []) none = .ok (event, next)) :
    isPositiveRepeatState (.running [] : State N) = false ∧
      stateRepeatFuel next = stateRepeatFuel (.running [] : State N) := by
  simp only [advance, tick, tickResult, Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  simp

theorem advance_non_positive_repeat (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) {s next : State N} {feedback : Option (Fin 2)}
    {event : Event N} (h : advance W ws V s feedback = .ok (event, next))
    (hnp : isPositiveRepeatState s = false) :
    stateRepeatFuel next = stateRepeatFuel s := by
  have hstep := advance_repeatFuel_step W ws V h
  simpa only [hnp, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] using hstep

/-- Count of positive-repeat expansion transitions along a feedback trace. -/
def positiveRepeatSteps (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) : State N → List (Option (Fin 2)) → ℕ
  | _, [] => 0
  | s, fb :: rest =>
      match advance W ws V s fb with
      | .ok (_, next) =>
          (if isPositiveRepeatState s then 1 else 0) +
            positiveRepeatSteps W ws V next rest
      | .error _ => 0

@[simp] theorem positiveRepeatSteps_nil (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (s : State N) :
    positiveRepeatSteps W ws V s [] = 0 := rfl

theorem positiveRepeatSteps_cons_ok (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) {s next : State N} {fb : Option (Fin 2)}
    {event : Event N} (trace : List (Option (Fin 2)))
    (h : advance W ws V s fb = .ok (event, next)) :
    positiveRepeatSteps W ws V s (fb :: trace) =
      (if isPositiveRepeatState s then 1 else 0) +
        positiveRepeatSteps W ws V next trace := by
  simp [positiveRepeatSteps, h]

/-- Count of non-positive-repeat transitions along a feedback trace. -/
def nonPositiveRepeatSteps (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) : State N → List (Option (Fin 2)) → ℕ
  | _, [] => 0
  | s, fb :: rest =>
      match advance W ws V s fb with
      | .ok (_, next) =>
          (if isPositiveRepeatState s then 0 else 1) +
            nonPositiveRepeatSteps W ws V next rest
      | .error _ => 0

@[simp] theorem nonPositiveRepeatSteps_nil (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (s : State N) :
    nonPositiveRepeatSteps W ws V s [] = 0 := rfl

theorem nonPositiveRepeatSteps_cons_ok (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) {s next : State N} {fb : Option (Fin 2)}
    {event : Event N} (trace : List (Option (Fin 2)))
    (h : advance W ws V s fb = .ok (event, next)) :
    nonPositiveRepeatSteps W ws V s (fb :: trace) =
      (if isPositiveRepeatState s then 0 else 1) +
        nonPositiveRepeatSteps W ws V next trace := by
  simp [nonPositiveRepeatSteps, h]

/-- Accepted protocol execution indexed by the explicit sequence of feedback inputs. -/
inductive TraceExecution (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) : State N → List (Option (Fin 2)) → State N → Prop where
  | nil (s : State N) : TraceExecution W ws V s [] s
  | step {s t u : State N} {trace : List (Option (Fin 2))}
      (feedback : Option (Fin 2)) (event : Event N)
      (h : advance W ws V s feedback = .ok (event, t))
      (rest : TraceExecution W ws V t trace u) :
      TraceExecution W ws V s (feedback :: trace) u

theorem TraceExecution.toExecution {W : List FiniteGateCode} {ws : List (Fin N)}
    {V : List FiniteGateCode} {s final : State N} {trace : List (Option (Fin 2))}
    (h : TraceExecution W ws V s trace final) :
    Execution W ws V trace.length s final := by
  induction h with
  | nil s => exact .nil s
  | step feedback event hstep _ ih => exact .step feedback event hstep ih

theorem Execution.exists_traceExecution {W : List FiniteGateCode} {ws : List (Fin N)}
    {V : List FiniteGateCode} {k : ℕ} {s final : State N}
    (h : Execution W ws V k s final) :
    ∃ trace : List (Option (Fin 2)),
      trace.length = k ∧ TraceExecution W ws V s trace final := by
  induction h with
  | nil s => exact ⟨[], rfl, .nil s⟩
  | step feedback event hstep _ ih =>
    obtain ⟨trace, hlen, htr⟩ := ih
    exact ⟨feedback :: trace, by simp [hlen], .step feedback event hstep htr⟩

/-- Exact multi-step repeat-fuel conservation along any accepted execution trace. -/
theorem repeatFuel_conservation (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) {s final : State N} {trace : List (Option (Fin 2))}
    (h : TraceExecution W ws V s trace final) :
    positiveRepeatSteps W ws V s trace + stateRepeatFuel final = stateRepeatFuel s := by
  induction h with
  | nil s => simp [positiveRepeatSteps]
  | step feedback event hstep _ ih =>
    have h1 := advance_repeatFuel_step W ws V hstep
    rw [positiveRepeatSteps_cons_ok W ws V _ hstep]
    omega

/-- Specialization of repeat-fuel conservation to `initial j`. -/
theorem initial_repeatFuel_conservation (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) {final : State N} {trace : List (Option (Fin 2))}
    (h : TraceExecution W ws V (initial j) trace final) :
    positiveRepeatSteps W ws V (initial j) trace + stateRepeatFuel final = j := by
  simpa only [stateRepeatFuel_initial] using repeatFuel_conservation W ws V h

/-- Positive-repeat expansions from `initial j` never exceed `j`. -/
theorem positiveRepeatSteps_le_initial (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) {final : State N} {trace : List (Option (Fin 2))}
    (h : TraceExecution W ws V (initial j) trace final) :
    positiveRepeatSteps W ws V (initial j) trace ≤ j := by
  have hc := initial_repeatFuel_conservation W ws V j h
  omega

/-- Any execution from `initial j` that reaches `.finished` performs
exactly `j` positive-repeat expansions. -/
theorem positiveRepeatSteps_finished_eq (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) {trace : List (Option (Fin 2))}
    (h : TraceExecution W ws V (initial j) trace .finished) :
    positiveRepeatSteps W ws V (initial j) trace = j := by
  have hc := initial_repeatFuel_conservation W ws V j h
  simpa only [stateRepeatFuel_finished, Nat.add_zero] using hc

/-- Even on an arbitrary (possibly invalid) feedback list, `positiveRepeatSteps`
never exceeds the initial state's repeat fuel. -/
theorem positiveRepeatSteps_le_stateRepeatFuel (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (s : State N) (trace : List (Option (Fin 2))) :
    positiveRepeatSteps W ws V s trace ≤ stateRepeatFuel s := by
  induction trace generalizing s with
  | nil => simp [positiveRepeatSteps]
  | cons fb rest ih =>
    simp only [positiveRepeatSteps]
    cases h : advance W ws V s fb with
    | error _ => exact Nat.zero_le _
    | ok pair =>
      rcases pair with ⟨event, next⟩
      dsimp only
      have hstep := advance_repeatFuel_step W ws V h
      have hrest := ih next
      omega

theorem execution_repeatFuel_conservation (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) {k : ℕ} {s final : State N}
    (h : Execution W ws V k s final) :
    ∃ trace : List (Option (Fin 2)),
      trace.length = k ∧
      TraceExecution W ws V s trace final ∧
      positiveRepeatSteps W ws V s trace + stateRepeatFuel final = stateRepeatFuel s := by
  obtain ⟨trace, hlen, htr⟩ := h.exists_traceExecution
  exact ⟨trace, hlen, htr, repeatFuel_conservation W ws V htr⟩

theorem initial_execution_finished_repeatSteps (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) {k : ℕ}
    (h : Execution W ws V k (initial j) .finished) :
    ∃ trace : List (Option (Fin 2)),
      trace.length = k ∧
      TraceExecution W ws V (initial j) trace .finished ∧
      positiveRepeatSteps W ws V (initial j) trace = j := by
  obtain ⟨trace, hlen, htr⟩ := h.exists_traceExecution
  exact ⟨trace, hlen, htr, positiveRepeatSteps_finished_eq W ws V j htr⟩

/-- Along any accepted execution trace, positive-repeat and non-positive-repeat
transitions partition the total step count `trace.length`. -/
theorem positiveRepeatSteps_add_nonPositiveRepeatSteps
    (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode)
    {s final : State N} {trace : List (Option (Fin 2))}
    (h : TraceExecution W ws V s trace final) :
    positiveRepeatSteps W ws V s trace + nonPositiveRepeatSteps W ws V s trace =
      trace.length := by
  induction h with
  | nil s => rfl
  | @step s t u trace feedback event hstep _ ih =>
    rw [positiveRepeatSteps_cons_ok W ws V _ hstep,
        nonPositiveRepeatSteps_cons_ok W ws V _ hstep,
        List.length_cons]
    by_cases hpos : isPositiveRepeatState s = true
    · simp only [hpos, ↓reduceIte]; omega
    · simp only [hpos, Bool.false_eq_true, ↓reduceIte]; omega

theorem taskCounters_sum (t : Task N) :
    (RegisteredScanControllerStorage.taskCounters t).sum = taskRepeatFuel t := by
  cases t <;> simp [RegisteredScanControllerStorage.taskCounters, taskRepeatFuel]

theorem tasksCounters_sum (ts : List (Task N)) :
    (ts.flatMap RegisteredScanControllerStorage.taskCounters).sum = tasksRepeatFuel ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons, List.sum_append, taskCounters_sum, tasksRepeatFuel_cons, ih]

/-- The sum of stored repeat counters (`RegisteredScanControllerStorage.stateCounters`)
equals `stateRepeatFuel`. -/
theorem stateCounters_sum_eq_stateRepeatFuel (s : State N) :
    (RegisteredScanControllerStorage.stateCounters s).sum = stateRepeatFuel s := by
  cases s with
  | running ts => exact tasksCounters_sum ts
  | pending w ts => exact tasksCounters_sum ts
  | finished => rfl

/-- Any state satisfying `RegisteredScanControllerStorage.Shape W ws V j s` has
`stateRepeatFuel s ≤ j`. -/
theorem shape_stateRepeatFuel_le (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) {s : State N}
    (hs : RegisteredScanControllerStorage.Shape W ws V j s) :
    stateRepeatFuel s ≤ j := by
  cases hs with
  | empty => simp [stateRepeatFuel]
  | loop k hk => simpa [stateRepeatFuel] using hk
  | source k hk _ _ =>
    simp only [stateRepeatFuel, tasksRepeatFuel_cons, taskRepeatFuel_word,
      taskRepeatFuel_erase, taskRepeatFuel_repeat, tasksRepeatFuel_nil]
    omega
  | erase k hk _ _ =>
    simp only [stateRepeatFuel, tasksRepeatFuel_cons, taskRepeatFuel_erase,
      taskRepeatFuel_word, taskRepeatFuel_repeat, tasksRepeatFuel_nil]
    omega
  | reset k hk _ _ _ _ _ =>
    simp only [stateRepeatFuel, tasksRepeatFuel_cons, taskRepeatFuel_word,
      taskRepeatFuel_erase, taskRepeatFuel_repeat, tasksRepeatFuel_nil]
    omega
  | returned k hk _ _ =>
    simp only [stateRepeatFuel, tasksRepeatFuel_cons, taskRepeatFuel_word,
      taskRepeatFuel_repeat, tasksRepeatFuel_nil]
    omega
  | pending k hk _ _ _ =>
    simp only [stateRepeatFuel, tasksRepeatFuel_cons, taskRepeatFuel_erase,
      taskRepeatFuel_word, taskRepeatFuel_repeat, tasksRepeatFuel_nil]
    omega
  | finished => simp [stateRepeatFuel]

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanController

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanController
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanController
  (taskRepeatFuel taskRepeatFuel_word taskRepeatFuel_erase taskRepeatFuel_repeat
   tasksRepeatFuel tasksRepeatFuel_nil tasksRepeatFuel_cons tasksRepeatFuel_append
   tasksRepeatFuel_supply stateRepeatFuel stateRepeatFuel_running
   stateRepeatFuel_pending stateRepeatFuel_finished stateRepeatFuel_initial
   isPositiveRepeatState isPositiveRepeatState_initial_zero
   isPositiveRepeatState_initial_succ isPositiveRepeatState_repeat_zero
   isPositiveRepeatState_repeat_succ isPositiveRepeatState_running_nil
   isPositiveRepeatState_word isPositiveRepeatState_erase
   isPositiveRepeatState_pending isPositiveRepeatState_finished
   advance_repeatFuel_step advance_initial_zero advance_initial_succ
   advance_repeat_zero advance_repeat_succ advance_empty_word advance_gate
   advance_empty_erase advance_measure advance_pending_supply advance_finish
   advance_non_positive_repeat positiveRepeatSteps positiveRepeatSteps_nil
   positiveRepeatSteps_cons_ok nonPositiveRepeatSteps nonPositiveRepeatSteps_nil
   nonPositiveRepeatSteps_cons_ok TraceExecution repeatFuel_conservation
   initial_repeatFuel_conservation positiveRepeatSteps_le_initial
   positiveRepeatSteps_finished_eq positiveRepeatSteps_le_stateRepeatFuel
   execution_repeatFuel_conservation initial_execution_finished_repeatSteps
   positiveRepeatSteps_add_nonPositiveRepeatSteps
   taskCounters_sum tasksCounters_sum
   stateCounters_sum_eq_stateRepeatFuel shape_stateRepeatFuel_le)
end QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanController
