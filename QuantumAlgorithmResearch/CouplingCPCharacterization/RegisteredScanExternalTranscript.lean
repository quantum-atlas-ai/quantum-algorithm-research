import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanExternalEventStep
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedHermitianSpectrum
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedStage.CertifiedHermitianSpectrum
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# Multi-event external transcript and cumulative resource composition

This module formalizes multi-event external interaction transcripts of the
registered scan controller and proves their soundness, cumulative step-budget
bounds, repeat-fuel conservation, and uniform raw TM0 realizability:

1. **Single External-Event Step & Multi-Event Transcript (`ExternalStep`,
   `ExternalTranscript`)**:
   - `ExternalStep W ws V ev₁ st₁ fb k ev₂ st₂` advances from either a `.gate g`
     event at `.running ts` (`fb = none`) or a `.measure w` event at
     `.pending w (.erase rest :: ts)` (`fb = some o`) across `k` steps of
     `FirstEvent` to the next external event `(ev₂, st₂)`.
   - `ExternalTranscript W ws V ev₁ st₁ fbs total ev₂ st₂` chains a sequence of
     `ExternalStep` transitions along feedback list `fbs` with cumulative
     `FirstEvent` step count `total`.
2. **Soundness into `Execution`, `Shape`, Step Budget, and Repeat-Fuel Conservation**:
   - `ExternalStep.execution`, `ExternalStep.shape_and_budget`,
     `ExternalTranscript.shape_and_budget`, `ExternalTranscript.execution_from_initial`,
     and `ExternalTranscript.repeatFuel_conservation_from_initial`.
3. **Uniform Raw TM0 Step-by-Step Realizability (`ExternalStep.raw_realizable`,
   `ExternalTranscript.raw_machines`)**:
   - Every reachable `ExternalStep` and every `ExternalTranscript` starting from
     `FirstEvent W ws V [.repeat j] k₀ ev₀ st₀` is realized step-by-step by the
     fixed raw machines from `RegisteredScanDriverLoop.raw_loop`,
     `RegisteredScanExternalEventStep.raw_gate_resume_first_event_fuel`, and
     `RegisteredScanExternalEventStep.raw_measure_outcome_first_event` within
     `C * k * (budgetBits W ws V j) ^ 3` time and space per segment.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalTranscript
set_option autoImplicit false
open Turing
open RegisteredScanController
open RegisteredScanDriverLoopTrace (FirstEvent)
open RegisteredScanExternalEventStep

/-- One external-event-to-external-event transition of the registered scan
controller:
- From `.gate g` at `.running ts` (with feedback `none`), runs `k` steps via
  `FirstEvent W ws V ts k nextEvent nextState`.
- From `.measure w` at `.pending w (.erase rest :: ts)` (with supplied outcome
  `some o`), applies `supply w o` and runs `k` steps via
  `FirstEvent W ws V (supply w o (.erase rest :: ts)) k nextEvent nextState`. -/
inductive ExternalStep {N : ℕ} (W : List FiniteGateCode)
    (ws : List (Fin N)) (V : List FiniteGateCode) :
    Event N → State N → Option (Fin 2) → ℕ → Event N → State N → Prop where
  | gate (g : FiniteGateCode) (ts : List (Task N))
      (k : ℕ) (nextEvent : Event N) (nextState : State N) :
      FirstEvent W ws V ts k nextEvent nextState →
      ExternalStep W ws V (.gate g) (.running ts) none k nextEvent nextState
  | measure (w : Fin N) (rest : List (Fin N)) (ts : List (Task N)) (o : Fin 2)
      (k : ℕ) (nextEvent : Event N) (nextState : State N) :
      FirstEvent W ws V (supply w o (.erase rest :: ts)) k nextEvent nextState →
      ExternalStep W ws V (.measure w) (.pending w (.erase rest :: ts))
        (some o) k nextEvent nextState

/-- Multi-step sequence of external-event-to-external-event transitions,
accumulating the feedback sequence `fbs : List (Option (Fin 2))` and the
cumulative `FirstEvent` step count `total : ℕ`. -/
inductive ExternalTranscript {N : ℕ} (W : List FiniteGateCode)
    (ws : List (Fin N)) (V : List FiniteGateCode) :
    Event N → State N → List (Option (Fin 2)) → ℕ → Event N → State N → Prop where
  | nil (ev : Event N) (st : State N) :
      ExternalTranscript W ws V ev st [] 0 ev st
  | cons {ev₁ ev₂ ev₃ : Event N} {st₁ st₂ st₃ : State N}
      {fb : Option (Fin 2)} {fbs : List (Option (Fin 2))} {k total : ℕ} :
      ExternalStep W ws V ev₁ st₁ fb k ev₂ st₂ →
      ExternalTranscript W ws V ev₂ st₂ fbs total ev₃ st₃ →
      ExternalTranscript W ws V ev₁ st₁ (fb :: fbs) (k + total) ev₃ st₃

/-- The running state immediately after applying external feedback (if any)
before the `FirstEvent` silent driver loop begins. -/
def postFeedbackState {N : ℕ} : State N → Option (Fin 2) → State N
  | s, none => s
  | .pending w tail, some o => .running (supply w o tail)
  | s, some _ => s

/-- Total underlying `advance` calls performed by an `ExternalStep`:
`k` for a gate resumption (`fb = none`) and `k + 1` for a measurement outcome
continuation (`fb = some o`, which includes the `advance ... (some o)` delivery
call). -/
def stepControllerCalls : Option (Fin 2) → ℕ → ℕ
  | none, k => k
  | some _, k => k + 1

theorem le_stepControllerCalls (fb : Option (Fin 2)) (k : ℕ) :
    k ≤ stepControllerCalls fb k := by
  cases fb <;> simp [stepControllerCalls]

theorem ExternalStep.positive {N : ℕ} {W : List FiniteGateCode}
    {ws : List (Fin N)} {V : List FiniteGateCode}
    {ev₁ ev₂ : Event N} {st₁ st₂ : State N} {fb : Option (Fin 2)} {k : ℕ}
    (h : ExternalStep W ws V ev₁ st₁ fb k ev₂ st₂) :
    1 ≤ k := by
  cases h with
  | gate _ _ _ _ _ hf => exact RegisteredScanDriverLoopTrace.positive hf
  | measure _ _ _ _ _ _ _ hf => exact RegisteredScanDriverLoopTrace.positive hf

theorem ExternalStep.external {N : ℕ} {W : List FiniteGateCode}
    {ws : List (Fin N)} {V : List FiniteGateCode}
    {ev₁ ev₂ : Event N} {st₁ st₂ : State N} {fb : Option (Fin 2)} {k : ℕ}
    (h : ExternalStep W ws V ev₁ st₁ fb k ev₂ st₂) :
    ev₂ ≠ .silent := by
  cases h with
  | gate _ _ _ _ _ hf => exact RegisteredScanDriverLoopTrace.external hf
  | measure _ _ _ _ _ _ _ hf => exact RegisteredScanDriverLoopTrace.external hf

/-- Every `ExternalStep` yields a `k`-step `Execution` from `postFeedbackState st₁ fb`
to `st₂`, preserving `stateRepeatFuel` and non-increasing `stateBudget` across
the feedback stage. -/
theorem ExternalStep.postFeedback_execution {N : ℕ} {W : List FiniteGateCode}
    {ws : List (Fin N)} {V : List FiniteGateCode}
    {ev₁ ev₂ : Event N} {st₁ st₂ : State N} {fb : Option (Fin 2)} {k : ℕ}
    (h : ExternalStep W ws V ev₁ st₁ fb k ev₂ st₂) :
    Execution W ws V k (postFeedbackState st₁ fb) st₂ ∧
    stateRepeatFuel (postFeedbackState st₁ fb) = stateRepeatFuel st₁ ∧
    stateBudget W ws V (postFeedbackState st₁ fb) ≤ stateBudget W ws V st₁ := by
  cases h with
  | gate g ts k nextEvent nextState hf =>
    exact ⟨RegisteredScanDriverLoopTrace.execution hf, rfl, Nat.le_refl _⟩
  | measure w rest ts o k nextEvent nextState hf =>
    have hadv : advance W ws V (.pending w (.erase rest :: ts)) (some o) =
        .ok (.silent, .running (supply w o (.erase rest :: ts))) := rfl
    have hlt := advance_budget W ws V _ _ (some o) .silent hadv
    exact ⟨RegisteredScanDriverLoopTrace.execution hf,
      stateRepeatFuel_supply w o (.erase rest :: ts),
      Nat.le_of_lt hlt⟩

/-- Every `ExternalStep` corresponds to a valid controller `Execution` from `st₁`
to `st₂` in `stepControllerCalls fb k` transitions. -/
theorem ExternalStep.execution {N : ℕ} {W : List FiniteGateCode}
    {ws : List (Fin N)} {V : List FiniteGateCode}
    {ev₁ ev₂ : Event N} {st₁ st₂ : State N} {fb : Option (Fin 2)} {k : ℕ}
    (h : ExternalStep W ws V ev₁ st₁ fb k ev₂ st₂) :
    Execution W ws V (stepControllerCalls fb k) st₁ st₂ := by
  cases h with
  | gate g ts k nextEvent nextState hf =>
    exact RegisteredScanDriverLoopTrace.execution hf
  | measure w rest ts o k nextEvent nextState hf =>
    exact .step (some o) .silent rfl (RegisteredScanDriverLoopTrace.execution hf)

/-- Every `ExternalStep` preserves `RegisteredScanControllerStorage.Shape`. -/
theorem ExternalStep.shape {N : ℕ} (W : List FiniteGateCode)
    (ws : List (Fin N)) (V : List FiniteGateCode) (j : ℕ)
    {ev₁ ev₂ : Event N} {st₁ st₂ : State N} {fb : Option (Fin 2)} {k : ℕ}
    (h : ExternalStep W ws V ev₁ st₁ fb k ev₂ st₂)
    (hs : RegisteredScanControllerStorage.Shape W ws V j st₁) :
    RegisteredScanControllerStorage.Shape W ws V j st₂ :=
  RegisteredScanControllerStorage.execution_shape W ws V j h.execution hs

/-- Every `ExternalStep` decreases `stateBudget` by at least `k`. -/
theorem ExternalStep.budget {N : ℕ} (W : List FiniteGateCode)
    (ws : List (Fin N)) (V : List FiniteGateCode)
    {ev₁ ev₂ : Event N} {st₁ st₂ : State N} {fb : Option (Fin 2)} {k : ℕ}
    (h : ExternalStep W ws V ev₁ st₁ fb k ev₂ st₂) :
    k + stateBudget W ws V st₂ ≤ stateBudget W ws V st₁ := by
  have hb := execution_budget W ws V h.execution
  have hle := le_stepControllerCalls fb k
  omega

/-- Repeat-fuel conservation across a single `ExternalStep`. -/
theorem ExternalStep.repeatFuel_conservation {N : ℕ}
    (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode)
    {ev₁ ev₂ : Event N} {st₁ st₂ : State N} {fb : Option (Fin 2)} {k : ℕ}
    (h : ExternalStep W ws V ev₁ st₁ fb k ev₂ st₂) :
    ∃ trace : List (Option (Fin 2)),
      trace.length = k ∧
      TraceExecution W ws V (postFeedbackState st₁ fb) trace st₂ ∧
      positiveRepeatSteps W ws V (postFeedbackState st₁ fb) trace +
        stateRepeatFuel st₂ =
        stateRepeatFuel st₁ := by
  cases h with
  | gate g ts k nextEvent nextState hf =>
    exact firstEvent_repeatFuel_conservation W ws V hf
  | measure w rest ts o k nextEvent nextState hf =>
    obtain ⟨trace, hlen, htr, hc⟩ := firstEvent_repeatFuel_conservation W ws V hf
    rw [stateRepeatFuel_supply] at hc
    exact ⟨trace, hlen, htr, hc⟩

theorem ExternalStep.stateRepeatFuel_le {N : ℕ}
    (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode)
    {ev₁ ev₂ : Event N} {st₁ st₂ : State N} {fb : Option (Fin 2)} {k : ℕ}
    (h : ExternalStep W ws V ev₁ st₁ fb k ev₂ st₂) :
    stateRepeatFuel st₂ ≤ stateRepeatFuel st₁ := by
  obtain ⟨trace, _, _, hc⟩ := h.repeatFuel_conservation W ws V
  omega

/-- Combined `Shape` preservation, `stateBudget` decrease, and repeat-fuel
conservation for a single `ExternalStep`. -/
theorem ExternalStep.shape_and_budget {N : ℕ}
    (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode) (j : ℕ)
    {ev₁ ev₂ : Event N} {st₁ st₂ : State N} {fb : Option (Fin 2)} {k : ℕ}
    (h : ExternalStep W ws V ev₁ st₁ fb k ev₂ st₂)
    (hs : RegisteredScanControllerStorage.Shape W ws V j st₁) :
    RegisteredScanControllerStorage.Shape W ws V j st₂ ∧
    k + stateBudget W ws V st₂ ≤ stateBudget W ws V st₁ ∧
    ∃ trace : List (Option (Fin 2)),
      trace.length = k ∧
      TraceExecution W ws V (postFeedbackState st₁ fb) trace st₂ ∧
      positiveRepeatSteps W ws V (postFeedbackState st₁ fb) trace +
        stateRepeatFuel st₂ =
        stateRepeatFuel st₁ :=
  ⟨h.shape W ws V j hs, h.budget W ws V, h.repeatFuel_conservation W ws V⟩

/-- Every `ExternalTranscript` corresponds to a multi-step `Execution` of at
least `total` controller transitions. -/
theorem ExternalTranscript.execution {N : ℕ}
    {W : List FiniteGateCode} {ws : List (Fin N)} {V : List FiniteGateCode}
    {ev₁ ev₂ : Event N} {st₁ st₂ : State N}
    {fbs : List (Option (Fin 2))} {total : ℕ}
    (h : ExternalTranscript W ws V ev₁ st₁ fbs total ev₂ st₂) :
    ∃ m : ℕ, total ≤ m ∧ Execution W ws V m st₁ st₂ := by
  induction h with
  | nil ev st =>
    exact ⟨0, Nat.le_refl 0, .nil st⟩
  | @cons ev₁ ev₂ ev₃ st₁ st₂ st₃ fb fbs k total hstep _ ih =>
    obtain ⟨m, hm, hex⟩ := ih
    refine ⟨stepControllerCalls fb k + m, ?_,
      RegisteredScanDriverLoopTrace.execution_append hstep.execution hex⟩
    have hle := le_stepControllerCalls fb k
    omega

/-- Along any `ExternalTranscript` starting from a `Shape`-valid state `st₁`,
`Shape` is preserved at `st₂` and `total + stateBudget W ws V st₂ ≤ stateBudget W ws V st₁`. -/
theorem ExternalTranscript.shape_and_budget {N : ℕ}
    (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode) (j : ℕ)
    {ev₁ ev₂ : Event N} {st₁ st₂ : State N}
    {fbs : List (Option (Fin 2))} {total : ℕ}
    (h : ExternalTranscript W ws V ev₁ st₁ fbs total ev₂ st₂)
    (hs : RegisteredScanControllerStorage.Shape W ws V j st₁) :
    RegisteredScanControllerStorage.Shape W ws V j st₂ ∧
    total + stateBudget W ws V st₂ ≤ stateBudget W ws V st₁ := by
  obtain ⟨m, hm, hex⟩ := h.execution
  have hshape := RegisteredScanControllerStorage.execution_shape W ws V j hex hs
  have hbud := execution_budget W ws V hex
  exact ⟨hshape, by omega⟩

/-- If `FirstEvent W ws V [.repeat j] k₀ ev₀ st₀` is followed by
`ExternalTranscript W ws V ev₀ st₀ fbs totalSteps evFinal stFinal`, then
`stFinal` satisfies `Shape W ws V j`, the cumulative step count `k₀ + totalSteps`
plus `stateBudget W ws V stFinal` is bounded by `stateBudget W ws V (initial j)`,
and `k₀ + totalSteps ≤ j * (W.length + V.length + 4 * ws.length + 4) + 2`. -/
theorem ExternalTranscript.execution_from_initial {N : ℕ}
    (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode) (j : ℕ)
    {k₀ totalSteps : ℕ} {ev₀ evFinal : Event N} {st₀ stFinal : State N}
    {fbs : List (Option (Fin 2))}
    (h₀ : FirstEvent W ws V [.repeat j] k₀ ev₀ st₀)
    (htr : ExternalTranscript W ws V ev₀ st₀ fbs totalSteps evFinal stFinal) :
    RegisteredScanControllerStorage.Shape W ws V j stFinal ∧
    k₀ + totalSteps + stateBudget W ws V stFinal ≤ stateBudget W ws V (initial j) ∧
    k₀ + totalSteps ≤ j * (W.length + V.length + 4 * ws.length + 4) + 2 ∧
    ∃ m : ℕ, k₀ + totalSteps ≤ m ∧ Execution W ws V m (initial j) stFinal := by
  have hex₀ : Execution W ws V k₀ (initial j) st₀ :=
    RegisteredScanDriverLoopTrace.execution h₀
  obtain ⟨m, hm, hexTr⟩ := htr.execution
  have hexTotal : Execution W ws V (k₀ + m) (initial j) stFinal :=
    RegisteredScanDriverLoopTrace.execution_append hex₀ hexTr
  have hshape :=
    RegisteredScanControllerStorage.initial_execution_shape W ws V j hexTotal
  have hbud := execution_budget W ws V hexTotal
  have hinit := initial_execution_budget W ws V j hexTotal
  exact ⟨hshape, by omega, by omega, k₀ + m, by omega, hexTotal⟩

/-- Whenever `FirstEvent W ws V ts k .finish next` holds, the reached state
`next` is `.finished`. -/
theorem firstEvent_finish_state {N : ℕ} {W : List FiniteGateCode}
    {ws : List (Fin N)} {V : List FiniteGateCode}
    {ts : List (Task N)} {k : ℕ} {next : State N}
    (h : FirstEvent W ws V ts k .finish next) :
    next = .finished := by
  generalize hev : (Event.finish : Event N) = ev at h
  induction h with
  | @stop ts event next hs _ =>
    subst hev
    rcases ts with _ | ⟨t, tail⟩
    · simp only [advance, tick, tickResult, Except.ok.injEq, Prod.mk.injEq] at hs
      exact hs.2.symm
    · cases t with
      | word gs =>
        rcases gs with _ | ⟨g, rest⟩ <;>
          simp [advance, tick, tickResult] at hs
      | erase wires =>
        rcases wires with _ | ⟨w, rest⟩ <;>
          simp [advance, tick, tickResult] at hs
      | «repeat» r =>
        rcases r with _ | r <;>
          simp [advance, tick, tickResult] at hs
  | silent _ _ ih =>
    exact ih hev

theorem ExternalStep.finish_state {N : ℕ} {W : List FiniteGateCode}
    {ws : List (Fin N)} {V : List FiniteGateCode}
    {ev₁ : Event N} {st₁ next : State N} {fb : Option (Fin 2)} {k : ℕ}
    (h : ExternalStep W ws V ev₁ st₁ fb k .finish next) :
    next = .finished := by
  cases h with
  | gate _ _ _ _ _ hf => exact firstEvent_finish_state hf
  | measure _ _ _ _ _ _ _ hf => exact firstEvent_finish_state hf

theorem ExternalTranscript.finish_state {N : ℕ} {W : List FiniteGateCode}
    {ws : List (Fin N)} {V : List FiniteGateCode}
    {ev₁ ev₂ : Event N} {st₁ st₂ : State N}
    {fbs : List (Option (Fin 2))} {total : ℕ}
    (h : ExternalTranscript W ws V ev₁ st₁ fbs total ev₂ st₂)
    (hinit : ev₁ = .finish → st₁ = .finished) :
    ev₂ = .finish → st₂ = .finished := by
  induction h with
  | nil ev st => exact hinit
  | cons hstep _ ih =>
    exact ih (fun hfin => by subst hfin; exact hstep.finish_state)

/-- Across `FirstEvent W ws V [.repeat j] k₀ ev₀ st₀` and
`ExternalTranscript W ws V ev₀ st₀ fbs totalSteps evFinal stFinal`, there exists
`executedRepeats : ℕ` (the total `positiveRepeatSteps` along the combined trace)
such that `executedRepeats + stateRepeatFuel stFinal = j`, and if
`evFinal = .finish` then `executedRepeats = j`. -/
theorem ExternalTranscript.repeatFuel_conservation_from_initial {N : ℕ}
    (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode) (j : ℕ)
    {k₀ totalSteps : ℕ} {ev₀ evFinal : Event N} {st₀ stFinal : State N}
    {fbs : List (Option (Fin 2))}
    (h₀ : FirstEvent W ws V [.repeat j] k₀ ev₀ st₀)
    (htr : ExternalTranscript W ws V ev₀ st₀ fbs totalSteps evFinal stFinal) :
    ∃ executedRepeats : ℕ,
      executedRepeats + stateRepeatFuel stFinal = j ∧
      (evFinal = .finish → executedRepeats = j) := by
  obtain ⟨_, _, _, m, _, hexTotal⟩ := htr.execution_from_initial W ws V j h₀
  obtain ⟨trace, _, _, hc⟩ :=
    execution_repeatFuel_conservation W ws V hexTotal
  rw [stateRepeatFuel_initial] at hc
  refine ⟨positiveRepeatSteps W ws V (initial j) trace, hc, ?_⟩
  intro hfin
  have hstFin : stFinal = .finished :=
    htr.finish_state (fun h0 => by subst h0; exact firstEvent_finish_state h₀) hfin
  subst hstFin
  simpa only [stateRepeatFuel_finished, Nat.add_zero] using hc

/-- An external event-state pair `(ev, st)` produced by a reachable transition
from `initial j`. -/
def ReachableExternalEvent {N : ℕ} (W : List FiniteGateCode)
    (ws : List (Fin N)) (V : List FiniteGateCode) (j : ℕ)
    (ev : Event N) (st : State N) : Prop :=
  ∃ (steps : ℕ) (before : State N),
    Execution W ws V steps (initial j) before ∧
    advance W ws V before none = .ok (ev, st) ∧
    ev ≠ .silent

theorem ReachableExternalEvent.execution {N : ℕ} {W : List FiniteGateCode}
    {ws : List (Fin N)} {V : List FiniteGateCode} {j : ℕ}
    {ev : Event N} {st : State N}
    (h : ReachableExternalEvent W ws V j ev st) :
    ∃ steps : ℕ, Execution W ws V steps (initial j) st := by
  obtain ⟨steps, before, hex, hadv, _⟩ := h
  exact ⟨steps + 1, RegisteredScanDriverLoopTrace.execution_snoc hex hadv⟩

theorem ReachableExternalEvent.shape {N : ℕ} {W : List FiniteGateCode}
    {ws : List (Fin N)} {V : List FiniteGateCode} {j : ℕ}
    {ev : Event N} {st : State N}
    (h : ReachableExternalEvent W ws V j ev st) :
    RegisteredScanControllerStorage.Shape W ws V j st := by
  obtain ⟨steps, hex⟩ := h.execution
  exact RegisteredScanControllerStorage.initial_execution_shape W ws V j hex

theorem ReachableExternalEvent.stateRepeatFuel_le {N : ℕ} {W : List FiniteGateCode}
    {ws : List (Fin N)} {V : List FiniteGateCode} {j : ℕ}
    {ev : Event N} {st : State N}
    (h : ReachableExternalEvent W ws V j ev st) :
    stateRepeatFuel st ≤ j :=
  shape_stateRepeatFuel_le W ws V j h.shape

theorem reachableExternalEvent_of_firstEvent {N : ℕ} {W : List FiniteGateCode}
    {ws : List (Fin N)} {V : List FiniteGateCode} {j steps k : ℕ}
    {ts : List (Task N)} {ev : Event N} {st : State N}
    (hex : Execution W ws V steps (initial j) (.running ts))
    (hfirst : FirstEvent W ws V ts k ev st) :
    ReachableExternalEvent W ws V j ev st := by
  obtain ⟨m, mid, _, hloop, hstop, hne⟩ := exists_silentLoop_of_firstEvent hfirst
  exact ⟨steps + m, .running mid,
    RegisteredScanDriverLoopTrace.execution_append hex hloop.execution,
    hstop, hne⟩

theorem reachableExternalEvent_of_initial_firstEvent {N : ℕ}
    {W : List FiniteGateCode} {ws : List (Fin N)} {V : List FiniteGateCode}
    {j k₀ : ℕ} {ev₀ : Event N} {st₀ : State N}
    (h₀ : FirstEvent W ws V [.repeat j] k₀ ev₀ st₀) :
    ReachableExternalEvent W ws V j ev₀ st₀ :=
  reachableExternalEvent_of_firstEvent (.nil (initial j)) h₀

theorem ExternalStep.preserves_reachable {N : ℕ}
    {W : List FiniteGateCode} {ws : List (Fin N)} {V : List FiniteGateCode}
    {j : ℕ} {ev₁ ev₂ : Event N} {st₁ st₂ : State N}
    {fb : Option (Fin 2)} {k : ℕ}
    (hreach : ReachableExternalEvent W ws V j ev₁ st₁)
    (hstep : ExternalStep W ws V ev₁ st₁ fb k ev₂ st₂) :
    ReachableExternalEvent W ws V j ev₂ st₂ := by
  obtain ⟨steps, hex₁⟩ := hreach.execution
  cases hstep with
  | gate g ts k nextEvent nextState hf =>
    exact reachableExternalEvent_of_firstEvent hex₁ hf
  | measure w rest ts o k nextEvent nextState hf =>
    have hadv : advance W ws V (.pending w (.erase rest :: ts)) (some o) =
        .ok (.silent, .running (supply w o (.erase rest :: ts))) := rfl
    have hexSupply := RegisteredScanDriverLoopTrace.execution_snoc hex₁ hadv
    exact reachableExternalEvent_of_firstEvent hexSupply hf

/-- Uniform raw TM0 realizability of a single `ExternalStep` within
`C * k * (budgetBits W ws V j) ^ 3` time and space. -/
def ExternalStepRuns {N : ℕ} {qG qM : ℕ}
    (MG : TM0.Machine Symbol (Fin (qG + 1)))
    (MM : TM0.Machine Symbol (Fin (qM + 1)))
    (C : ℕ) (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ)
    (ev₁ : Event N) (st₁ : State N) (fb : Option (Fin 2))
    (k : ℕ) (ev₂ : Event N) (st₂ : State N) : Prop :=
  let B := RegisteredScanDriverLoopStorage.budgetBits W ws V j
  match ev₁, st₁, fb with
  | .gate g, .running ts, none =>
      Runs MG (RegisteredScanDispatcher.reply W ws V (.gate g) (.running ts))
        (RegisteredScanDispatcher.reply W ws V ev₂ st₂)
        (C * k * B ^ 3) (C * k * B ^ 3)
  | .measure w, .pending _ (.erase rest :: ts), some o =>
      Runs MM
        (decide (o ≠ 0) ::
          RegisteredScanConfiguredMeasurement.response W ws V w (.erase rest :: ts))
        (RegisteredScanDispatcher.reply W ws V ev₂ st₂)
        (C * k * B ^ 3) (C * k * B ^ 3)
  | _, _, _ => False

/-- Step-by-step raw TM0 realizability across an entire `ExternalTranscript`,
together with `stateRepeatFuel` bounded by `j` at every state. -/
inductive ExternalTranscriptRuns {N : ℕ} {qG qM : ℕ}
    (MG : TM0.Machine Symbol (Fin (qG + 1)))
    (MM : TM0.Machine Symbol (Fin (qM + 1)))
    (C : ℕ) (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) :
    Event N → State N → List (Option (Fin 2)) → ℕ → Event N → State N → Prop where
  | nil (ev : Event N) (st : State N) (hfuel : stateRepeatFuel st ≤ j) :
      ExternalTranscriptRuns MG MM C W ws V j ev st [] 0 ev st
  | cons {ev₁ ev₂ ev₃ : Event N} {st₁ st₂ st₃ : State N}
      {fb : Option (Fin 2)} {fbs : List (Option (Fin 2))} {k total : ℕ} :
      ExternalStep W ws V ev₁ st₁ fb k ev₂ st₂ →
      stateRepeatFuel st₁ ≤ j →
      ExternalStepRuns MG MM C W ws V j ev₁ st₁ fb k ev₂ st₂ →
      ExternalTranscriptRuns MG MM C W ws V j ev₂ st₂ fbs total ev₃ st₃ →
      ExternalTranscriptRuns MG MM C W ws V j ev₁ st₁ (fb :: fbs) (k + total) ev₃ st₃

/-- Fixed finite raw machines `(MG, MM)` realize every reachable `ExternalStep`
within `C * k * (budgetBits W ws V j) ^ 3` time and space, preserving
`ReachableExternalEvent` and `stateRepeatFuel ≤ j`. -/
theorem ExternalStep.raw_realizable :
    ∃ (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C : ℕ),
      0 < C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (j : ℕ)
        {ev₁ ev₂ : Event N} {st₁ st₂ : State N} {fb : Option (Fin 2)} {k : ℕ},
        ReachableExternalEvent W ws V j ev₁ st₁ →
        ExternalStep W ws V ev₁ st₁ fb k ev₂ st₂ →
        ReachableExternalEvent W ws V j ev₂ st₂ ∧
        stateRepeatFuel st₂ ≤ stateRepeatFuel st₁ ∧
        stateRepeatFuel st₂ ≤ j ∧
        ExternalStepRuns MG MM C W ws V j ev₁ st₁ fb k ev₂ st₂ := by
  obtain ⟨qG, MG, CG, hCG, hMG⟩ := raw_gate_resume_first_event_fuel
  obtain ⟨qM, MM, CM, hCM, hMM⟩ := raw_measure_outcome_first_event
  refine ⟨qG, MG, qM, MM, CG + CM, by omega, ?_⟩
  intro N W ws V j ev₁ ev₂ st₁ st₂ fb k hreach hstep
  have hreach₂ := hstep.preserves_reachable hreach
  refine ⟨hreach₂, hstep.stateRepeatFuel_le W ws V, hreach₂.stateRepeatFuel_le, ?_⟩
  let B := RegisteredScanDriverLoopStorage.budgetBits W ws V j
  cases hstep with
  | gate g ts k nextEvent nextState hf =>
    dsimp only [ExternalStepRuns]
    obtain ⟨steps, before, hexBefore, hprev, _⟩ := hreach
    obtain ⟨_, _, hrun⟩ := hMG W ws V g hexBefore hprev hf
    have hle : CG * k * B ^ 3 ≤ (CG + CM) * k * B ^ 3 := by
      have : CG ≤ CG + CM := by omega
      exact Nat.mul_le_mul_right (B ^ 3) (Nat.mul_le_mul_right k this)
    exact runs_mono hrun hle hle
  | measure w rest ts o k nextEvent nextState hf =>
    dsimp only [ExternalStepRuns]
    obtain ⟨steps, hexPending⟩ := hreach.execution
    obtain ⟨_, _, hrun⟩ := hMM W ws V w rest ts o hexPending hf
    have hle : CM * k * B ^ 3 ≤ (CG + CM) * k * B ^ 3 := by
      have : CM ≤ CG + CM := by omega
      exact Nat.mul_le_mul_right (B ^ 3) (Nat.mul_le_mul_right k this)
    exact runs_mono hrun hle hle

/-- Fixed finite raw machines `(ML, MG, MM)` realize the initial `FirstEvent`
from `initial j` and every subsequent step along any `ExternalTranscript`
within `C * k * (budgetBits W ws V j) ^ 3` time and space per segment, while
guaranteeing `Shape`, cumulative step-budget bounds, and repeat-fuel conservation. -/
theorem ExternalTranscript.raw_machines :
    ∃ (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C : ℕ),
      0 < C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (j : ℕ)
        {k₀ totalSteps : ℕ} {ev₀ evFinal : Event N} {st₀ stFinal : State N}
        {fbs : List (Option (Fin 2))},
        FirstEvent W ws V [.repeat j] k₀ ev₀ st₀ →
        ExternalTranscript W ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
        let B := RegisteredScanDriverLoopStorage.budgetBits W ws V j
        Runs ML (RegisteredScanConfiguredGate.request W ws V (initial j))
          (RegisteredScanDispatcher.reply W ws V ev₀ st₀)
          (C * k₀ * B ^ 3) (C * k₀ * B ^ 3) ∧
        ExternalTranscriptRuns MG MM C W ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
        RegisteredScanControllerStorage.Shape W ws V j stFinal ∧
        k₀ + totalSteps + stateBudget W ws V stFinal ≤ stateBudget W ws V (initial j) ∧
        k₀ + totalSteps ≤ j * (W.length + V.length + 4 * ws.length + 4) + 2 ∧
        ∃ executedRepeats : ℕ,
          executedRepeats + stateRepeatFuel stFinal = j ∧
          (evFinal = .finish → executedRepeats = j) := by
  obtain ⟨qL, ML, CL, hCL, hML⟩ := RegisteredScanDriverLoop.raw_loop
  obtain ⟨qG, MG, qM, MM, CS, hCS, hMS⟩ := ExternalStep.raw_realizable
  refine ⟨qL, ML, qG, MG, qM, MM, CL + CS, by omega, ?_⟩
  intro N W ws V j k₀ totalSteps ev₀ evFinal st₀ stFinal fbs h₀ htr
  dsimp only
  let B := RegisteredScanDriverLoopStorage.budgetBits W ws V j
  obtain ⟨k₀', ev₀', st₀', h₀', _, _, _, hrun₀⟩ :=
    hML W ws V (.nil (initial j))
  obtain ⟨rfl, rfl, rfl⟩ :=
    RegisteredScanActionModeResume.firstEvent_unique h₀ h₀'
  have hle₀ : CL * k₀ * B ^ 3 ≤ (CL + CS) * k₀ * B ^ 3 := by
    have : CL ≤ CL + CS := by omega
    exact Nat.mul_le_mul_right (B ^ 3) (Nat.mul_le_mul_right k₀ this)
  have hrunInit := runs_mono hrun₀ hle₀ hle₀
  have hreach₀ : ReachableExternalEvent W ws V j ev₀ st₀ :=
    reachableExternalEvent_of_initial_firstEvent h₀
  have htrRuns :
      ∀ {ev₁ ev₂ : Event N} {st₁ st₂ : State N}
        {fbs' : List (Option (Fin 2))} {total' : ℕ},
        ExternalTranscript W ws V ev₁ st₁ fbs' total' ev₂ st₂ →
        ReachableExternalEvent W ws V j ev₁ st₁ →
        ExternalTranscriptRuns MG MM (CL + CS) W ws V j
          ev₁ st₁ fbs' total' ev₂ st₂ := by
    intro ev₁ ev₂ st₁ st₂ fbs' total' h
    induction h with
    | nil ev st =>
      intro hreach
      exact .nil ev st hreach.stateRepeatFuel_le
    | @cons ev₁ ev₂ ev₃ st₁ st₂ st₃ fb fbs' k total' hstep _ ih =>
      intro hreach
      obtain ⟨hreach₂, _, _, hstepRun⟩ := hMS W ws V j hreach hstep
      have hstepMono :
          ExternalStepRuns MG MM (CL + CS) W ws V j ev₁ st₁ fb k ev₂ st₂ := by
        cases hstep with
        | gate g ts k nextEvent nextState hf =>
          dsimp only [ExternalStepRuns] at hstepRun ⊢
          have hle : CS * k * B ^ 3 ≤ (CL + CS) * k * B ^ 3 := by
            have : CS ≤ CL + CS := by omega
            exact Nat.mul_le_mul_right (B ^ 3) (Nat.mul_le_mul_right k this)
          exact runs_mono hstepRun hle hle
        | measure w rest ts o k nextEvent nextState hf =>
          dsimp only [ExternalStepRuns] at hstepRun ⊢
          have hle : CS * k * B ^ 3 ≤ (CL + CS) * k * B ^ 3 := by
            have : CS ≤ CL + CS := by omega
            exact Nat.mul_le_mul_right (B ^ 3) (Nat.mul_le_mul_right k this)
          exact runs_mono hstepRun hle hle
      exact .cons hstep hreach.stateRepeatFuel_le hstepMono (ih hreach₂)
  obtain ⟨hshape, hbud, hbound, _⟩ := htr.execution_from_initial W ws V j h₀
  obtain ⟨execRep, hfuel, hfin⟩ :=
    htr.repeatFuel_conservation_from_initial W ws V j h₀
  exact ⟨hrunInit, htrRuns htr hreach₀, hshape, hbud, hbound,
    execRep, hfuel, hfin⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalTranscript

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalTranscript
  (ExternalStep ExternalTranscript postFeedbackState stepControllerCalls
   le_stepControllerCalls firstEvent_finish_state ReachableExternalEvent
   reachableExternalEvent_of_firstEvent
   reachableExternalEvent_of_initial_firstEvent
   ExternalStepRuns ExternalTranscriptRuns)
end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanExternalTranscript
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalTranscript
  (ExternalStep ExternalTranscript postFeedbackState stepControllerCalls
   le_stepControllerCalls firstEvent_finish_state ReachableExternalEvent
   reachableExternalEvent_of_firstEvent
   reachableExternalEvent_of_initial_firstEvent
   ExternalStepRuns ExternalTranscriptRuns)
end QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanExternalTranscript
