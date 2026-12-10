import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanActionModeResume
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanRepeatFuel
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredResultCell
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanMeasurementContinuation
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# Paid post-measurement outcome loop and unified external-event steps with fuel conservation

This module connects the repeat-fuel conservation laws from `RegisteredScanRepeatFuel`
with the paid raw Turing machine continuations across both external action modes:

1. **Repeat-Fuel Conservation Across Measurement Supply, `SilentLoop`, and `FirstEvent`**:
   - `stateRepeatFuel_supply`: supplying a measurement outcome `o : Fin 2` to
     `.pending w tasks` preserves `stateRepeatFuel`.
   - `SilentLoop`, `silentLoop_repeatFuel_conservation`, and
     `silentLoop_replicate_repeatFuel_conservation`: multi-step silent runs
     conserve repeat fuel (`positiveRepeatSteps + stateRepeatFuel next = stateRepeatFuel start`).
   - `firstEvent_repeatFuel_conservation` and `firstEvent_stateRepeatFuel_le`:
     reaching the first external event from `.running ts` conserves repeat fuel
     and guarantees `stateRepeatFuel next ≤ stateRepeatFuel (.running ts)`.
2. **Paid Post-Measurement Outcome Step and Loop (`raw_measure_outcome_step`,
   `raw_measure_outcome_loop`, `raw_measure_outcome_first_event`)**:
   - Composes `RegisteredScanMeasurementContinuation.raw_configured_continuation`
     with `RegisteredScanDispatcher.raw_step` and `RegisteredScanDriverLoop.raw_loop`
     so a single fixed raw machine consumes the post-measurement tape
     `decide (o ≠ 0) :: RegisteredScanConfiguredMeasurement.response W ws V w (.erase rest :: ts)`
     and advances directly to the next dispatcher reply or the next external
     event reply `RegisteredScanDispatcher.reply W ws V event next` in
     `C * k * (budgetBits W ws V n) ^ 3` time and space, preserving reachability
     and repeat-fuel monotonicity.
3. **Unified Gate-Resume Loop with Fuel Conservation (`raw_gate_resume_loop_fuel`,
   `raw_gate_resume_first_event_fuel`)**:
   - Combines `RegisteredScanActionModeResume.raw_mode_resume_loop` with
     `firstEvent_stateRepeatFuel_le` and `Execution` reachability.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalEventStep
set_option autoImplicit false
open Turing
open RegisteredScanController
open RegisteredScanDriverLoopTrace (FirstEvent)

/-- Supplying a measurement outcome `o : Fin 2` to `.pending w tasks` preserves
`stateRepeatFuel`. -/
@[simp] theorem stateRepeatFuel_supply {N : ℕ} (w : Fin N) (o : Fin 2)
    (tasks : List (Task N)) :
    stateRepeatFuel (.running (supply w o tasks) : State N) =
      stateRepeatFuel (.pending w tasks : State N) := by
  simp [stateRepeatFuel, tasksRepeatFuel_supply]

/-- Multi-step sequence of purely silent `advance` transitions between running
task lists. -/
inductive SilentLoop {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) : List (Task N) → ℕ → List (Task N) → Prop where
  | nil (ts : List (Task N)) : SilentLoop W ws V ts 0 ts
  | step {ts mid next : List (Task N)} {k : ℕ}
      (step : advance W ws V (.running ts) none = .ok (.silent, .running mid))
      (rest : SilentLoop W ws V mid k next) :
      SilentLoop W ws V ts (k + 1) next

theorem SilentLoop.execution {N : ℕ} {W : List FiniteGateCode} {ws : List (Fin N)}
    {V : List FiniteGateCode} {ts next : List (Task N)} {k : ℕ}
    (h : SilentLoop W ws V ts k next) :
    Execution W ws V k (.running ts) (.running next) := by
  induction h with
  | nil ts => exact .nil (.running ts)
  | step hs _ ih => exact .step none .silent hs ih

theorem SilentLoop.traceExecution {N : ℕ} {W : List FiniteGateCode} {ws : List (Fin N)}
    {V : List FiniteGateCode} {ts next : List (Task N)} {k : ℕ}
    (h : SilentLoop W ws V ts k next) :
    TraceExecution W ws V (.running ts) (List.replicate k none) (.running next) := by
  induction h with
  | nil ts => exact .nil (.running ts)
  | step hs _ ih => exact .step none .silent hs ih

/-- Exact repeat-fuel conservation along `SilentLoop` using the canonical
`List.replicate k none` feedback trace. -/
theorem silentLoop_replicate_repeatFuel_conservation {N : ℕ}
    (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode)
    {ts next : List (Task N)} {k : ℕ}
    (h : SilentLoop W ws V ts k next) :
    positiveRepeatSteps W ws V (.running ts) (List.replicate k none) +
      stateRepeatFuel (.running next) =
      stateRepeatFuel (.running ts) :=
  repeatFuel_conservation W ws V h.traceExecution

/-- Existential trace form of repeat-fuel conservation for `SilentLoop`. -/
theorem silentLoop_repeatFuel_conservation {N : ℕ} (W : List FiniteGateCode)
    (ws : List (Fin N)) (V : List FiniteGateCode)
    {ts next : List (Task N)} {k : ℕ}
    (h : SilentLoop W ws V ts k next) :
    ∃ trace : List (Option (Fin 2)),
      trace.length = k ∧
      TraceExecution W ws V (.running ts) trace (.running next) ∧
      positiveRepeatSteps W ws V (.running ts) trace +
        stateRepeatFuel (.running next) =
        stateRepeatFuel (.running ts) :=
  ⟨List.replicate k none, by simp, h.traceExecution,
    silentLoop_replicate_repeatFuel_conservation W ws V h⟩

theorem silentLoop_stateRepeatFuel_le {N : ℕ} (W : List FiniteGateCode)
    (ws : List (Fin N)) (V : List FiniteGateCode)
    {ts next : List (Task N)} {k : ℕ}
    (h : SilentLoop W ws V ts k next) :
    stateRepeatFuel (.running next) ≤ stateRepeatFuel (.running ts) := by
  have hc := silentLoop_replicate_repeatFuel_conservation W ws V h
  omega

/-- Every `FirstEvent` trace corresponds to a `TraceExecution` with `k` `none`
feedback inputs. -/
theorem firstEvent_traceExecution {N : ℕ} {W : List FiniteGateCode}
    {ws : List (Fin N)} {V : List FiniteGateCode}
    {ts : List (Task N)} {k : ℕ} {event : Event N} {next : State N}
    (h : FirstEvent W ws V ts k event next) :
    TraceExecution W ws V (.running ts) (List.replicate k none) next := by
  induction h with
  | stop hs _ => exact .step none _ hs (.nil _)
  | silent hs _ ih => exact .step none .silent hs ih

/-- Exact repeat-fuel conservation along `FirstEvent` with `List.replicate k none`. -/
theorem firstEvent_replicate_repeatFuel_conservation {N : ℕ}
    (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode)
    {ts : List (Task N)} {k : ℕ} {event : Event N} {next : State N}
    (h : FirstEvent W ws V ts k event next) :
    positiveRepeatSteps W ws V (.running ts) (List.replicate k none) +
      stateRepeatFuel next =
      stateRepeatFuel (.running ts) :=
  repeatFuel_conservation W ws V (firstEvent_traceExecution h)

/-- Existential trace form of repeat-fuel conservation for `FirstEvent`. -/
theorem firstEvent_repeatFuel_conservation {N : ℕ} (W : List FiniteGateCode)
    (ws : List (Fin N)) (V : List FiniteGateCode)
    {ts : List (Task N)} {k : ℕ} {event : Event N} {next : State N}
    (h : FirstEvent W ws V ts k event next) :
    ∃ trace : List (Option (Fin 2)),
      trace.length = k ∧
      TraceExecution W ws V (.running ts) trace next ∧
      positiveRepeatSteps W ws V (.running ts) trace +
        stateRepeatFuel next =
        stateRepeatFuel (.running ts) :=
  ⟨List.replicate k none, by simp, firstEvent_traceExecution h,
    firstEvent_replicate_repeatFuel_conservation W ws V h⟩

/-- Reaching the first external event never increases `stateRepeatFuel`. -/
theorem firstEvent_stateRepeatFuel_le {N : ℕ} (W : List FiniteGateCode)
    (ws : List (Fin N)) (V : List FiniteGateCode)
    {ts : List (Task N)} {k : ℕ} {event : Event N} {next : State N}
    (h : FirstEvent W ws V ts k event next) :
    stateRepeatFuel next ≤ stateRepeatFuel (.running ts) := by
  have hc := firstEvent_replicate_repeatFuel_conservation W ws V h
  omega

/-- Supplying a measurement outcome `o` to `.pending w tasks` and then running
until the first external event `next` preserves `stateRepeatFuel next ≤ stateRepeatFuel (.pending w tasks)`. -/
theorem pending_firstEvent_stateRepeatFuel_le {N : ℕ} (W : List FiniteGateCode)
    (ws : List (Fin N)) (V : List FiniteGateCode)
    (w : Fin N) (tasks : List (Task N)) (o : Fin 2)
    {k : ℕ} {event : Event N} {next : State N}
    (h : FirstEvent W ws V (supply w o tasks) k event next) :
    stateRepeatFuel next ≤ stateRepeatFuel (.pending w tasks) := by
  have hle := firstEvent_stateRepeatFuel_le W ws V h
  simpa only [stateRepeatFuel_supply] using hle

/-- Advancing across a gate transition from `before` to `.running ts` and then
running until the first external event `next` preserves
`stateRepeatFuel next ≤ stateRepeatFuel before`. -/
theorem gate_firstEvent_stateRepeatFuel_le {N : ℕ} (W : List FiniteGateCode)
    (ws : List (Fin N)) (V : List FiniteGateCode)
    {before : State N} {previous : FiniteGateCode} {ts : List (Task N)}
    {k : ℕ} {event : Event N} {next : State N}
    (hprev : advance W ws V before none = .ok (.gate previous, .running ts))
    (hfirst : FirstEvent W ws V ts k event next) :
    stateRepeatFuel next ≤ stateRepeatFuel before := by
  have hstep := advance_repeatFuel_step W ws V hprev
  have hle := firstEvent_stateRepeatFuel_le W ws V hfirst
  omega

/-- A `SilentLoop` followed by a non-silent transition yields a `FirstEvent`. -/
theorem firstEvent_of_silentLoop {N : ℕ} {W : List FiniteGateCode}
    {ws : List (Fin N)} {V : List FiniteGateCode}
    {ts mid : List (Task N)} {k : ℕ} {event : Event N} {next : State N}
    (hloop : SilentLoop W ws V ts k mid)
    (hstop : advance W ws V (.running mid) none = .ok (event, next))
    (hne : event ≠ .silent) :
    FirstEvent W ws V ts (k + 1) event next := by
  induction hloop with
  | nil _ => exact .stop hstop hne
  | step hs _ ih => exact .silent hs (ih hstop)

/-- Every `FirstEvent` decomposes into a `SilentLoop` followed by a single
non-silent external transition. -/
theorem exists_silentLoop_of_firstEvent {N : ℕ} {W : List FiniteGateCode}
    {ws : List (Fin N)} {V : List FiniteGateCode}
    {ts : List (Task N)} {k : ℕ} {event : Event N} {next : State N}
    (h : FirstEvent W ws V ts k event next) :
    ∃ (m : ℕ) (mid : List (Task N)),
      k = m + 1 ∧
      SilentLoop W ws V ts m mid ∧
      advance W ws V (.running mid) none = .ok (event, next) ∧
      event ≠ .silent := by
  induction h with
  | @stop ts event next hs hne =>
    exact ⟨0, ts, rfl, .nil ts, hs, hne⟩
  | @silent ts tail k event next hs _ ih =>
    obtain ⟨m, mid, rfl, hloop, hstop, hne⟩ := ih
    exact ⟨m + 1, mid, rfl, .step hs hloop, hstop, hne⟩

/-- The post-measurement running envelope length for `supply w o (.erase rest :: ts)`
is bounded by `17 * D`, covering both `o = 0` and `o = 1` (which prepends `.word [.x w.val]`). -/
theorem supply_envelope_length_le {N : ℕ} (W : List FiniteGateCode)
    (ws : List (Fin N)) (V : List FiniteGateCode)
    (w : Fin N) (rest : List (Fin N)) (ts : List (Task N)) (o : Fin 2) :
    1 + (RegisteredScanConfiguredGate.envelope W ws V
        (.running (supply w o (.erase rest :: ts)))).length ≤
      17 * (1 + (natBits w.val).length +
        (RegisteredScanControlBits.natList (rest.map Fin.val)).length +
        (RegisteredScanControlBits.tasks ts).length +
        (RegisteredScanConfiguredGate.configBits W ws V).length) := by
  by_cases ho : o = 0
  · simp only [supply, ho, ↓reduceIte,
      RegisteredScanConfiguredGate.envelope,
      RegisteredScanControlBits.state,
      RegisteredScanControlBits.tasks,
      RegisteredScanControlBits.task,
      List.length_append, List.length_cons, List.length_nil]
    omega
  · have hwx := RegisteredScanDriverLoopStorage.word_x_length w.val
    change (RegisteredScanControlBits.word [.x w.val]).length =
      10 + (natBits w.val).length at hwx
    simp only [supply, ho, ↓reduceIte,
      RegisteredScanConfiguredGate.envelope,
      RegisteredScanControlBits.state,
      RegisteredScanControlBits.tasks,
      RegisteredScanControlBits.task,
      List.length_append, List.length_cons, List.length_nil]
    omega

/-- The measurement continuation parameter `D` is bounded by the serialized
envelope length of `.pending w (.erase rest :: ts)`. -/
theorem pending_param_le_envelope {N : ℕ} (W : List FiniteGateCode)
    (ws : List (Fin N)) (V : List FiniteGateCode)
    (w : Fin N) (rest : List (Fin N)) (ts : List (Task N)) :
    1 + (natBits w.val).length +
      (RegisteredScanControlBits.natList (rest.map Fin.val)).length +
      (RegisteredScanControlBits.tasks ts).length +
      (RegisteredScanConfiguredGate.configBits W ws V).length ≤
      1 + (RegisteredScanConfiguredGate.envelope W ws V
        (.pending w (.erase rest :: ts))).length := by
  simp only [RegisteredScanConfiguredGate.envelope,
    RegisteredScanControlBits.state,
    RegisteredScanControlBits.tasks,
    RegisteredScanControlBits.task,
    List.length_append, List.length_cons, List.length_nil]
  omega

/-- One fixed finite raw machine consumes the post-measurement tape
`decide (o ≠ 0) :: RegisteredScanConfiguredMeasurement.response W ws V w (.erase rest :: ts)`
and executes the next classical dispatcher step to emit
`RegisteredScanDispatcher.reply W ws V pair.1 pair.2` in `C * D ^ 3` time and space. -/
theorem raw_measure_outcome_step :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) {n steps : ℕ}
        (w : Fin N) (rest : List (Fin N)) (ts : List (Task N)) (o : Fin 2),
        Execution W ws V steps (initial n) (.pending w (.erase rest :: ts)) →
        let tail := .erase rest :: ts
        let after := State.running (supply w o tail)
        let pair := tickResult (tick W ws V (supply w o tail))
        let D := 1 + (natBits w.val).length +
          (RegisteredScanControlBits.natList (rest.map Fin.val)).length +
          (RegisteredScanControlBits.tasks ts).length +
          (RegisteredScanConfiguredGate.configBits W ws V).length
        Runs M
          (decide (o ≠ 0) :: RegisteredScanConfiguredMeasurement.response W ws V w tail)
          (RegisteredScanDispatcher.reply W ws V pair.1 pair.2)
          (C * D ^ 3) (C * D ^ 3) ∧
        advance W ws V (.pending w tail) (some o) = .ok (.silent, after) ∧
        advance W ws V after none = .ok pair ∧
        stateDenote W ws V after =
          FixedAngle.labelResetMeasured w o (denote W ws V tail) ∧
        stateRepeatFuel after = stateRepeatFuel (.pending w tail) := by
  obtain ⟨qC, MC, CC, hCC, hMC⟩ :=
    RegisteredScanMeasurementContinuation.raw_configured_continuation
  obtain ⟨qD, MD, CD, hCD, hMD⟩ := RegisteredScanDispatcher.raw_step
  refine ⟨(qC + 1) + qD, composeMachine MC MD, CC + 5000 * CD + 1, by omega, ?_⟩
  intro N W ws V n steps w rest ts o hexPending
  dsimp only
  let tail : List (Task N) := .erase rest :: ts
  let after : State N := .running (supply w o tail)
  let pair := tickResult (tick W ws V (supply w o tail))
  let D := 1 + (natBits w.val).length +
    (RegisteredScanControlBits.natList (rest.map Fin.val)).length +
    (RegisteredScanControlBits.tasks ts).length +
    (RegisteredScanConfiguredGate.configBits W ws V).length
  let E := 1 + (RegisteredScanConfiguredGate.envelope W ws V after).length
  obtain ⟨h1, hadvSupply, hdenote⟩ := hMC W ws V w rest ts o
  change Runs MC
    (decide (o ≠ 0) :: RegisteredScanConfiguredMeasurement.response W ws V w tail)
    (RegisteredScanConfiguredGate.request W ws V after)
    (CC * D ^ 2) (CC * D ^ 2) at h1
  have hexAfter : Execution W ws V (steps + 1) (initial n) after :=
    RegisteredScanDriverLoopTrace.execution_snoc hexPending hadvSupply
  obtain ⟨h2, hadvNext⟩ := hMD W ws V hexAfter
  change Runs MD
    (RegisteredScanConfiguredGate.request W ws V after)
    (RegisteredScanDispatcher.reply W ws V pair.1 pair.2)
    (CD * E ^ 3) (CD * E ^ 3) at h2
  refine ⟨?_, hadvSupply, hadvNext, hdenote, stateRepeatFuel_supply w o tail⟩
  have hED : E ≤ 17 * D := supply_envelope_length_le W ws V w rest ts o
  have hE3 : E ^ 3 ≤ 5000 * D ^ 3 := by
    have hpow := Nat.pow_le_pow_left hED 3
    calc
      E ^ 3 ≤ (17 * D) ^ 3 := hpow
      _ = 4913 * D ^ 3 := by ring
      _ ≤ 5000 * D ^ 3 := Nat.mul_le_mul_right (D ^ 3) (by decide)
  have hD1 : 1 ≤ D := by dsimp only [D]; omega
  have hD23 : D ^ 2 ≤ D ^ 3 := by
    calc
      D ^ 2 = D ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ D ^ 2 * D := Nat.mul_le_mul_left (D ^ 2) hD1
      _ = D ^ 3 := by ring
  have h1D3 : 1 ≤ D ^ 3 := by nlinarith
  have hCD_E3 : CD * E ^ 3 ≤ (5000 * CD) * D ^ 3 := by
    calc
      CD * E ^ 3 ≤ CD * (5000 * D ^ 3) := Nat.mul_le_mul_left CD hE3
      _ = (5000 * CD) * D ^ 3 := by ring
  have hclock : CC * D ^ 2 + CD * E ^ 3 + 1 ≤ (CC + 5000 * CD + 1) * D ^ 3 := by
    calc
      CC * D ^ 2 + CD * E ^ 3 + 1 ≤
          CC * D ^ 3 + (5000 * CD) * D ^ 3 + D ^ 3 :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CC hD23) hCD_E3) h1D3
      _ = (CC + 5000 * CD + 1) * D ^ 3 := by ring
  have hsC : CC * D ^ 2 ≤ (CC + 5000 * CD + 1) * D ^ 3 := by
    calc
      CC * D ^ 2 ≤ CC * D ^ 3 := Nat.mul_le_mul_left CC hD23
      _ ≤ (CC + 5000 * CD + 1) * D ^ 3 := Nat.mul_le_mul_right (D ^ 3) (by omega)
  have hsD : CD * E ^ 3 ≤ (CC + 5000 * CD + 1) * D ^ 3 := by
    calc
      CD * E ^ 3 ≤ (5000 * CD) * D ^ 3 := hCD_E3
      _ ≤ (CC + 5000 * CD + 1) * D ^ 3 := Nat.mul_le_mul_right (D ^ 3) (by omega)
  exact compose_runs MC MD
    (decide (o ≠ 0) :: RegisteredScanConfiguredMeasurement.response W ws V w tail)
    (RegisteredScanConfiguredGate.request W ws V after)
    (RegisteredScanDispatcher.reply W ws V pair.1 pair.2)
    (CC * D ^ 2) (CC * D ^ 2) (CD * E ^ 3) (CD * E ^ 3)
    ((CC + 5000 * CD + 1) * D ^ 3) ((CC + 5000 * CD + 1) * D ^ 3)
    h1 h2 hclock hsC hsD

/-- One fixed finite raw machine consumes the post-measurement tape
`decide (o ≠ 0) :: RegisteredScanConfiguredMeasurement.response W ws V w (.erase rest :: ts)`
for a reachable pending state and executes the silent driver loop directly to the
first external event `(event, next)` within `C * k * (budgetBits W ws V n) ^ 3`
time and space, bundling reachability and repeat-fuel monotonicity. -/
theorem raw_measure_outcome_loop :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) {n steps : ℕ}
        (w : Fin N) (rest : List (Fin N)) (ts : List (Task N)) (o : Fin 2),
        Execution W ws V steps (initial n) (.pending w (.erase rest :: ts)) →
        let tail := .erase rest :: ts
        let after := State.running (supply w o tail)
        advance W ws V (.pending w tail) (some o) = .ok (.silent, after) ∧
        stateDenote W ws V after =
          FixedAngle.labelResetMeasured w o (denote W ws V tail) ∧
        ∃ (k : ℕ) (event : Event N) (next : State N),
          FirstEvent W ws V (supply w o tail) k event next ∧ 1 ≤ k ∧
          k ≤ stateBudget W ws V after ∧ event ≠ .silent ∧
          Execution W ws V (steps + 1 + k) (initial n) next ∧
          stateRepeatFuel next ≤ stateRepeatFuel (.pending w tail) ∧
          Runs M
            (decide (o ≠ 0) :: RegisteredScanConfiguredMeasurement.response W ws V w tail)
            (RegisteredScanDispatcher.reply W ws V event next)
            (C * k * (RegisteredScanDriverLoopStorage.budgetBits W ws V n) ^ 3)
            (C * k * (RegisteredScanDriverLoopStorage.budgetBits W ws V n) ^ 3) := by
  obtain ⟨qC, MC, CC, hCC, hMC⟩ :=
    RegisteredScanMeasurementContinuation.raw_configured_continuation
  obtain ⟨qL, ML, CL, hCL, hML⟩ := RegisteredScanDriverLoop.raw_loop
  refine ⟨(qC + 1) + qL, composeMachine MC ML, 10000 * CC + CL + 1, by omega, ?_⟩
  intro N W ws V n steps w rest ts o hexPending
  dsimp only
  let tail : List (Task N) := .erase rest :: ts
  let after : State N := .running (supply w o tail)
  let D := 1 + (natBits w.val).length +
    (RegisteredScanControlBits.natList (rest.map Fin.val)).length +
    (RegisteredScanControlBits.tasks ts).length +
    (RegisteredScanConfiguredGate.configBits W ws V).length
  let B := RegisteredScanDriverLoopStorage.budgetBits W ws V n
  obtain ⟨h1, hadvSupply, hdenote⟩ := hMC W ws V w rest ts o
  change Runs MC
    (decide (o ≠ 0) :: RegisteredScanConfiguredMeasurement.response W ws V w tail)
    (RegisteredScanConfiguredGate.request W ws V after)
    (CC * D ^ 2) (CC * D ^ 2) at h1
  have hexAfter : Execution W ws V (steps + 1) (initial n) after :=
    RegisteredScanDriverLoopTrace.execution_snoc hexPending hadvSupply
  obtain ⟨k, event, next, hfirst, hk1, hkle, hne, h2⟩ := hML W ws V hexAfter
  change Runs ML
    (RegisteredScanConfiguredGate.request W ws V after)
    (RegisteredScanDispatcher.reply W ws V event next)
    (CL * k * B ^ 3) (CL * k * B ^ 3) at h2
  have hexNext : Execution W ws V (steps + 1 + k) (initial n) next :=
    RegisteredScanDriverLoopTrace.execution_append hexAfter
      (RegisteredScanDriverLoopTrace.execution hfirst)
  have hfuel : stateRepeatFuel next ≤ stateRepeatFuel (.pending w tail) :=
    pending_firstEvent_stateRepeatFuel_le W ws V w tail o hfirst
  refine ⟨hadvSupply, hdenote, k, event, next, hfirst, hk1, hkle, hne,
    hexNext, hfuel, ?_⟩
  have hDenv : D ≤ 1 + (RegisteredScanConfiguredGate.envelope W ws V (.pending w tail)).length :=
    pending_param_le_envelope W ws V w rest ts
  have hEnvB : 1 + (RegisteredScanConfiguredGate.envelope W ws V (.pending w tail)).length ≤ 100 * B :=
    RegisteredScanDriverLoopStorage.reachable_bound W ws V n hexPending
  have hDle : D ≤ 100 * B := Nat.le_trans hDenv hEnvB
  have hD2 : D ^ 2 ≤ 10000 * B ^ 2 := by
    have hpow := Nat.pow_le_pow_left hDle 2
    calc
      D ^ 2 ≤ (100 * B) ^ 2 := hpow
      _ = 10000 * B ^ 2 := by ring
  have hB1 : 1 ≤ B := RegisteredScanDriverLoopStorage.base_pos W ws V n
  have hB23 : B ^ 2 ≤ B ^ 3 := by
    calc
      B ^ 2 = B ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ B ^ 2 * B := Nat.mul_le_mul_left (B ^ 2) hB1
      _ = B ^ 3 := by ring
  have hB3_kB3 : B ^ 3 ≤ k * B ^ 3 := by
    calc
      B ^ 3 = 1 * B ^ 3 := (Nat.one_mul _).symm
      _ ≤ k * B ^ 3 := Nat.mul_le_mul_right (B ^ 3) hk1
  have hD2_kB3 : D ^ 2 ≤ 10000 * (k * B ^ 3) := by
    calc
      D ^ 2 ≤ 10000 * B ^ 2 := hD2
      _ ≤ 10000 * B ^ 3 := Nat.mul_le_mul_left 10000 hB23
      _ ≤ 10000 * (k * B ^ 3) := Nat.mul_le_mul_left 10000 hB3_kB3
  have h1_kB3 : 1 ≤ k * B ^ 3 := by
    have : 1 ≤ B ^ 3 := by nlinarith
    exact Nat.le_trans this hB3_kB3
  have hCCD : CC * D ^ 2 ≤ (10000 * CC) * (k * B ^ 3) := by
    calc
      CC * D ^ 2 ≤ CC * (10000 * (k * B ^ 3)) := Nat.mul_le_mul_left CC hD2_kB3
      _ = (10000 * CC) * (k * B ^ 3) := by ring
  have hclock : CC * D ^ 2 + CL * k * B ^ 3 + 1 ≤
      (10000 * CC + CL + 1) * k * B ^ 3 := by
    calc
      CC * D ^ 2 + CL * k * B ^ 3 + 1 ≤
          (10000 * CC) * (k * B ^ 3) + CL * (k * B ^ 3) + (k * B ^ 3) := by
        have hCL_eq : CL * k * B ^ 3 = CL * (k * B ^ 3) := by ring
        rw [hCL_eq]
        exact Nat.add_le_add (Nat.add_le_add hCCD (Nat.le_refl _)) h1_kB3
      _ = (10000 * CC + CL + 1) * k * B ^ 3 := by ring
  have hsC : CC * D ^ 2 ≤ (10000 * CC + CL + 1) * k * B ^ 3 := by
    calc
      CC * D ^ 2 ≤ (10000 * CC) * (k * B ^ 3) := hCCD
      _ ≤ (10000 * CC + CL + 1) * (k * B ^ 3) :=
        Nat.mul_le_mul_right (k * B ^ 3) (by omega)
      _ = (10000 * CC + CL + 1) * k * B ^ 3 := by ring
  have hsL : CL * k * B ^ 3 ≤ (10000 * CC + CL + 1) * k * B ^ 3 := by
    calc
      CL * k * B ^ 3 = CL * (k * B ^ 3) := by ring
      _ ≤ (10000 * CC + CL + 1) * (k * B ^ 3) :=
        Nat.mul_le_mul_right (k * B ^ 3) (by omega)
      _ = (10000 * CC + CL + 1) * k * B ^ 3 := by ring
  exact compose_runs MC ML
    (decide (o ≠ 0) :: RegisteredScanConfiguredMeasurement.response W ws V w tail)
    (RegisteredScanConfiguredGate.request W ws V after)
    (RegisteredScanDispatcher.reply W ws V event next)
    (CC * D ^ 2) (CC * D ^ 2) (CL * k * B ^ 3) (CL * k * B ^ 3)
    ((10000 * CC + CL + 1) * k * B ^ 3) ((10000 * CC + CL + 1) * k * B ^ 3)
    h1 h2 hclock hsC hsL

/-- Direct instantiation of `raw_measure_outcome_loop` for any explicit
`FirstEvent` certificate after outcome `o` is supplied. -/
theorem raw_measure_outcome_first_event :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) {n steps k : ℕ}
        (w : Fin N) (rest : List (Fin N)) (ts : List (Task N)) (o : Fin 2)
        {event : Event N} {next : State N},
        Execution W ws V steps (initial n) (.pending w (.erase rest :: ts)) →
        FirstEvent W ws V (supply w o (.erase rest :: ts)) k event next →
        Execution W ws V (steps + 1 + k) (initial n) next ∧
        stateRepeatFuel next ≤ stateRepeatFuel (.pending w (.erase rest :: ts)) ∧
        Runs M
          (decide (o ≠ 0) ::
            RegisteredScanConfiguredMeasurement.response W ws V w (.erase rest :: ts))
          (RegisteredScanDispatcher.reply W ws V event next)
          (C * k * (RegisteredScanDriverLoopStorage.budgetBits W ws V n) ^ 3)
          (C * k * (RegisteredScanDriverLoopStorage.budgetBits W ws V n) ^ 3) := by
  obtain ⟨q, M, C, hC, hM⟩ := raw_measure_outcome_loop
  refine ⟨q, M, C, hC, ?_⟩
  intro N W ws V n steps k w rest ts o event next hexPending hfirst
  obtain ⟨_, _, k', event', next', hfirst', _, _, _, hexNext, hfuel, hrun⟩ :=
    hM W ws V w rest ts o hexPending
  obtain ⟨rfl, rfl, rfl⟩ :=
    RegisteredScanActionModeResume.firstEvent_unique hfirst hfirst'
  exact ⟨hexNext, hfuel, hrun⟩

/-- Unified gate-resume loop bundling `raw_mode_resume_loop` with reachability
of `next` and repeat-fuel monotonicity `stateRepeatFuel next ≤ stateRepeatFuel before`. -/
theorem raw_gate_resume_loop_fuel :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) {n steps : ℕ}
        {before : State N} (previous : FiniteGateCode) {ts : List (Task N)},
        Execution W ws V steps (initial n) before →
        advance W ws V before none = .ok (.gate previous, .running ts) →
        ∃ (k : ℕ) (event : Event N) (next : State N),
          FirstEvent W ws V ts k event next ∧ 1 ≤ k ∧
          k ≤ stateBudget W ws V (.running ts) ∧ event ≠ .silent ∧
          Execution W ws V (steps + 1 + k) (initial n) next ∧
          stateRepeatFuel next ≤ stateRepeatFuel before ∧
          Runs M (RegisteredScanDispatcher.reply W ws V (.gate previous) (.running ts))
            (RegisteredScanDispatcher.reply W ws V event next)
            (C * k * (RegisteredScanDriverLoopStorage.budgetBits W ws V n) ^ 3)
            (C * k * (RegisteredScanDriverLoopStorage.budgetBits W ws V n) ^ 3) := by
  obtain ⟨q, M, C, hC, hM⟩ := RegisteredScanActionModeResume.raw_mode_resume_loop
  refine ⟨q, M, C, hC, ?_⟩
  intro N W ws V n steps before previous ts hexBefore hprev
  obtain ⟨k, event, next, hfirst, hk1, hkle, hne, hrun⟩ :=
    hM W ws V previous hexBefore hprev
  have hexAfter : Execution W ws V (steps + 1) (initial n) (.running ts) :=
    RegisteredScanDriverLoopTrace.execution_snoc hexBefore hprev
  have hexNext : Execution W ws V (steps + 1 + k) (initial n) next :=
    RegisteredScanDriverLoopTrace.execution_append hexAfter
      (RegisteredScanDriverLoopTrace.execution hfirst)
  have hfuel : stateRepeatFuel next ≤ stateRepeatFuel before :=
    gate_firstEvent_stateRepeatFuel_le W ws V hprev hfirst
  exact ⟨k, event, next, hfirst, hk1, hkle, hne, hexNext, hfuel, hrun⟩

/-- Direct instantiation of `raw_gate_resume_loop_fuel` for any explicit
`FirstEvent` certificate. -/
theorem raw_gate_resume_first_event_fuel :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) {n steps k : ℕ}
        {before : State N} (previous : FiniteGateCode) {ts : List (Task N)}
        {event : Event N} {next : State N},
        Execution W ws V steps (initial n) before →
        advance W ws V before none = .ok (.gate previous, .running ts) →
        FirstEvent W ws V ts k event next →
        Execution W ws V (steps + 1 + k) (initial n) next ∧
        stateRepeatFuel next ≤ stateRepeatFuel before ∧
        Runs M (RegisteredScanDispatcher.reply W ws V (.gate previous) (.running ts))
          (RegisteredScanDispatcher.reply W ws V event next)
          (C * k * (RegisteredScanDriverLoopStorage.budgetBits W ws V n) ^ 3)
          (C * k * (RegisteredScanDriverLoopStorage.budgetBits W ws V n) ^ 3) := by
  obtain ⟨q, M, C, hC, hM⟩ := raw_gate_resume_loop_fuel
  refine ⟨q, M, C, hC, ?_⟩
  intro N W ws V n steps k before previous ts event next hexBefore hprev hfirst
  obtain ⟨k', event', next', hfirst', _, _, _, hexNext, hfuel, hrun⟩ :=
    hM W ws V previous hexBefore hprev
  obtain ⟨rfl, rfl, rfl⟩ :=
    RegisteredScanActionModeResume.firstEvent_unique hfirst hfirst'
  exact ⟨hexNext, hfuel, hrun⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalEventStep

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanExternalEventStep
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalEventStep
  (stateRepeatFuel_supply SilentLoop
   silentLoop_replicate_repeatFuel_conservation silentLoop_repeatFuel_conservation
   silentLoop_stateRepeatFuel_le firstEvent_traceExecution
   firstEvent_replicate_repeatFuel_conservation firstEvent_repeatFuel_conservation
   firstEvent_stateRepeatFuel_le pending_firstEvent_stateRepeatFuel_le
   gate_firstEvent_stateRepeatFuel_le firstEvent_of_silentLoop
   exists_silentLoop_of_firstEvent supply_envelope_length_le
   pending_param_le_envelope raw_measure_outcome_step
   raw_measure_outcome_loop raw_measure_outcome_first_event
   raw_gate_resume_loop_fuel raw_gate_resume_first_event_fuel)
end QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanExternalEventStep
