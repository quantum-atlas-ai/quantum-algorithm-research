import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanExternalEventStep
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearchTests.CouplingCPExternalEventStepRegression

open Turing


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanController
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDriverLoopTrace (FirstEvent)
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalEventStep

example :
    @stateRepeatFuel_supply =
      (fun {N : ℕ} (w : Fin N) (o : Fin 2) (tasks : List (Task N)) =>
        (stateRepeatFuel_supply w o tasks :
          stateRepeatFuel (.running (supply w o tasks) : State N) =
            stateRepeatFuel (.pending w tasks : State N))) := rfl

example :
    @silentLoop_repeatFuel_conservation =
      (fun {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
          (V : List FiniteGateCode) {ts next : List (Task N)} {k : ℕ}
          (h : SilentLoop W ws V ts k next) =>
        (silentLoop_repeatFuel_conservation W ws V h :
          ∃ trace : List (Option (Fin 2)),
            trace.length = k ∧
            TraceExecution W ws V (.running ts) trace (.running next) ∧
            positiveRepeatSteps W ws V (.running ts) trace +
              stateRepeatFuel (.running next) =
              stateRepeatFuel (.running ts))) := rfl

example :
    @firstEvent_repeatFuel_conservation =
      (fun {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
          (V : List FiniteGateCode) {ts : List (Task N)} {k : ℕ}
          {event : Event N} {next : State N}
          (h : FirstEvent W ws V ts k event next) =>
        (firstEvent_repeatFuel_conservation W ws V h :
          ∃ trace : List (Option (Fin 2)),
            trace.length = k ∧
            TraceExecution W ws V (.running ts) trace next ∧
            positiveRepeatSteps W ws V (.running ts) trace +
              stateRepeatFuel next =
              stateRepeatFuel (.running ts))) := rfl

example :
    @firstEvent_stateRepeatFuel_le =
      (fun {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
          (V : List FiniteGateCode) {ts : List (Task N)} {k : ℕ}
          {event : Event N} {next : State N}
          (h : FirstEvent W ws V ts k event next) =>
        (firstEvent_stateRepeatFuel_le W ws V h :
          stateRepeatFuel next ≤ stateRepeatFuel (.running ts))) := rfl

example :
    @raw_measure_outcome_step =
      (raw_measure_outcome_step :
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
            stateRepeatFuel after = stateRepeatFuel (.pending w tail)) := rfl

example :
    @raw_measure_outcome_loop =
      (raw_measure_outcome_loop :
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
                (C * k * (RegisteredScanDriverLoopStorage.budgetBits W ws V n) ^ 3)) := rfl

example :
    @raw_measure_outcome_first_event =
      (raw_measure_outcome_first_event :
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
              (C * k * (RegisteredScanDriverLoopStorage.budgetBits W ws V n) ^ 3)) := rfl

example :
    @raw_gate_resume_loop_fuel =
      (raw_gate_resume_loop_fuel :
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
                (C * k * (RegisteredScanDriverLoopStorage.budgetBits W ws V n) ^ 3)) := rfl

def sampleW : List FiniteGateCode := [.h 0]
def wireZero : Fin 3 := ⟨0, by decide⟩
def sampleWs : List (Fin 3) := [wireZero]
def sampleV : List FiniteGateCode := [.x 1]

def stateAfterRepeat : State 3 :=
  .running [.word sampleW, .erase sampleWs, .word sampleV, .repeat 1]

def statePending : State 3 :=
  .pending wireZero [.erase [], .word sampleV, .repeat 1]

def stateAfterSwapGate : State 3 :=
  .running [.word [], .repeat 1]

def stateAfterResetGate : State 3 :=
  .running [.word [], .erase [], .word sampleV, .repeat 1]

/-- Both measurement outcomes (`o = 0` and `o = 1`) preserve repeat fuel. -/
example :
    stateRepeatFuel (.running (supply wireZero 0 [.erase [], .word sampleV, .repeat 1])) = 1 ∧
    stateRepeatFuel (.running (supply wireZero 1 [.erase [], .word sampleV, .repeat 1])) = 1 ∧
    stateRepeatFuel statePending = 1 := ⟨rfl, rfl, rfl⟩

/-- Concrete `SilentLoop` across positive-repeat expansion, checking exact
repeat-fuel conservation. -/
example :
    SilentLoop sampleW sampleWs sampleV [.repeat 2] 1
      [.word sampleW, .erase sampleWs, .word sampleV, .repeat 1] ∧
    positiveRepeatSteps sampleW sampleWs sampleV (.running [.repeat 2])
        (List.replicate 1 none) +
      stateRepeatFuel stateAfterRepeat =
      stateRepeatFuel (.running [.repeat 2] : State 3) :=
  ⟨.step rfl (.nil _),
   silentLoop_replicate_repeatFuel_conservation sampleW sampleWs sampleV
     (.step rfl (.nil _))⟩

theorem exec_pending :
    Execution sampleW sampleWs sampleV 4 (initial 2) statePending :=
  .step none .silent rfl
    (.step none (.gate (.h 0)) rfl
      (.step none .silent rfl
        (.step none (.measure wireZero) rfl (.nil statePending))))

/-- Concrete post-measurement loop on both outcomes `o = 0` and `o = 1`:
- For `o = 0`, `supply` leaves `[.erase [], .word sampleV, .repeat 1]`, which
  silently pops `.erase []` and halts at `.gate (.x 1)` in `k = 2` steps.
- For `o = 1`, `supply` prepends `.word [.x 0]`, which immediately halts at
  `.gate (.x 0)` in `k = 1` step. -/
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      let B := RegisteredScanDriverLoopStorage.budgetBits sampleW sampleWs sampleV 2
      let tail : List (Task 3) := [.erase [], .word sampleV, .repeat 1]
      (Execution sampleW sampleWs sampleV 7 (initial 2) stateAfterSwapGate ∧
       stateRepeatFuel stateAfterSwapGate ≤ stateRepeatFuel statePending ∧
       Runs M
         (false :: RegisteredScanConfiguredMeasurement.response sampleW sampleWs sampleV
           wireZero tail)
         (RegisteredScanDispatcher.reply sampleW sampleWs sampleV
           (.gate (.x 1)) stateAfterSwapGate)
         (C * 2 * B ^ 3) (C * 2 * B ^ 3)) ∧
      (Execution sampleW sampleWs sampleV 6 (initial 2) stateAfterResetGate ∧
       stateRepeatFuel stateAfterResetGate ≤ stateRepeatFuel statePending ∧
       Runs M
         (true :: RegisteredScanConfiguredMeasurement.response sampleW sampleWs sampleV
           wireZero tail)
         (RegisteredScanDispatcher.reply sampleW sampleWs sampleV
           (.gate (.x 0)) stateAfterResetGate)
         (C * 1 * B ^ 3) (C * 1 * B ^ 3)) := by
  obtain ⟨q, M, C, hC, hM⟩ := raw_measure_outcome_first_event
  refine ⟨q, M, C, hC, ?_, ?_⟩
  · have hfirst0 : FirstEvent sampleW sampleWs sampleV
        (supply wireZero 0 [.erase [], .word sampleV, .repeat 1]) 2
        (.gate (.x 1)) stateAfterSwapGate :=
      .silent rfl (.stop rfl (by simp))
    exact hM sampleW sampleWs sampleV wireZero [] [.word sampleV, .repeat 1] 0
      exec_pending hfirst0
  · have hfirst1 : FirstEvent sampleW sampleWs sampleV
        (supply wireZero 1 [.erase [], .word sampleV, .repeat 1]) 1
        (.gate (.x 0)) stateAfterResetGate :=
      .stop rfl (by simp)
    exact hM sampleW sampleWs sampleV wireZero [] [.word sampleV, .repeat 1] 1
      exec_pending hfirst1

-- Specialization to the actual source program configuration `(W, ws, V)`.
section SourceInstance
open RegisteredScanMass GrandDAGScan RegisteredScanCleanupLayout

example {m c p R J : ℕ}
    (g : GrandDAGBlock m (Fin (slots p * c)))
    (image : GrandDAGBlock (m + R) (Fin m)) (pre : Preimage m R J)
    (b : ℕ) (hb : 0 < b) (hcap : R + J = p + 1)
    (n steps : ℕ)
    (w : Fin (Width g b hb pre.nodes (block image pre).nodes))
    (rest : List (Fin (Width g b hb pre.nodes (block image pre).nodes)))
    (ts : List (Task (Width g b hb pre.nodes (block image pre).nodes)))
    (o : Fin 2)
    (hex : Execution
      (RegisteredScanPartialCleanup.word g image pre b hb hcap)
      (GrandObserved.seedWires (wires g b hb hcap pre.nodes (block image pre).nodes))
      (GrandReturned.swapWord (wires g b hb hcap pre.nodes (block image pre).nodes))
      steps (initial n) (.pending w (.erase rest :: ts))) :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      let e := wires g b hb hcap pre.nodes (block image pre).nodes
      let W := RegisteredScanPartialCleanup.word g image pre b hb hcap
      let ws := GrandObserved.seedWires e
      let V := GrandReturned.swapWord e
      let tail := .erase rest :: ts
      let after := State.running (supply w o tail)
      let B := RegisteredScanDriverLoopStorage.budgetBits W ws V n
      advance W ws V (.pending w tail) (some o) = .ok (.silent, after) ∧
      stateDenote W ws V after =
        FixedAngle.labelResetMeasured w o (denote W ws V tail) ∧
      ∃ (k : ℕ) (event : Event (Width g b hb pre.nodes (block image pre).nodes))
        (next : State (Width g b hb pre.nodes (block image pre).nodes)),
        FirstEvent W ws V (supply w o tail) k event next ∧ 1 ≤ k ∧
        k ≤ stateBudget W ws V after ∧ event ≠ .silent ∧
        Execution W ws V (steps + 1 + k) (initial n) next ∧
        stateRepeatFuel next ≤ stateRepeatFuel (.pending w tail) ∧
        Runs M
          (decide (o ≠ 0) :: RegisteredScanConfiguredMeasurement.response W ws V w tail)
          (RegisteredScanDispatcher.reply W ws V event next)
          (C * k * B ^ 3) (C * k * B ^ 3) := by
  obtain ⟨q, M, C, hC, hM⟩ := raw_measure_outcome_loop
  refine ⟨q, M, C, hC, ?_⟩
  exact hM _ _ _ w rest ts o hex

end SourceInstance

#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalEventStep.stateRepeatFuel_supply
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalEventStep.silentLoop_repeatFuel_conservation
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalEventStep.firstEvent_repeatFuel_conservation
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalEventStep.firstEvent_stateRepeatFuel_le
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalEventStep.raw_measure_outcome_step
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalEventStep.raw_measure_outcome_loop
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalEventStep.raw_measure_outcome_first_event
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalEventStep.raw_gate_resume_loop_fuel
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalEventStep.raw_gate_resume_first_event_fuel

end QuantumAlgorithmResearchTests.CouplingCPExternalEventStepRegression
