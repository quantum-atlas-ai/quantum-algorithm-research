import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanActionModeResume
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearchTests.CouplingCPActionModeResumeRegression

open Turing


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanController
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDriverLoopTrace (FirstEvent)
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanActionModeResume

example :
    @strip_raw_machine =
      (strip_raw_machine :
        ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
          ∀ payload : Bits, Runs M ([true, false] ++ payload) payload
            (C * (1 + payload.length) ^ 2) (C * (1 + payload.length) ^ 2)) := rfl

example :
    @complete_poly =
      (complete_poly :
        ∀ (payload : Bits) (v : Local),
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
            ⟨some (.first 0), v, store ([true, false] ++ payload).reverse []⟩
            ⟨none, none, store payload.reverse []⟩
            (1000 * (1 + payload.length) ^ 2)) := rfl

example :
    @reply_gate_factor =
      (fun {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
          (V : List FiniteGateCode) (g : FiniteGateCode) (s : State N) =>
        (reply_gate_factor W ws V g s :
          RegisteredScanDispatcher.reply W ws V (.gate g) s =
            [true, false] ++ RegisteredScanConfiguredGate.response W ws V g s)) := rfl

example :
    @raw_mode_gate_response =
      (raw_mode_gate_response :
        ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
          ∀ (g : FiniteGateCode) (tail : Bits),
            let D := 1 + (RegisteredScanGateRecord.bits g).length + tail.length
            Runs M ([true, false] ++ RegisteredScanGateRecord.bits g ++ tail)
              tail.reverse
              (C * D ^ 2) (C * D ^ 2)) := rfl

example :
    @raw_configured_mode_resume =
      (raw_configured_mode_resume :
        ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
          ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
            (V : List FiniteGateCode) (g : FiniteGateCode) (s : State N),
            let D := 1 + (RegisteredScanGateRecord.bits g).length +
              (RegisteredScanControlBits.state s).length +
              (RegisteredScanConfiguredGate.configBits W ws V).length
            Runs M (RegisteredScanDispatcher.reply W ws V (.gate g) s)
              (RegisteredScanConfiguredGate.request W ws V s)
              (C * D ^ 2) (C * D ^ 2)) := rfl

example :
    @raw_mode_resume_step =
      (raw_mode_resume_step :
        ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
          ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
            (V : List FiniteGateCode) {n steps : ℕ}
            (previous : FiniteGateCode) {ts : List (Task N)},
            Execution W ws V steps (initial n) (.running ts) →
            let pair := tickResult (tick W ws V ts)
            let D := 1 + (RegisteredScanGateRecord.bits previous).length +
              (RegisteredScanControlBits.state (.running ts)).length +
              (RegisteredScanConfiguredGate.configBits W ws V).length
            Runs M (RegisteredScanDispatcher.reply W ws V (.gate previous) (.running ts))
              (RegisteredScanDispatcher.reply W ws V pair.1 pair.2)
              (C * D ^ 3) (C * D ^ 3) ∧
            advance W ws V (.running ts) none = .ok pair) := rfl

example :
    @advance_gate_state_length =
      (fun {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
          (V : List FiniteGateCode) (before nextState : State N)
          (previous : FiniteGateCode)
          (hprev : advance W ws V before none = .ok (.gate previous, nextState)) =>
        (advance_gate_state_length W ws V before nextState previous hprev :
          (RegisteredScanGateRecord.bits previous).length +
            (RegisteredScanControlBits.state nextState).length =
            (RegisteredScanControlBits.state before).length)) := rfl

example :
    @raw_mode_resume_loop =
      (raw_mode_resume_loop :
        ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
          ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
            (V : List FiniteGateCode) {n steps : ℕ}
            {before : State N} (previous : FiniteGateCode) {ts : List (Task N)},
            Execution W ws V steps (initial n) before →
            advance W ws V before none = .ok (.gate previous, .running ts) →
            ∃ (k : ℕ) (event : Event N) (next : State N),
              FirstEvent W ws V ts k event next ∧ 1 ≤ k ∧
              k ≤ stateBudget W ws V (.running ts) ∧ event ≠ .silent ∧
              Runs M (RegisteredScanDispatcher.reply W ws V (.gate previous) (.running ts))
                (RegisteredScanDispatcher.reply W ws V event next)
                (C * k * (RegisteredScanDriverLoopStorage.budgetBits W ws V n) ^ 3)
                (C * k * (RegisteredScanDriverLoopStorage.budgetBits W ws V n) ^ 3)) := rfl

example :
    @raw_mode_resume_first_event =
      (raw_mode_resume_first_event :
        ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
          ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
            (V : List FiniteGateCode) {n steps k : ℕ}
            {before : State N} (previous : FiniteGateCode) {ts : List (Task N)}
            {event : Event N} {next : State N},
            Execution W ws V steps (initial n) before →
            advance W ws V before none = .ok (.gate previous, .running ts) →
            FirstEvent W ws V ts k event next →
            Runs M (RegisteredScanDispatcher.reply W ws V (.gate previous) (.running ts))
              (RegisteredScanDispatcher.reply W ws V event next)
              (C * k * (RegisteredScanDriverLoopStorage.budgetBits W ws V n) ^ 3)
              (C * k * (RegisteredScanDriverLoopStorage.budgetBits W ws V n) ^ 3)) := rfl

/-- One fixed mode-10 stripper works on both empty and non-empty payloads. -/
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      Runs M [true, false] [] (C * 1 ^ 2) (C * 1 ^ 2) ∧
      Runs M [true, false, true, false, true] [true, false, true]
        (C * 4 ^ 2) (C * 4 ^ 2) := by
  obtain ⟨q, M, C, hC, hM⟩ := strip_raw_machine
  exact ⟨q, M, C, hC, hM [], hM [true, false, true]⟩

/-- One fixed mode-10 + gate-record response machine handles all five gate tags. -/
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      (let tail : Bits := [true, false, true]
       let runFor (g : FiniteGateCode) :=
         let D := 1 + (RegisteredScanGateRecord.bits g).length + tail.length
         Runs M ([true, false] ++ RegisteredScanGateRecord.bits g ++ tail)
           tail.reverse
           (C * D ^ 2) (C * D ^ 2)
       runFor (.h 0) ∧ runFor (.x 5) ∧ runFor (.t 2) ∧
       runFor (.tdg 3) ∧ runFor (.cx 5 2)) := by
  obtain ⟨q, M, C, hC, hM⟩ := raw_mode_gate_response
  refine ⟨q, M, C, hC, ?_⟩
  dsimp only
  exact ⟨hM (.h 0) [true, false, true],
    hM (.x 5) [true, false, true],
    hM (.t 2) [true, false, true],
    hM (.tdg 3) [true, false, true],
    hM (.cx 5 2) [true, false, true]⟩

def sampleW : List FiniteGateCode := [.h 0, .cx 0 1]
def sampleWs : List (Fin 3) := [⟨0, by decide⟩]
def sampleV : List FiniteGateCode := [.x 1]

def stateAfterRepeat : State 3 :=
  .running [.word sampleW, .erase sampleWs, .word sampleV, .repeat 0]

def stateAfterFirstGate : State 3 :=
  .running [.word [.cx 0 1], .erase sampleWs, .word sampleV, .repeat 0]

def stateAfterSecondGate : State 3 :=
  .running [.word [], .erase sampleWs, .word sampleV, .repeat 0]

def stateAfterMeasure : State 3 :=
  .pending ⟨0, by decide⟩ [.erase [], .word sampleV, .repeat 0]

theorem exec_after_repeat :
    Execution sampleW sampleWs sampleV 1 (initial 1) stateAfterRepeat :=
  .step none .silent rfl (.nil stateAfterRepeat)

theorem step_first_gate :
    advance sampleW sampleWs sampleV stateAfterRepeat none =
      .ok (.gate (.h 0), stateAfterFirstGate) := rfl

theorem exec_after_first_gate :
    Execution sampleW sampleWs sampleV 2 (initial 1) stateAfterFirstGate :=
  RegisteredScanDriverLoopTrace.execution_snoc exec_after_repeat step_first_gate

theorem step_second_gate :
    advance sampleW sampleWs sampleV stateAfterFirstGate none =
      .ok (.gate (.cx 0 1), stateAfterSecondGate) := rfl

/-- Concrete reachable gate-to-gate resumption and gate-to-measure resumption
across a silent word pop. -/
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      let B := RegisteredScanDriverLoopStorage.budgetBits sampleW sampleWs sampleV 1
      Runs M
        (RegisteredScanDispatcher.reply sampleW sampleWs sampleV
          (.gate (.h 0)) stateAfterFirstGate)
        (RegisteredScanDispatcher.reply sampleW sampleWs sampleV
          (.gate (.cx 0 1)) stateAfterSecondGate)
        (C * 1 * B ^ 3) (C * 1 * B ^ 3) ∧
      Runs M
        (RegisteredScanDispatcher.reply sampleW sampleWs sampleV
          (.gate (.cx 0 1)) stateAfterSecondGate)
        (RegisteredScanDispatcher.reply sampleW sampleWs sampleV
          (.measure ⟨0, by decide⟩) stateAfterMeasure)
        (C * 2 * B ^ 3) (C * 2 * B ^ 3) := by
  obtain ⟨q, M, C, hC, hM⟩ := raw_mode_resume_first_event
  refine ⟨q, M, C, hC, ?_, ?_⟩
  · have hfirst : FirstEvent sampleW sampleWs sampleV
        [.word [.cx 0 1], .erase sampleWs, .word sampleV, .repeat 0] 1
        (.gate (.cx 0 1)) stateAfterSecondGate :=
      .stop rfl (by simp)
    exact hM sampleW sampleWs sampleV (.h 0)
      exec_after_repeat step_first_gate hfirst
  · have hfirst : FirstEvent sampleW sampleWs sampleV
        [.word [], .erase sampleWs, .word sampleV, .repeat 0] 2
        (.measure ⟨0, by decide⟩) stateAfterMeasure :=
      .silent rfl (.stop rfl (by simp))
    exact hM sampleW sampleWs sampleV (.cx 0 1)
      exec_after_first_gate step_second_gate hfirst

-- Specialization to the actual source program configuration `(W, ws, V)`.
section SourceInstance
open RegisteredScanMass GrandDAGScan RegisteredScanCleanupLayout

example {m c p R J : ℕ}
    (g : GrandDAGBlock m (Fin (slots p * c)))
    (image : GrandDAGBlock (m + R) (Fin m)) (pre : Preimage m R J)
    (b : ℕ) (hb : 0 < b) (hcap : R + J = p + 1)
    (n steps : ℕ)
    (before : State (Width g b hb pre.nodes (block image pre).nodes))
    (previous : FiniteGateCode)
    (ts : List (Task (Width g b hb pre.nodes (block image pre).nodes)))
    (hex : Execution
      (RegisteredScanPartialCleanup.word g image pre b hb hcap)
      (GrandObserved.seedWires (wires g b hb hcap pre.nodes (block image pre).nodes))
      (GrandReturned.swapWord (wires g b hb hcap pre.nodes (block image pre).nodes))
      steps (initial n) before)
    (hprev : advance
      (RegisteredScanPartialCleanup.word g image pre b hb hcap)
      (GrandObserved.seedWires (wires g b hb hcap pre.nodes (block image pre).nodes))
      (GrandReturned.swapWord (wires g b hb hcap pre.nodes (block image pre).nodes))
      before none = .ok (.gate previous, .running ts)) :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      let e := wires g b hb hcap pre.nodes (block image pre).nodes
      let W := RegisteredScanPartialCleanup.word g image pre b hb hcap
      let ws := GrandObserved.seedWires e
      let V := GrandReturned.swapWord e
      let B := RegisteredScanDriverLoopStorage.budgetBits W ws V n
      ∃ (k : ℕ) (event : Event (Width g b hb pre.nodes (block image pre).nodes))
        (next : State (Width g b hb pre.nodes (block image pre).nodes)),
        FirstEvent W ws V ts k event next ∧ 1 ≤ k ∧
        k ≤ stateBudget W ws V (.running ts) ∧ event ≠ .silent ∧
        Runs M (RegisteredScanDispatcher.reply W ws V (.gate previous) (.running ts))
          (RegisteredScanDispatcher.reply W ws V event next)
          (C * k * B ^ 3) (C * k * B ^ 3) := by
  obtain ⟨q, M, C, hC, hM⟩ := raw_mode_resume_loop
  refine ⟨q, M, C, hC, ?_⟩
  exact hM _ _ _ previous hex hprev

end SourceInstance

#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanActionModeResume.strip_raw_machine
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanActionModeResume.raw_mode_gate_response
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanActionModeResume.raw_configured_mode_resume
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanActionModeResume.raw_mode_resume_step
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanActionModeResume.advance_gate_state_length
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanActionModeResume.raw_mode_resume_loop
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanActionModeResume.raw_mode_resume_first_event

end QuantumAlgorithmResearchTests.CouplingCPActionModeResumeRegression
