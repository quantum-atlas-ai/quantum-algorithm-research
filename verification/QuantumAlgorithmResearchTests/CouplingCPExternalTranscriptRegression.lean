import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanExternalTranscript
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedHermitianSpectrum
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedStage.CertifiedHermitianSpectrum
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearchTests.CouplingCPExternalTranscriptRegression

open Turing


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanController
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDriverLoopTrace (FirstEvent)
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalTranscript

example :
    @ExternalStep.execution =
      (fun {N : ℕ} {W : List FiniteGateCode} {ws : List (Fin N)}
          {V : List FiniteGateCode} {ev₁ ev₂ : Event N} {st₁ st₂ : State N}
          {fb : Option (Fin 2)} {k : ℕ}
          (h : ExternalStep W ws V ev₁ st₁ fb k ev₂ st₂) =>
        (h.execution :
          Execution W ws V (stepControllerCalls fb k) st₁ st₂)) := rfl

example :
    @ExternalStep.shape_and_budget =
      (fun {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
          (V : List FiniteGateCode) (j : ℕ)
          {ev₁ ev₂ : Event N} {st₁ st₂ : State N} {fb : Option (Fin 2)} {k : ℕ}
          (h : ExternalStep W ws V ev₁ st₁ fb k ev₂ st₂)
          (hs : RegisteredScanControllerStorage.Shape W ws V j st₁) =>
        (h.shape_and_budget W ws V j hs :
          RegisteredScanControllerStorage.Shape W ws V j st₂ ∧
          k + stateBudget W ws V st₂ ≤ stateBudget W ws V st₁ ∧
          ∃ trace : List (Option (Fin 2)),
            trace.length = k ∧
            TraceExecution W ws V (postFeedbackState st₁ fb) trace st₂ ∧
            positiveRepeatSteps W ws V (postFeedbackState st₁ fb) trace +
              stateRepeatFuel st₂ =
              stateRepeatFuel st₁)) := rfl

example :
    @ExternalTranscript.shape_and_budget =
      (fun {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
          (V : List FiniteGateCode) (j : ℕ)
          {ev₁ ev₂ : Event N} {st₁ st₂ : State N}
          {fbs : List (Option (Fin 2))} {total : ℕ}
          (h : ExternalTranscript W ws V ev₁ st₁ fbs total ev₂ st₂)
          (hs : RegisteredScanControllerStorage.Shape W ws V j st₁) =>
        (h.shape_and_budget W ws V j hs :
          RegisteredScanControllerStorage.Shape W ws V j st₂ ∧
          total + stateBudget W ws V st₂ ≤ stateBudget W ws V st₁)) := rfl

example :
    @ExternalTranscript.execution_from_initial =
      (fun {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
          (V : List FiniteGateCode) (j : ℕ)
          {k₀ totalSteps : ℕ} {ev₀ evFinal : Event N} {st₀ stFinal : State N}
          {fbs : List (Option (Fin 2))}
          (h₀ : FirstEvent W ws V [.repeat j] k₀ ev₀ st₀)
          (htr : ExternalTranscript W ws V ev₀ st₀ fbs totalSteps evFinal stFinal) =>
        (htr.execution_from_initial W ws V j h₀ :
          RegisteredScanControllerStorage.Shape W ws V j stFinal ∧
          k₀ + totalSteps + stateBudget W ws V stFinal ≤ stateBudget W ws V (initial j) ∧
          k₀ + totalSteps ≤ j * (W.length + V.length + 4 * ws.length + 4) + 2 ∧
          ∃ m : ℕ, k₀ + totalSteps ≤ m ∧ Execution W ws V m (initial j) stFinal)) := rfl

example :
    @ExternalTranscript.repeatFuel_conservation_from_initial =
      (fun {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
          (V : List FiniteGateCode) (j : ℕ)
          {k₀ totalSteps : ℕ} {ev₀ evFinal : Event N} {st₀ stFinal : State N}
          {fbs : List (Option (Fin 2))}
          (h₀ : FirstEvent W ws V [.repeat j] k₀ ev₀ st₀)
          (htr : ExternalTranscript W ws V ev₀ st₀ fbs totalSteps evFinal stFinal) =>
        (htr.repeatFuel_conservation_from_initial W ws V j h₀ :
          ∃ executedRepeats : ℕ,
            executedRepeats + stateRepeatFuel stFinal = j ∧
            (evFinal = .finish → executedRepeats = j))) := rfl

example :
    @ExternalStep.raw_realizable =
      (ExternalStep.raw_realizable :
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
            ExternalStepRuns MG MM C W ws V j ev₁ st₁ fb k ev₂ st₂) := rfl

example :
    @ExternalTranscript.raw_machines =
      (ExternalTranscript.raw_machines :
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
            ExternalTranscriptRuns MG MM C W ws V j
              ev₀ st₀ fbs totalSteps evFinal stFinal ∧
            RegisteredScanControllerStorage.Shape W ws V j stFinal ∧
            k₀ + totalSteps + stateBudget W ws V stFinal ≤ stateBudget W ws V (initial j) ∧
            k₀ + totalSteps ≤ j * (W.length + V.length + 4 * ws.length + 4) + 2 ∧
            ∃ executedRepeats : ℕ,
              executedRepeats + stateRepeatFuel stFinal = j ∧
              (evFinal = .finish → executedRepeats = j)) := rfl

def sampleW : List FiniteGateCode := [.h 0]
def wireZero : Fin 3 := ⟨0, by decide⟩
def sampleWs : List (Fin 3) := [wireZero]
def sampleV : List FiniteGateCode := [.x 1]

def stateAfterFirstGate : State 3 :=
  .running [.word [], .erase sampleWs, .word sampleV, .repeat 0]

def statePending : State 3 :=
  .pending wireZero [.erase [], .word sampleV, .repeat 0]

def stateAfterResetGate : State 3 :=
  .running [.word [], .erase [], .word sampleV, .repeat 0]

def stateAfterSwapGate : State 3 :=
  .running [.word [], .repeat 0]

theorem initial_firstEvent :
    FirstEvent sampleW sampleWs sampleV [.repeat 1] 2
      (.gate (.h 0)) stateAfterFirstGate :=
  .silent rfl (.stop rfl (by simp))

theorem step_gate_to_measure :
    ExternalStep sampleW sampleWs sampleV
      (.gate (.h 0)) stateAfterFirstGate none 2
      (.measure wireZero) statePending :=
  .gate (.h 0) [.word [], .erase sampleWs, .word sampleV, .repeat 0] 2
    (.measure wireZero) statePending
    (.silent rfl (.stop rfl (by simp)))

theorem step_measure_zero_to_swap :
    ExternalStep sampleW sampleWs sampleV
      (.measure wireZero) statePending (some 0) 2
      (.gate (.x 1)) stateAfterSwapGate :=
  .measure wireZero [] [.word sampleV, .repeat 0] 0 2
    (.gate (.x 1)) stateAfterSwapGate
    (.silent rfl (.stop rfl (by simp)))

theorem step_measure_one_to_reset :
    ExternalStep sampleW sampleWs sampleV
      (.measure wireZero) statePending (some 1) 1
      (.gate (.x 0)) stateAfterResetGate :=
  .measure wireZero [] [.word sampleV, .repeat 0] 1 1
    (.gate (.x 0)) stateAfterResetGate
    (.stop rfl (by simp))

theorem step_reset_to_swap :
    ExternalStep sampleW sampleWs sampleV
      (.gate (.x 0)) stateAfterResetGate none 3
      (.gate (.x 1)) stateAfterSwapGate :=
  .gate (.x 0) [.word [], .erase [], .word sampleV, .repeat 0] 3
    (.gate (.x 1)) stateAfterSwapGate
    (.silent rfl (.silent rfl (.stop rfl (by simp))))

theorem step_swap_to_finish :
    ExternalStep sampleW sampleWs sampleV
      (.gate (.x 1)) stateAfterSwapGate none 3
      .finish .finished :=
  .gate (.x 1) [.word [], .repeat 0] 3
    .finish .finished
    (.silent rfl (.silent rfl (.stop rfl (by simp))))

/-- Complete multi-event external transcript from `initial 1` to `.finish`
under measurement outcome `o = 0`. -/
theorem transcript_outcome_zero :
    ExternalTranscript sampleW sampleWs sampleV
      (.gate (.h 0)) stateAfterFirstGate
      [none, some 0, none] 7
      .finish .finished :=
  .cons step_gate_to_measure
    (.cons step_measure_zero_to_swap
      (.cons step_swap_to_finish (.nil .finish .finished)))

/-- Complete multi-event external transcript from `initial 1` to `.finish`
under measurement outcome `o = 1` (which schedules and executes `.x 0`). -/
theorem transcript_outcome_one :
    ExternalTranscript sampleW sampleWs sampleV
      (.gate (.h 0)) stateAfterFirstGate
      [none, some 1, none, none] 9
      .finish .finished :=
  .cons step_gate_to_measure
    (.cons step_measure_one_to_reset
      (.cons step_reset_to_swap
        (.cons step_swap_to_finish (.nil .finish .finished))))

/-- Both complete transcripts (`o = 0` and `o = 1`) are realized by the same
triple of fixed raw machines `(ML, MG, MM)` and conserve repeat fuel `executedRepeats = 1`. -/
example :
    ∃ (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C : ℕ),
      0 < C ∧
      let B := RegisteredScanDriverLoopStorage.budgetBits sampleW sampleWs sampleV 1
      Runs ML (RegisteredScanConfiguredGate.request sampleW sampleWs sampleV (initial 1))
        (RegisteredScanDispatcher.reply sampleW sampleWs sampleV
          (.gate (.h 0)) stateAfterFirstGate)
        (C * 2 * B ^ 3) (C * 2 * B ^ 3) ∧
      ExternalTranscriptRuns MG MM C sampleW sampleWs sampleV 1
        (.gate (.h 0)) stateAfterFirstGate [none, some 0, none] 7 .finish .finished ∧
      ExternalTranscriptRuns MG MM C sampleW sampleWs sampleV 1
        (.gate (.h 0)) stateAfterFirstGate [none, some 1, none, none] 9 .finish .finished ∧
      RegisteredScanControllerStorage.Shape sampleW sampleWs sampleV 1
        (.finished : State 3) ∧
      (∃ executedRepeats : ℕ, executedRepeats = 1) := by
  obtain ⟨qL, ML, qG, MG, qM, MM, C, hC, hAll⟩ :=
    ExternalTranscript.raw_machines
  obtain ⟨hrun₀, htr₀, hshape, _, _, execRep, _, hfin⟩ :=
    hAll sampleW sampleWs sampleV 1 initial_firstEvent transcript_outcome_zero
  obtain ⟨_, htr₁, _, _, _, _⟩ :=
    hAll sampleW sampleWs sampleV 1 initial_firstEvent transcript_outcome_one
  exact ⟨qL, ML, qG, MG, qM, MM, C, hC,
    hrun₀, htr₀, htr₁, hshape, execRep, hfin rfl⟩

-- Specialization to the actual source program configuration `(W, ws, V)`.
section SourceInstance
open RegisteredScanMass GrandDAGScan RegisteredScanCleanupLayout

example {m c p R J : ℕ}
    (g : GrandDAGBlock m (Fin (slots p * c)))
    (image : GrandDAGBlock (m + R) (Fin m)) (pre : Preimage m R J)
    (b : ℕ) (hb : 0 < b) (hcap : R + J = p + 1)
    (j k₀ totalSteps : ℕ)
    (ev₀ evFinal : Event (Width g b hb pre.nodes (block image pre).nodes))
    (st₀ stFinal : State (Width g b hb pre.nodes (block image pre).nodes))
    (fbs : List (Option (Fin 2)))
    (h₀ : FirstEvent
      (RegisteredScanPartialCleanup.word g image pre b hb hcap)
      (GrandObserved.seedWires (wires g b hb hcap pre.nodes (block image pre).nodes))
      (GrandReturned.swapWord (wires g b hb hcap pre.nodes (block image pre).nodes))
      [.repeat j] k₀ ev₀ st₀)
    (htr : ExternalTranscript
      (RegisteredScanPartialCleanup.word g image pre b hb hcap)
      (GrandObserved.seedWires (wires g b hb hcap pre.nodes (block image pre).nodes))
      (GrandReturned.swapWord (wires g b hb hcap pre.nodes (block image pre).nodes))
      ev₀ st₀ fbs totalSteps evFinal stFinal) :
    ∃ (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C : ℕ),
      0 < C ∧
      let e := wires g b hb hcap pre.nodes (block image pre).nodes
      let W := RegisteredScanPartialCleanup.word g image pre b hb hcap
      let ws := GrandObserved.seedWires e
      let V := GrandReturned.swapWord e
      let B := RegisteredScanDriverLoopStorage.budgetBits W ws V j
      Runs ML (RegisteredScanConfiguredGate.request W ws V (initial j))
        (RegisteredScanDispatcher.reply W ws V ev₀ st₀)
        (C * k₀ * B ^ 3) (C * k₀ * B ^ 3) ∧
      ExternalTranscriptRuns MG MM C W ws V j
        ev₀ st₀ fbs totalSteps evFinal stFinal ∧
      RegisteredScanControllerStorage.Shape W ws V j stFinal ∧
      k₀ + totalSteps + stateBudget W ws V stFinal ≤ stateBudget W ws V (initial j) ∧
      k₀ + totalSteps ≤ j * (W.length + V.length + 4 * ws.length + 4) + 2 ∧
      ∃ executedRepeats : ℕ,
        executedRepeats + stateRepeatFuel stFinal = j ∧
        (evFinal = .finish → executedRepeats = j) := by
  obtain ⟨qL, ML, qG, MG, qM, MM, C, hC, hAll⟩ :=
    ExternalTranscript.raw_machines
  refine ⟨qL, ML, qG, MG, qM, MM, C, hC, ?_⟩
  exact hAll _ _ _ j h₀ htr

end SourceInstance

#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalTranscript.ExternalStep.execution
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalTranscript.ExternalStep.shape_and_budget
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalTranscript.ExternalTranscript.shape_and_budget
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalTranscript.ExternalTranscript.execution_from_initial
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalTranscript.ExternalTranscript.repeatFuel_conservation_from_initial
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalTranscript.ExternalStep.raw_realizable
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalTranscript.ExternalTranscript.raw_machines

end QuantumAlgorithmResearchTests.CouplingCPExternalTranscriptRegression
