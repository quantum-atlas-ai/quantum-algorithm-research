import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanTranscriptCompletion
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedHermitianSpectrum
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedStage.CertifiedHermitianSpectrum
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Strict regression tests for `RegisteredScanTranscriptCompletion`:
literal type restatements for `DenoteUnfolds`, its transitivity and transcript
unfolding theorems, and `registered_scan_master_transcript_completion`, concrete
`DenoteUnfolds` derivations on multi-event transcripts for both measurement
outcomes `o = 0` and `o = 1`, and `#print axioms` checks. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

namespace QuantumAlgorithmResearchTests.CouplingCPTranscriptCompletionRegression

open Turing
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix GrandDAGScan GrandObserved
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanMass
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCleanupLayout
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanController
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanFiniteSourcePlan
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalEventStep
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalTranscript
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrimitiveTableBudget
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanTranscriptCompletion
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDriverLoopTrace (FirstEvent)
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## 1. Literal Type Restatements -/

example :
    @DenoteUnfolds.trans =
      (fun {N : ℕ} {C₁ C₂ C₃ : ObservedCircuit (Reg N)}
          {fbs₁ fbs₂ : List (Option (Fin 2))}
          (h₁ : DenoteUnfolds C₁ fbs₁ C₂) (h₂ : DenoteUnfolds C₂ fbs₂ C₃) =>
        (h₁.trans h₂ : DenoteUnfolds C₁ (fbs₁ ++ fbs₂) C₃)) := rfl

example :
    @ExternalStep.denoteUnfolds =
      (fun {N : ℕ} {W : List FiniteGateCode} {ws : List (Fin N)}
          {V : List FiniteGateCode} {ev₁ ev₂ : Event N} {st₁ st₂ : State N}
          {fb : Option (Fin 2)} {k : ℕ}
          (hstep : ExternalStep W ws V ev₁ st₁ fb k ev₂ st₂) =>
        (hstep.denoteUnfolds :
          DenoteUnfolds (eventStateDenote W ws V ev₁ st₁) [fb]
            (eventStateDenote W ws V ev₂ st₂))) := rfl

example :
    @ExternalTranscript.denoteUnfolds =
      (fun {N : ℕ} {W : List FiniteGateCode} {ws : List (Fin N)}
          {V : List FiniteGateCode} {ev₀ evFinal : Event N}
          {st₀ stFinal : State N} {fbs : List (Option (Fin 2))} {totalSteps : ℕ}
          (htr : ExternalTranscript W ws V ev₀ st₀ fbs totalSteps evFinal stFinal) =>
        (htr.denoteUnfolds :
          DenoteUnfolds (eventStateDenote W ws V ev₀ st₀) fbs
            (eventStateDenote W ws V evFinal stFinal))) := rfl

example :
    @ExternalTranscript.denoteUnfolds_finish =
      (fun {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
          (V : List FiniteGateCode) {ts₀ : List (Task N)} {k₀ totalSteps : ℕ}
          {ev₀ evFinal : Event N} {st₀ stFinal : State N}
          {fbs : List (Option (Fin 2))}
          (h₀ : FirstEvent W ws V ts₀ k₀ ev₀ st₀)
          (htr : ExternalTranscript W ws V ev₀ st₀ fbs totalSteps evFinal stFinal)
          (hfin : evFinal = .finish) =>
        (htr.denoteUnfolds_finish W ws V h₀ hfin :
          DenoteUnfolds (eventStateDenote W ws V ev₀ st₀) fbs (.halt false))) := rfl

example :
    @ExternalTranscript.denoteUnfolds_from_initial =
      (fun {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
          (V : List FiniteGateCode) (j : ℕ) {k₀ totalSteps : ℕ}
          {ev₀ evFinal : Event N} {st₀ stFinal : State N}
          {fbs : List (Option (Fin 2))}
          (h₀ : FirstEvent W ws V [.repeat j] k₀ ev₀ st₀)
          (htr : ExternalTranscript W ws V ev₀ st₀ fbs totalSteps evFinal stFinal) =>
        (htr.denoteUnfolds_from_initial W ws V j h₀ :
          DenoteUnfolds (stateDenote W ws V (initial j)) fbs
            (eventStateDenote W ws V evFinal stFinal) ∧
          (evFinal = .finish →
            DenoteUnfolds (stateDenote W ws V (initial j)) fbs (.halt false)))) := rfl

example :
    ∃ (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C_raw : ℕ),
      0 < C_raw ∧
      ∀ {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : WeightedGrandSlots G (2 ^ J))
        (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
        (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
        (_hMatch : MatchesLookup G P.lookup image pre)
        (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
        (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
        (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1)
        (himage : General.Matches (WireEnum.fin m) imageT image)
        (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
        (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
        (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio)
        (_hp : ∀ r : Fin κ, 0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).probability r).2)
        (_hd : ∀ x a : Fin n, 0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).ratio x a).2)
        (C ep er : ℝ) (_hC0 : 0 ≤ C) (_hep : 0 ≤ ep) (_her : 0 ≤ er)
        (_hC : ∀ x a : Fin n, π.prob x / π.prob a ≤ C)
        (_hpe : ∀ r : Fin κ, |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).probabilityValue r - G.probability r| ≤ ep)
        (_hre : ∀ x a : Fin n, |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).ratioValue x a - π.prob x / π.prob a| ≤ er)
        (b : ℕ) (hb : 0 < b) (_hb2 : 2 ≤ b) (j : ℕ) (_hj : 1 ≤ j)
        (ε : ℝ) (_hε : 0 < ε) (_hε1 : ε ≤ 1)
        (_hrot : 48 * (j : ℝ) * ((p + 1 : ℕ) : ℝ) / ε ≤ ((2 ^ b : ℕ) : ℝ))
        (_hepb : ep ≤ (ε ^ 2 / (128 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2)) / (C + 1))
        (_herb : er ≤ ε ^ 2 / (128 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2))
        (_hround : 1 / ((2 ^ k : ℕ) : ℝ) ≤ ε ^ 2 / (128 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2))
        (ρ : Operator n) (_hρ : IsDensityOperator ρ)
        (c u : ℝ) (_hc : 0 ≤ c) (_hmass : ∀ x, 1 ≤ c * π.prob x)
        (_hsurv : ∀ x y, SourcePair.survival S j x y ≤ u)
        (_hmix : c * u ≤ ε ^ 2 / 4),
        let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
        let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
        let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let ws := GrandObserved.seedWires e
        let V := GrandReturned.swapWord e
        let prog := repeatedProgramFromTables κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let ch := repeatedChannelFromTables κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let B_loop := RegisteredScanDriverLoopStorage.budgetBits W' ws V j
        let B_emit := RegisteredScanInitialEmit.budget W' ws V j
        let I := RegisteredScanObserved.inputFrame g image pre b hb n
        let Y := ch.map (I * ρ * I.conjTranspose)
        (W' = RegisteredScanPartialCleanup.word g image pre b hb hcap ∧
          prog = RegisteredScanReturned.repeatedProgram g image pre b hb hcap j ∧
          ch.map = (RegisteredScanReturned.repeatedChannel g image pre b hb hcap j).map ∧
          stateDenote W' ws V (initial j) = prog) ∧
        (observedWellFormed prog ∧
          (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
            tr.queries = 0 ∧
            tr.gates ≤ j * (primitiveWordGateBound imageT preT probT ratioT p k b + R + 3 * m) ∧
            tr.measurements ≤ j * R) ∧
          L ≤ primitiveCleanupWidthBound imageT preT probT ratioT p k b ∧
          W'.length ≤ primitiveWordGateBound imageT preT probT ratioT p k b ∧
          B_loop ≤ primitiveDriverBudgetBitsBound imageT preT probT ratioT p k b j ∧
          B_emit ≤ primitiveInitialEmitBudgetBound imageT preT probT ratioT p k b j) ∧
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs,
          FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
          ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_raw * k₀ * B_loop ^ 3) (C_raw * k₀ * B_loop ^ 3) ∧
          ExternalTranscriptRuns MG MM C_raw W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          RegisteredScanControllerStorage.Shape W' ws V j stFinal ∧
          eventStateDenote W' ws V ev₀ st₀ = prog ∧
          DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal) ∧
          k₀ + totalSteps + stateBudget W' ws V stFinal ≤ stateBudget W' ws V (initial j) ∧
          k₀ + totalSteps ≤ j * (W'.length + V.length + 4 * ws.length + 4) + 2 ∧
          k₀ + totalSteps ≤
            j * (primitiveWordGateBound imageT preT probT ratioT p k b + 3 * m + 4 * R + 4) + 2 ∧
          ∃ executedRepeats : ℕ,
            executedRepeats + stateRepeatFuel stFinal = j ∧
            (evFinal = .finish →
              executedRepeats = j ∧
              stFinal = .finished ∧
              eventStateDenote W' ws V evFinal stFinal = .halt false ∧
              DenoteUnfolds prog fbs (.halt false))) ∧
        (IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε) :=
  registered_scan_master_transcript_completion

/-! ## 2. Concrete `DenoteUnfolds` Derivations on `ExternalStep` and `ExternalTranscript` -/

abbrev sampleW : List FiniteGateCode := [.h 0]
abbrev wireZero : Fin 3 := ⟨0, by decide⟩
abbrev sampleWs : List (Fin 3) := [wireZero]
abbrev sampleV : List FiniteGateCode := [.x 1]

abbrev stateAfterFirstGate : State 3 :=
  .running [.word [], .erase sampleWs, .word sampleV, .repeat 0]

abbrev statePending : State 3 :=
  .pending wireZero [.erase [], .word sampleV, .repeat 0]

abbrev stateAfterResetGate : State 3 :=
  .running [.word [], .erase [], .word sampleV, .repeat 0]

abbrev stateAfterSwapGate : State 3 :=
  .running [.word [], .repeat 0]

theorem sample_initial_firstEvent :
    FirstEvent sampleW sampleWs sampleV [.repeat 1] 2
      (.gate (.h 0)) stateAfterFirstGate :=
  .silent rfl (.stop rfl (by simp))

theorem sample_step_gate_to_measure :
    ExternalStep sampleW sampleWs sampleV
      (.gate (.h 0)) stateAfterFirstGate none 2
      (.measure wireZero) statePending :=
  .gate (.h 0) [.word [], .erase sampleWs, .word sampleV, .repeat 0] 2
    (.measure wireZero) statePending
    (.silent rfl (.stop rfl (by simp)))

theorem sample_step_measure_zero_to_swap :
    ExternalStep sampleW sampleWs sampleV
      (.measure wireZero) statePending (some 0) 2
      (.gate (.x 1)) stateAfterSwapGate :=
  .measure wireZero [] [.word sampleV, .repeat 0] 0 2
    (.gate (.x 1)) stateAfterSwapGate
    (.silent rfl (.stop rfl (by simp)))

theorem sample_step_measure_one_to_reset :
    ExternalStep sampleW sampleWs sampleV
      (.measure wireZero) statePending (some 1) 1
      (.gate (.x 0)) stateAfterResetGate :=
  .measure wireZero [] [.word sampleV, .repeat 0] 1 1
    (.gate (.x 0)) stateAfterResetGate
    (.stop rfl (by simp))

theorem sample_step_reset_to_swap :
    ExternalStep sampleW sampleWs sampleV
      (.gate (.x 0)) stateAfterResetGate none 3
      (.gate (.x 1)) stateAfterSwapGate :=
  .gate (.x 0) [.word [], .erase [], .word sampleV, .repeat 0] 3
    (.gate (.x 1)) stateAfterSwapGate
    (.silent rfl (.silent rfl (.stop rfl (by simp))))

theorem sample_step_swap_to_finish :
    ExternalStep sampleW sampleWs sampleV
      (.gate (.x 1)) stateAfterSwapGate none 3
      .finish .finished :=
  .gate (.x 1) [.word [], .repeat 0] 3
    .finish .finished
    (.silent rfl (.silent rfl (.stop rfl (by simp))))

theorem sample_transcript_outcome_zero :
    ExternalTranscript sampleW sampleWs sampleV
      (.gate (.h 0)) stateAfterFirstGate
      [none, some 0, none] 7
      .finish .finished :=
  .cons sample_step_gate_to_measure
    (.cons sample_step_measure_zero_to_swap
      (.cons sample_step_swap_to_finish (.nil .finish .finished)))

theorem sample_transcript_outcome_one :
    ExternalTranscript sampleW sampleWs sampleV
      (.gate (.h 0)) stateAfterFirstGate
      [none, some 1, none, none] 9
      .finish .finished :=
  .cons sample_step_gate_to_measure
    (.cons sample_step_measure_one_to_reset
      (.cons sample_step_reset_to_swap
        (.cons sample_step_swap_to_finish (.nil .finish .finished))))

example :
    DenoteUnfolds
      (eventStateDenote sampleW sampleWs sampleV (.gate (.h 0)) stateAfterFirstGate)
      [none]
      (eventStateDenote sampleW sampleWs sampleV (.measure wireZero) statePending) ∧
    DenoteUnfolds
      (stateDenote sampleW sampleWs sampleV (initial 1))
      [none, some 0, none]
      (.halt false) ∧
    DenoteUnfolds
      (stateDenote sampleW sampleWs sampleV (initial 1))
      [none, some 1, none, none]
      (.halt false) := by
  refine ⟨sample_step_gate_to_measure.denoteUnfolds, ?_, ?_⟩
  · exact (sample_transcript_outcome_zero.denoteUnfolds_from_initial
      sampleW sampleWs sampleV 1 sample_initial_firstEvent).2 rfl
  · exact (sample_transcript_outcome_one.denoteUnfolds_from_initial
      sampleW sampleWs sampleV 1 sample_initial_firstEvent).2 rfl

/-! ## 3. Axiom Checks -/

#print axioms DenoteUnfolds
#print axioms DenoteUnfolds.trans
#print axioms ExternalStep.denoteUnfolds
#print axioms ExternalTranscript.denoteUnfolds
#print axioms ExternalTranscript.denoteUnfolds_finish
#print axioms ExternalTranscript.denoteUnfolds_from_initial
#print axioms registered_scan_master_transcript_completion

end QuantumAlgorithmResearchTests.CouplingCPTranscriptCompletionRegression
