import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanTranscriptSemantics
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedHermitianSpectrum
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedStage.CertifiedHermitianSpectrum
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Strict regression tests for `RegisteredScanTranscriptSemantics`:
literal type restatements, concrete example instantiations of `eventStateDenote`,
`firstEvent_denote_eq`, and `ExternalStep.denote_unfold`, and `#print axioms`
checks on all main declarations. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

namespace QuantumAlgorithmResearchTests.CouplingCPTranscriptSemanticsRegression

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
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDriverLoopTrace (FirstEvent)
open scoped BigOperators Classical Matrix.Norms.L2Operator Kronecker

/-! ## 1. Literal Type Restatements -/

example :
    @eventStateDenote =
      (fun {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
          (V : List FiniteGateCode) (ev : Event N) (st : State N) =>
        (eventStateDenote W ws V ev st : ObservedCircuit (Reg N))) := rfl

example :
    @advance_running_denote =
      (fun {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
          (V : List FiniteGateCode) (ts : List (Task N)) (ev : Event N) (st : State N)
          (h : advance W ws V (.running ts) none = .ok (ev, st)) =>
        (advance_running_denote W ws V ts ev st h :
          eventStateDenote W ws V ev st = denote W ws V ts)) := rfl

example :
    @firstEvent_denote_eq =
      (fun {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
          (V : List FiniteGateCode) {ts : List (Task N)} {k : ℕ}
          {ev : Event N} {st : State N}
          (hfe : FirstEvent W ws V ts k ev st) =>
        (firstEvent_denote_eq W ws V hfe :
          denote W ws V ts = eventStateDenote W ws V ev st)) := rfl

example :
    @firstEvent_initial_denote_eq =
      (fun {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
          (V : List FiniteGateCode) (j k₀ : ℕ) (ev₀ : Event N) (st₀ : State N)
          (hinit : FirstEvent W ws V [.repeat j] k₀ ev₀ st₀) =>
        (firstEvent_initial_denote_eq W ws V j k₀ ev₀ st₀ hinit :
          stateDenote W ws V (initial j) = eventStateDenote W ws V ev₀ st₀)) := rfl

example :
    @firstEvent_finish_denote_eq =
      (fun {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
          (V : List FiniteGateCode) {ts : List (Task N)} {k : ℕ} {st : State N}
          (hfe : FirstEvent W ws V ts k .finish st) =>
        (firstEvent_finish_denote_eq W ws V hfe :
          eventStateDenote W ws V .finish st = .halt false ∧
          denote W ws V ts = .halt false)) := rfl

example :
    @ExternalStep.denote_unfold =
      (fun {N : ℕ} {W : List FiniteGateCode} {ws : List (Fin N)}
          {V : List FiniteGateCode} {ev₁ ev₂ : Event N} {st₁ st₂ : State N}
          {fb : Option (Fin 2)} {k : ℕ}
          (hstep : ExternalStep W ws V ev₁ st₁ fb k ev₂ st₂) =>
        (hstep.denote_unfold :
          match fb with
          | none =>
            ∃ g : FiniteGateCode,
              ev₁ = .gate g ∧
              stateDenote W ws V st₁ = eventStateDenote W ws V ev₂ st₂ ∧
              eventStateDenote W ws V ev₁ st₁ =
                labelPrepend [g] (eventStateDenote W ws V ev₂ st₂)
          | some o =>
            ∃ (w : Fin N) (rest : List (Fin N)) (ts : List (Task N)),
              ev₁ = .measure w ∧
              st₁ = .pending w (.erase rest :: ts) ∧
              eventStateDenote W ws V ev₁ st₁ =
                .measure 2 (labelReadWire w)
                  (fun o' => denote W ws V (supply w o' (.erase rest :: ts))) ∧
              denote W ws V (supply w o (.erase rest :: ts)) =
                eventStateDenote W ws V ev₂ st₂)) := rfl

example :
    @ExternalTranscript.finish_eventStateDenote =
      (fun {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
          (V : List FiniteGateCode) {ts₀ : List (Task N)} {k₀ totalSteps : ℕ}
          {ev₀ evFinal : Event N} {st₀ stFinal : State N}
          {fbs : List (Option (Fin 2))}
          (h₀ : FirstEvent W ws V ts₀ k₀ ev₀ st₀)
          (htr : ExternalTranscript W ws V ev₀ st₀ fbs totalSteps evFinal stFinal)
          (hfin : evFinal = .finish) =>
        (htr.finish_eventStateDenote W ws V h₀ hfin :
          stFinal = .finished ∧
          eventStateDenote W ws V evFinal stFinal = .halt false)) := rfl

example {n m B R J p κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (π : StationaryLaw S)
    (P : WeightedGrandSlots G (2 ^ J))
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio)
    (hMatch : MatchesLookup G P.lookup image pre)
    (hp : ∀ r : Fin κ, 0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).probability r).2)
    (hd : ∀ x a : Fin n, 0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).ratio x a).2)
    (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hC : ∀ x a, π.prob x / π.prob a ≤ C)
    (hpe : ∀ r : Fin κ, |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).probabilityValue r - G.probability r| ≤ ep)
    (hre : ∀ x a : Fin n, |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).ratioValue x a - π.prob x / π.prob a| ≤ er)
    (hsmall : ((κ * 2 ^ J : ℕ) : ℝ) * (C * ep + er + ep * er + 1 / ((2 ^ k : ℕ) : ℝ)) < 1)
    (b : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b) (j q : ℕ)
    (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
    let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
    let W' := RegisteredScanFiniteSourcePlan.partialCleanupWordFromTables
      κ imageT image preT pre probT prob ratioT ratio k hB hcap b hb himage hpre hprob hratio
    let ws := GrandObserved.seedWires e
    let V := GrandReturned.swapWord e
    let I := RegisteredScanObserved.inputFrame g image pre b hb n ⊗ₖ (1 : Operator q)
    W' = RegisteredScanPartialCleanup.word g image pre b hb hcap ∧
    stateDenote W' ws V (initial j) =
      RegisteredScanReturned.repeatedProgram g image pre b hb hcap j ∧
    (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs,
      FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
      ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
      eventStateDenote W' ws V ev₀ st₀ =
        RegisteredScanReturned.repeatedProgram g image pre b hb hcap j ∧
      k₀ + totalSteps ≤ j * (W'.length + V.length + 4 * ws.length + 4) + 2 ∧
      ∃ executedRepeats : ℕ,
        executedRepeats + stateRepeatFuel stFinal = j ∧
        (evFinal = .finish →
          executedRepeats = j ∧
          eventStateDenote W' ws V evFinal stFinal = .halt false)) ∧
    Matrix.traceNorm
      (tensorLeft (RegisteredScanReturned.repeatedChannel g image pre b hb hcap j).map
          (I * X * I.conjTranspose) -
        I * ((fun Y => tensorLeft (weightedMap S π) Y)^[j]) X * I.conjTranspose) / 2 ≤
      (j : ℝ) * (12 * ((p + 1 : ℕ) : ℝ) / ((2 ^ b : ℕ) : ℝ) +
        Real.sqrt (2 * ((κ * 2 ^ J : ℕ) : ℝ) * (C * ep + er + ep * er + 1 / ((2 ^ k : ℕ) : ℝ)))) *
        Matrix.traceNorm X :=
  table_lowered_transcript_and_channel_endpoint G π P
    imageT image preT pre probT prob ratioT ratio k hB hcap
    himage hpre hprob hratio hMatch hp hd C ep er hC0 hep her hC hpe hre hsmall
    b hb hb2 j q X

example :
    ∃ (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C_tm : ℕ),
      0 < C_tm ∧
      ∀ {n m B R J p κ : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S κ) (π : StationaryLaw S)
        (P : WeightedGrandSlots G (2 ^ J))
        (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
        (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
        (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
        (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
        (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1)
        (himage : General.Matches (WireEnum.fin m) imageT image)
        (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
        (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
        (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio)
        (_hMatch : MatchesLookup G P.lookup image pre)
        (_hp : ∀ r : Fin κ, 0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).probability r).2)
        (_hd : ∀ x a : Fin n, 0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).ratio x a).2)
        (C ep er : ℝ) (_hC0 : 0 ≤ C) (_hep : 0 ≤ ep) (_her : 0 ≤ er)
        (_hC : ∀ x a, π.prob x / π.prob a ≤ C)
        (_hpe : ∀ r : Fin κ, |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).probabilityValue r - G.probability r| ≤ ep)
        (_hre : ∀ x a : Fin n, |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).ratioValue x a - π.prob x / π.prob a| ≤ er)
        (_hsmall : ((κ * 2 ^ J : ℕ) : ℝ) * (C * ep + er + ep * er + 1 / ((2 ^ k : ℕ) : ℝ)) < 1)
        (b : ℕ) (hb : 0 < b) (_hb2 : 2 ≤ b) (j q : ℕ)
        (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ),
        let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
        let W' := RegisteredScanFiniteSourcePlan.partialCleanupWordFromTables
          κ imageT image preT pre probT prob ratioT ratio k hB hcap b hb himage hpre hprob hratio
        let ws := GrandObserved.seedWires e
        let V := GrandReturned.swapWord e
        let B_loop := RegisteredScanDriverLoopStorage.budgetBits W' ws V j
        let I := RegisteredScanObserved.inputFrame g image pre b hb n ⊗ₖ (1 : Operator q)
        W' = RegisteredScanPartialCleanup.word g image pre b hb hcap ∧
        stateDenote W' ws V (initial j) =
          RegisteredScanReturned.repeatedProgram g image pre b hb hcap j ∧
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs,
          FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
          ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_tm * k₀ * B_loop ^ 3) (C_tm * k₀ * B_loop ^ 3) ∧
          ExternalTranscriptRuns MG MM C_tm W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          eventStateDenote W' ws V ev₀ st₀ =
            RegisteredScanReturned.repeatedProgram g image pre b hb hcap j ∧
          k₀ + totalSteps ≤ j * (W'.length + V.length + 4 * ws.length + 4) + 2 ∧
          ∃ executedRepeats : ℕ,
            executedRepeats + stateRepeatFuel stFinal = j ∧
            (evFinal = .finish →
              executedRepeats = j ∧
              eventStateDenote W' ws V evFinal stFinal = .halt false)) ∧
        Matrix.traceNorm
          (tensorLeft (RegisteredScanReturned.repeatedChannel g image pre b hb hcap j).map
              (I * X * I.conjTranspose) -
            I * ((fun Y => tensorLeft (weightedMap S π) Y)^[j]) X * I.conjTranspose) / 2 ≤
          (j : ℝ) * (12 * ((p + 1 : ℕ) : ℝ) / ((2 ^ b : ℕ) : ℝ) +
            Real.sqrt (2 * ((κ * 2 ^ J : ℕ) : ℝ) * (C * ep + er + ep * er + 1 / ((2 ^ k : ℕ) : ℝ)))) *
            Matrix.traceNorm X :=
  table_lowered_transcript_raw_machines_and_channel_endpoint

/-! ## 2. Concrete Example Instantiations -/

abbrev sampleW : List FiniteGateCode := [.h 0]
abbrev wireZero : Fin 3 := ⟨0, by decide⟩
abbrev sampleWs : List (Fin 3) := [wireZero]
abbrev sampleV : List FiniteGateCode := [.x 1]

abbrev stateAfterFirstGate : State 3 :=
  .running [.word [], .erase sampleWs, .word sampleV, .repeat 0]

abbrev statePending : State 3 :=
  .pending wireZero [.erase [], .word sampleV, .repeat 0]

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

example :
    stateDenote sampleW sampleWs sampleV (initial 1) =
      eventStateDenote sampleW sampleWs sampleV (.gate (.h 0)) stateAfterFirstGate ∧
    eventStateDenote sampleW sampleWs sampleV (.gate (.h 0)) stateAfterFirstGate =
      labelPrepend [.h 0]
        (eventStateDenote sampleW sampleWs sampleV (.measure wireZero) statePending) ∧
    denote sampleW sampleWs sampleV (supply wireZero 0 [.erase [], .word sampleV, .repeat 0]) =
      eventStateDenote sampleW sampleWs sampleV (.gate (.x 1)) stateAfterSwapGate ∧
    eventStateDenote sampleW sampleWs sampleV .finish .finished = .halt false := by
  have h0 := firstEvent_initial_denote_eq sampleW sampleWs sampleV 1 2
    (.gate (.h 0)) stateAfterFirstGate sample_initial_firstEvent
  obtain ⟨g, hg, _, hgateUnfold⟩ := sample_step_gate_to_measure.denote_unfold
  cases hg
  obtain ⟨w, rest, ts, hw, hst, _, hmeasUnfold⟩ :=
    sample_step_measure_zero_to_swap.denote_unfold
  cases hw
  cases hst
  have hfin :=
    (sample_transcript_outcome_zero.finish_eventStateDenote
      sampleW sampleWs sampleV sample_initial_firstEvent rfl).2
  exact ⟨h0, hgateUnfold, hmeasUnfold, hfin⟩

/-! ## 3. Axiom Checks -/

#print axioms eventStateDenote
#print axioms tickResult_eventStateDenote
#print axioms advance_running_denote
#print axioms firstEvent_denote_eq
#print axioms firstEvent_initial_denote_eq
#print axioms firstEvent_finish_denote_eq
#print axioms ExternalStep.denote_unfold
#print axioms ExternalTranscript.finish_eventStateDenote
#print axioms table_lowered_transcript_and_channel_endpoint
#print axioms table_lowered_transcript_raw_machines_and_channel_endpoint

end QuantumAlgorithmResearchTests.CouplingCPTranscriptSemanticsRegression
