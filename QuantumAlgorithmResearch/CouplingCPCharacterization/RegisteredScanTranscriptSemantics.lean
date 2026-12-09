import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanExternalTranscript
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanTableEndpoint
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

/-!
# External transcript denotational semantics and end-to-end quantum/TM0 driver bridge

This module establishes the exact denotational semantics of external-event-to-external-event
controller transitions (`FirstEvent`, `ExternalStep`, and `ExternalTranscript`) as step-by-step
unfoldings of the observed quantum circuit tree `ObservedCircuit (Reg N)`, and unites this
semantics with table-lowered finite-data compilation (`partialCleanupWordFromTables`),
repeat-fuel conservation, micro-step budget bounds, uniform raw TM0 driver realization,
and `j`-step quantum channel trace-distance accuracy:

1. **`eventStateDenote` and `FirstEvent` Denotational Semantics**:
   - `eventStateDenote W ws V ev st` assigns to any external event-state pair `(ev, st)`
     its remaining `ObservedCircuit (Reg N)` tree (`labelPrepend [g] (stateDenote W ws V st)`
     when `ev = .gate g`, and `stateDenote W ws V st` otherwise).
   - `advance_running_denote`, `firstEvent_denote_eq`, and `firstEvent_initial_denote_eq`
     prove that every silent-loop `FirstEvent W ws V ts k ev st` preserves `denote W ws V ts`
     identically: `denote W ws V ts = eventStateDenote W ws V ev st`.
2. **Stepwise `ExternalStep` Denotational Unfolding**:
   - `ExternalStep.denote_unfold` proves that every `ExternalStep` unfolds the current
     external circuit node `eventStateDenote W ws V ev₁ st₁` into the next external circuit
     node `eventStateDenote W ws V ev₂ st₂` (peeling off `labelPrepend [g]` on a `.gate g`
     step with `fb = none`, or selecting and unfolding outcome branch `o` of `.measure 2`
     on a `.measure w` step with `fb = some o`).
   - `firstEvent_finish_denote_eq` and `ExternalTranscript.finish_eventStateDenote`
     characterize terminal `.finish` events as `.halt false`.
3. **Master Table-Lowered Transcript + Quantum Channel Endpoints**:
   - `table_lowered_transcript_and_channel_endpoint` and
     `table_lowered_transcript_raw_machines_and_channel_endpoint` unite explicit
     `TableBlock.toData` compilation (`partialCleanupWordFromTables`), initial & multi-event
     `ExternalTranscript` denotational semantics, repeat-fuel conservation
     (`executedRepeats + stateRepeatFuel stFinal = j`), cumulative micro-step budget bounds,
     uniform raw TM0 realizability (`ExternalTranscriptRuns`), and `j`-step quantum channel
     trace-distance convergence (`RegisteredScanReturned.original_raw_reference`).
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix GrandDAGScan FixedAngle GrandObserved
open Turing
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open RegisteredScanMass RegisteredScanCleanupLayout
open RegisteredScanController RegisteredScanFiniteSourcePlan RegisteredScanExternalEventStep
open RegisteredScanExternalTranscript
open RegisteredScanDriverLoopTrace (FirstEvent)
open scoped BigOperators Classical Matrix.Norms.L2Operator Kronecker

/-! ## 1. `eventStateDenote` and `FirstEvent` Denotational Semantics -/

/-- Circuit denotation of a pair `(ev, st)` emitted by `advance` or `FirstEvent`. -/
noncomputable def eventStateDenote {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (ev : Event N) (st : State N) : ObservedCircuit (Reg N) :=
  match ev with
  | .gate g => labelPrepend [g] (stateDenote W ws V st)
  | _ => stateDenote W ws V st

@[simp] theorem eventStateDenote_gate {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (g : FiniteGateCode) (st : State N) :
    eventStateDenote W ws V (.gate g) st = labelPrepend [g] (stateDenote W ws V st) := rfl

@[simp] theorem eventStateDenote_silent {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (st : State N) :
    eventStateDenote W ws V .silent st = stateDenote W ws V st := rfl

@[simp] theorem eventStateDenote_measure {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (w : Fin N) (st : State N) :
    eventStateDenote W ws V (.measure w) st = stateDenote W ws V st := rfl

@[simp] theorem eventStateDenote_finish {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (st : State N) :
    eventStateDenote W ws V .finish st = stateDenote W ws V st := rfl

@[simp] theorem eventStateDenote_finish_finished {N : ℕ} (W : List FiniteGateCode)
    (ws : List (Fin N)) (V : List FiniteGateCode) :
    eventStateDenote W ws V .finish .finished = .halt false := rfl

/-- For any `t : Tick N`, the event-state denotation of `tickResult t` agrees
definitionally with `tickDenote W ws V t`. -/
theorem tickResult_eventStateDenote {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (t : Tick N) :
    eventStateDenote W ws V (tickResult t).1 (tickResult t).2 = tickDenote W ws V t := by
  cases t <;> rfl

/-- A single `advance W ws V (.running ts) none = .ok (ev, st)` transition
preserves semantics: `eventStateDenote W ws V ev st = denote W ws V ts`. -/
theorem advance_running_denote {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (ts : List (Task N)) (ev : Event N) (st : State N)
    (h : advance W ws V (.running ts) none = .ok (ev, st)) :
    eventStateDenote W ws V ev st = denote W ws V ts := by
  simp only [advance, Except.ok.injEq] at h
  have h1 : (tickResult (tick W ws V ts)).1 = ev := congrArg Prod.fst h
  have h2 : (tickResult (tick W ws V ts)).2 = st := congrArg Prod.snd h
  rw [← h1, ← h2, tickResult_eventStateDenote, tick_correct]

/-- Every `FirstEvent W ws V ts k ev st` is an exact semantics-preserving unfolding
of `denote W ws V ts` to the first external circuit node `eventStateDenote W ws V ev st`. -/
theorem firstEvent_denote_eq {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) {ts : List (Task N)} {k : ℕ} {ev : Event N} {st : State N}
    (hfe : FirstEvent W ws V ts k ev st) :
    denote W ws V ts = eventStateDenote W ws V ev st := by
  induction hfe with
  | stop hstep _ =>
    exact (advance_running_denote W ws V _ _ _ hstep).symm
  | silent hstep _ ih =>
    exact (advance_running_denote W ws V _ _ _ hstep).symm.trans ih

/-- Initial `FirstEvent` from `initial j = .running [.repeat j]` unfolds
`stateDenote W ws V (initial j)` into `eventStateDenote W ws V ev₀ st₀`. -/
theorem firstEvent_initial_denote_eq {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j k₀ : ℕ) (ev₀ : Event N) (st₀ : State N)
    (hinit : FirstEvent W ws V [.repeat j] k₀ ev₀ st₀) :
    stateDenote W ws V (initial j) = eventStateDenote W ws V ev₀ st₀ :=
  firstEvent_denote_eq W ws V hinit

/-- Whenever `FirstEvent W ws V ts k .finish st` holds, `st = .finished` and both
`eventStateDenote W ws V .finish st` and `denote W ws V ts` equal `.halt false`. -/
theorem firstEvent_finish_denote_eq {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) {ts : List (Task N)} {k : ℕ} {st : State N}
    (hfe : FirstEvent W ws V ts k .finish st) :
    eventStateDenote W ws V .finish st = .halt false ∧
    denote W ws V ts = .halt false := by
  have hst : st = .finished := firstEvent_finish_state hfe
  subst hst
  exact ⟨rfl, firstEvent_denote_eq W ws V hfe⟩

/-! ## 2. Stepwise `ExternalStep` Denotational Unfolding -/

/-- Every `ExternalStep` unfolds the current `eventStateDenote W ws V ev₁ st₁` into
the next external node `eventStateDenote W ws V ev₂ st₂`:
- for `.gate g` (`fb = none`), `eventStateDenote W ws V (.gate g) st₁ = labelPrepend [g] (eventStateDenote W ws V ev₂ st₂)`;
- for `.measure w` (`fb = some o`), `denote W ws V (supply w o (.erase rest :: ts)) = eventStateDenote W ws V ev₂ st₂`,
  which is the `o`-th measurement branch of `eventStateDenote W ws V (.measure w) st₁`. -/
theorem _root_.QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalTranscript.ExternalStep.denote_unfold
    {N : ℕ} {W : List FiniteGateCode}
    {ws : List (Fin N)} {V : List FiniteGateCode}
    {ev₁ ev₂ : Event N} {st₁ st₂ : State N} {fb : Option (Fin 2)} {k : ℕ}
    (hstep : ExternalStep W ws V ev₁ st₁ fb k ev₂ st₂) :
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
          eventStateDenote W ws V ev₂ st₂ := by
  cases hstep with
  | gate g ts k nextEvent nextState hf =>
    have hfe := firstEvent_denote_eq W ws V hf
    exact ⟨g, rfl, hfe, congrArg (labelPrepend [g]) hfe⟩
  | measure w rest ts o k nextEvent nextState hf =>
    have hfe := firstEvent_denote_eq W ws V hf
    exact ⟨w, rest, ts, rfl, rfl, rfl, hfe⟩

/-- Along any `ExternalTranscript` starting from an initial `FirstEvent`,
if the terminal event is `.finish`, then `stFinal = .finished` and
`eventStateDenote W ws V evFinal stFinal = .halt false`. -/
theorem _root_.QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalTranscript.ExternalTranscript.finish_eventStateDenote
    {N : ℕ} (W : List FiniteGateCode)
    (ws : List (Fin N)) (V : List FiniteGateCode)
    {ts₀ : List (Task N)} {k₀ totalSteps : ℕ} {ev₀ evFinal : Event N}
    {st₀ stFinal : State N} {fbs : List (Option (Fin 2))}
    (h₀ : FirstEvent W ws V ts₀ k₀ ev₀ st₀)
    (htr : ExternalTranscript W ws V ev₀ st₀ fbs totalSteps evFinal stFinal)
    (hfin : evFinal = .finish) :
    stFinal = .finished ∧
    eventStateDenote W ws V evFinal stFinal = .halt false := by
  have hst : stFinal = .finished :=
    htr.finish_state (fun h0 => by subst h0; exact firstEvent_finish_state h₀) hfin
  subst hfin hst
  exact ⟨rfl, rfl⟩

/-! ## 3. Master Table-Lowered Transcript + Quantum Channel Endpoints -/

/-- End-to-end synthesis uniting table-lowered finite-data compilation
(`partialCleanupWordFromTables`), initial & multi-event `ExternalTranscript` semantics,
repeat-fuel conservation, micro-step budget bounds, and `j`-step quantum channel
trace-distance accuracy (`RegisteredScanReturned.original_raw_reference`). -/
theorem table_lowered_transcript_and_channel_endpoint
    {n m B R J p κ : ℕ} {S : CouplingSource (Fin n)}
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
        Matrix.traceNorm X := by
  dsimp only
  let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
  let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
  let W' := RegisteredScanFiniteSourcePlan.partialCleanupWordFromTables
    κ imageT image preT pre probT prob ratioT ratio k hB hcap b hb himage hpre hprob hratio
  let ws := GrandObserved.seedWires e
  let V := GrandReturned.swapWord e
  have hW' : W' = RegisteredScanPartialCleanup.word g image pre b hb hcap :=
    partialCleanupWordFromTables_eq κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
  have hinitDenote :
      stateDenote W' ws V (initial j) =
        RegisteredScanReturned.repeatedProgram g image pre b hb hcap j := by
    change stateDenote W' ws V (initial j) = _
    rw [hW']
    exact RegisteredScanController.initial_actual g image pre b hb hcap j
  refine ⟨hW', hinitDenote, ?_, ?_⟩
  · intro k₀ totalSteps ev₀ evFinal st₀ stFinal fbs h₀ htr
    have hev₀ :
        eventStateDenote W' ws V ev₀ st₀ =
          RegisteredScanReturned.repeatedProgram g image pre b hb hcap j := by
      rw [← firstEvent_initial_denote_eq W' ws V j k₀ ev₀ st₀ h₀, hinitDenote]
    obtain ⟨_, _, hbound, _⟩ := htr.execution_from_initial W' ws V j h₀
    obtain ⟨execRep, hfuel, hfinRep⟩ :=
      htr.repeatFuel_conservation_from_initial W' ws V j h₀
    refine ⟨hev₀, hbound, execRep, hfuel, ?_⟩
    intro hfin
    exact ⟨hfinRep hfin, (htr.finish_eventStateDenote W' ws V h₀ hfin).2⟩
  · exact RegisteredScanReturned.original_raw_reference G P image pre prob ratio k hB hcap
      π hMatch hp hd C ep er hC0 hep her hC hpe hre hsmall b hb hb2 j q X

/-- Master end-to-end theorem uniting fixed finite raw TM0 driver machines
`(ML, MG, MM)` with `table_lowered_transcript_and_channel_endpoint`: every
`ExternalTranscript` on the table-lowered source program `W'` is realized
step-by-step via `ExternalTranscriptRuns` within `C_tm * k * (budgetBits W' ws V j) ^ 3`
time and space per segment while preserving exact `ObservedCircuit` denotation,
repeat-fuel conservation, and `j`-step quantum channel trace-distance accuracy. -/
theorem table_lowered_transcript_raw_machines_and_channel_endpoint :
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
            Matrix.traceNorm X := by
  obtain ⟨qL, ML, qG, MG, qM, MM, C_tm, hC_tm, hRaw⟩ := ExternalTranscript.raw_machines
  refine ⟨qL, ML, qG, MG, qM, MM, C_tm, hC_tm, ?_⟩
  intro n m B R J p κ S G π P imageT image preT pre probT prob ratioT ratio
    k hB hcap himage hpre hprob hratio hMatch hp hd C ep er hC0 hep her hC hpe hre hsmall
    b hb hb2 j q X
  obtain ⟨hW', hinitDenote, htrSem, hq⟩ :=
    table_lowered_transcript_and_channel_endpoint G π P
      imageT image preT pre probT prob ratioT ratio k hB hcap
      himage hpre hprob hratio hMatch hp hd C ep er hC0 hep her hC hpe hre hsmall
      b hb hb2 j q X
  refine ⟨hW', hinitDenote, ?_, hq⟩
  intro k₀ totalSteps ev₀ evFinal st₀ stFinal fbs h₀ htr
  obtain ⟨hrun₀, htrRuns, _, _, _, _⟩ := hRaw _ _ _ j h₀ htr
  obtain ⟨hev₀, hbound, execRep, hfuel, hfin⟩ :=
    htrSem k₀ totalSteps ev₀ evFinal st₀ stFinal fbs h₀ htr
  exact ⟨hrun₀, htrRuns, hev₀, hbound, execRep, hfuel, hfin⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanTranscriptSemantics
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
  (eventStateDenote eventStateDenote_gate eventStateDenote_silent
   eventStateDenote_measure eventStateDenote_finish eventStateDenote_finish_finished
   tickResult_eventStateDenote advance_running_denote firstEvent_denote_eq
   firstEvent_initial_denote_eq firstEvent_finish_denote_eq
   table_lowered_transcript_and_channel_endpoint
   table_lowered_transcript_raw_machines_and_channel_endpoint)
end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanTranscriptSemantics

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanTranscriptSemantics
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
  (eventStateDenote eventStateDenote_gate eventStateDenote_silent
   eventStateDenote_measure eventStateDenote_finish eventStateDenote_finish_finished
   tickResult_eventStateDenote advance_running_denote firstEvent_denote_eq
   firstEvent_initial_denote_eq firstEvent_finish_denote_eq
   table_lowered_transcript_and_channel_endpoint
   table_lowered_transcript_raw_machines_and_channel_endpoint)
end QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanTranscriptSemantics
