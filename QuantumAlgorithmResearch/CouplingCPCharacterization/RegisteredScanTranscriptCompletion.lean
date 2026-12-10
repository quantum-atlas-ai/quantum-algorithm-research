import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanTranscriptSemantics
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPrimitiveTableBudget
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

/-!
# Multi-event denotational unfolding and master primitive-table-bounded transcript completion

This module completes the operational-to-denotational bridge for multi-event external
controller transcripts and unites it with explicit primitive-table complexity bounds and
`j`-step density-matrix convergence:

1. **Inductive Multi-Step Denotational Unfolding (`DenoteUnfolds`)**:
   - `DenoteUnfolds C₁ fbs C₂` inductively witnesses that the `ObservedCircuit (Reg N)`
     tree `C₁` unfolds along the external feedback transcript `fbs : List (Option (Fin 2))`
     into the subtree `C₂` by peeling off gate prefixes `labelPrepend gs` on `none` steps
     and selecting measurement branches `k o = labelPrepend gs C'` on `some o` steps.
   - `DenoteUnfolds.trans`, `ExternalStep.denoteUnfolds`, `ExternalTranscript.denoteUnfolds`,
     `ExternalTranscript.denoteUnfolds_finish`, and `ExternalTranscript.denoteUnfolds_from_initial`
     prove that every multi-event `ExternalTranscript` from `FirstEvent W ws V [.repeat j] k₀ ev₀ st₀`
     is an exact multi-step `DenoteUnfolds` derivation from `stateDenote W ws V (initial j)`
     to `eventStateDenote W ws V evFinal stFinal` (and to `.halt false` when `evFinal = .finish`).
2. **Master Primitive-Table-Bounded Transcript & Convergence Theorem
   (`registered_scan_master_transcript_completion`)**:
   - Unites `table_lowered_transcript_raw_machines_and_channel_endpoint`,
     `ExternalTranscript.denoteUnfolds_from_initial`, and
     `original_density_precision_primitive_tables` into a single end-to-end theorem
     simultaneously establishing table-lowered program/channel compilation, closed-form
     primitive-table bounds on wire width, gate count, measurement count, driver bit
     budget,initial-emitter bit budget, and cumulative controller micro-steps,
     multi-event `DenoteUnfolds` circuit unfolding, uniform raw TM0 realizability
     (`Runs ML ...` and `ExternalTranscriptRuns MG MM C_raw ...`), repeat-fuel
     conservation (`executedRepeats + stateRepeatFuel stFinal = j`), and `ε`
     trace-distance convergence to `sourceTarget π` on every encoded density matrix `ρ`.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanTranscriptCompletion
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix GrandDAGScan FixedAngle GrandObserved
open Turing
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open RegisteredScanMass RegisteredScanCleanupLayout
open RegisteredScanController RegisteredScanFiniteSourcePlan RegisteredScanExternalEventStep
open RegisteredScanExternalTranscript RegisteredScan
open RegisteredScanPrimitiveTableBudget
open RegisteredScanDriverLoopTrace (FirstEvent)
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## 1. Inductive Multi-Step Denotational Unfolding `DenoteUnfolds` -/

/-- Multi-step operational unfolding of an `ObservedCircuit (Reg N)` tree along an
external feedback transcript `fbs : List (Option (Fin 2))`:
- `refl`: zero external steps leave the circuit tree `C` unchanged (`fbs = []`).
- `step_gate`: a gate transition (`fb = none`) peels off a gate prefix `labelPrepend gs`
  from `C₁ = labelPrepend gs C₂` and continues unfolding `C₂` along `fbs`.
- `step_measure`: a wire-measurement transition (`fb = some o`) at
  `C₁ = .measure 2 (labelReadWire w) k` selects outcome branch `k o = labelPrepend gs C₂`
  and continues unfolding `C₂` along `fbs`. -/
inductive DenoteUnfolds {N : ℕ} :
    ObservedCircuit (Reg N) → List (Option (Fin 2)) → ObservedCircuit (Reg N) → Prop where
  | refl (C : ObservedCircuit (Reg N)) :
      DenoteUnfolds C [] C
  | step_gate {C₁ C₂ C₃ : ObservedCircuit (Reg N)}
      (gs : List FiniteGateCode) {fbs : List (Option (Fin 2))} :
      C₁ = labelPrepend gs C₂ →
      DenoteUnfolds C₂ fbs C₃ →
      DenoteUnfolds C₁ (none :: fbs) C₃
  | step_measure (w : Fin N) (k : Fin 2 → ObservedCircuit (Reg N)) (o : Fin 2)
      {C₁ C₂ C₃ : ObservedCircuit (Reg N)}
      (gs : List FiniteGateCode) {fbs : List (Option (Fin 2))} :
      C₁ = .measure 2 (labelReadWire w) k →
      k o = labelPrepend gs C₂ →
      DenoteUnfolds C₂ fbs C₃ →
      DenoteUnfolds C₁ (some o :: fbs) C₃

/-- Transitivity of `DenoteUnfolds` across concatenated feedback lists `fbs₁ ++ fbs₂`. -/
theorem DenoteUnfolds.trans {N : ℕ} {C₁ C₂ C₃ : ObservedCircuit (Reg N)}
    {fbs₁ fbs₂ : List (Option (Fin 2))}
    (h₁ : DenoteUnfolds C₁ fbs₁ C₂) (h₂ : DenoteUnfolds C₂ fbs₂ C₃) :
    DenoteUnfolds C₁ (fbs₁ ++ fbs₂) C₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step_gate gs hpre _ ih => exact .step_gate gs hpre (ih h₂)
  | step_measure w k o gs hmeas hbranch _ ih =>
    exact .step_measure w k o gs hmeas hbranch (ih h₂)

/-- Every single `ExternalStep` induces a 1-step `DenoteUnfolds` derivation along `[fb]`
from `eventStateDenote W ws V ev₁ st₁` to `eventStateDenote W ws V ev₂ st₂`. -/
theorem _root_.QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalTranscript.ExternalStep.denoteUnfolds
    {N : ℕ} {W : List FiniteGateCode} {ws : List (Fin N)} {V : List FiniteGateCode}
    {ev₁ ev₂ : Event N} {st₁ st₂ : State N} {fb : Option (Fin 2)} {k : ℕ}
    (hstep : ExternalStep W ws V ev₁ st₁ fb k ev₂ st₂) :
    DenoteUnfolds (eventStateDenote W ws V ev₁ st₁) [fb]
      (eventStateDenote W ws V ev₂ st₂) := by
  cases fb with
  | none =>
    obtain ⟨g, _, _, hpre⟩ := hstep.denote_unfold
    exact .step_gate [g] hpre (.refl _)
  | some o =>
    obtain ⟨w, rest, ts, _, _, hmeas, hbranch⟩ := hstep.denote_unfold
    exact .step_measure w _ o [] hmeas hbranch (.refl _)

/-- Every multi-event `ExternalTranscript` induces a multi-step `DenoteUnfolds`
derivation along `fbs` from `eventStateDenote W ws V ev₀ st₀` to
`eventStateDenote W ws V evFinal stFinal`. -/
theorem _root_.QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalTranscript.ExternalTranscript.denoteUnfolds
    {N : ℕ} {W : List FiniteGateCode} {ws : List (Fin N)} {V : List FiniteGateCode}
    {ev₀ evFinal : Event N} {st₀ stFinal : State N}
    {fbs : List (Option (Fin 2))} {totalSteps : ℕ}
    (htr : ExternalTranscript W ws V ev₀ st₀ fbs totalSteps evFinal stFinal) :
    DenoteUnfolds (eventStateDenote W ws V ev₀ st₀) fbs
      (eventStateDenote W ws V evFinal stFinal) := by
  induction htr with
  | nil ev st => exact .refl _
  | cons hstep _ ih => exact hstep.denoteUnfolds.trans ih

/-- Along any `ExternalTranscript` starting from an initial `FirstEvent`, if
`evFinal = .finish`, then `eventStateDenote W ws V ev₀ st₀` unfolds via `DenoteUnfolds`
along `fbs` to `.halt false`. -/
theorem _root_.QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalTranscript.ExternalTranscript.denoteUnfolds_finish
    {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode)
    {ts₀ : List (Task N)} {k₀ totalSteps : ℕ} {ev₀ evFinal : Event N}
    {st₀ stFinal : State N} {fbs : List (Option (Fin 2))}
    (h₀ : FirstEvent W ws V ts₀ k₀ ev₀ st₀)
    (htr : ExternalTranscript W ws V ev₀ st₀ fbs totalSteps evFinal stFinal)
    (hfin : evFinal = .finish) :
    DenoteUnfolds (eventStateDenote W ws V ev₀ st₀) fbs (.halt false) := by
  have h := htr.denoteUnfolds
  rw [(htr.finish_eventStateDenote W ws V h₀ hfin).2] at h
  exact h

/-- If `FirstEvent W ws V [.repeat j] k₀ ev₀ st₀` is followed by
`ExternalTranscript W ws V ev₀ st₀ fbs totalSteps evFinal stFinal`, then
`stateDenote W ws V (initial j)` (which is definitionally `denote W ws V [.repeat j]`)
unfolds via `DenoteUnfolds` along `fbs` to `eventStateDenote W ws V evFinal stFinal`,
and to `.halt false` when `evFinal = .finish`. -/
theorem _root_.QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalTranscript.ExternalTranscript.denoteUnfolds_from_initial
    {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode)
    (j : ℕ) {k₀ totalSteps : ℕ} {ev₀ evFinal : Event N}
    {st₀ stFinal : State N} {fbs : List (Option (Fin 2))}
    (h₀ : FirstEvent W ws V [.repeat j] k₀ ev₀ st₀)
    (htr : ExternalTranscript W ws V ev₀ st₀ fbs totalSteps evFinal stFinal) :
    DenoteUnfolds (stateDenote W ws V (initial j)) fbs
      (eventStateDenote W ws V evFinal stFinal) ∧
    (evFinal = .finish →
      DenoteUnfolds (stateDenote W ws V (initial j)) fbs (.halt false)) := by
  have hinit := firstEvent_initial_denote_eq W ws V j k₀ ev₀ st₀ h₀
  refine ⟨?_, ?_⟩
  · rw [hinit]
    exact htr.denoteUnfolds
  · intro hfin
    rw [hinit]
    exact htr.denoteUnfolds_finish W ws V h₀ hfin

/-! ## 2. Master Primitive-Table-Bounded Transcript & Convergence Theorem -/

/-- Master end-to-end synthesis uniting:
1. Explicit `TableBlock.toData` compilation (`partialCleanupWordFromTables`,
   `repeatedProgramFromTables`, `repeatedChannelFromTables`),
2. Closed-form primitive-table bounds on physical wire width (`primitiveCleanupWidthBound`),
   single-step gate count (`primitiveWordGateBound`), `j`-step trace gate/measurement/query
   counts, classical driver-loop bit budget (`primitiveDriverBudgetBitsBound`), and
   initial-emitter bit budget (`primitiveInitialEmitBudgetBound`),
3. Multi-event operational unfolding `DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal)`
   (and `DenoteUnfolds prog fbs (.halt false)` when `evFinal = .finish`),
4. Uniform raw TM0 realizability `(ML, MG, MM, C_raw)` (`Runs ML ...` and
   `ExternalTranscriptRuns MG MM C_raw ...`), `Shape`, cumulative micro-step budget bound
   `k₀ + totalSteps ≤ j * (primitiveWordGateBound ... + 3 * m + 4 * R + 4) + 2`, and
   exact repeat-fuel conservation `executedRepeats + stateRepeatFuel stFinal = j`,
5. End-to-end `ε` trace-distance convergence of `repeatedChannelFromTables` to
   `sourceTarget π` on every encoded density matrix `ρ`. -/
theorem registered_scan_master_transcript_completion :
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
        -- (1) Exact table-lowered compilation identities
        (W' = RegisteredScanPartialCleanup.word g image pre b hb hcap ∧
          prog = RegisteredScanReturned.repeatedProgram g image pre b hb hcap j ∧
          ch.map = (RegisteredScanReturned.repeatedChannel g image pre b hb hcap j).map ∧
          stateDenote W' ws V (initial j) = prog) ∧
        -- (2) Closed-form primitive-table width, gate, measurement, query, and bit-budget bounds
        (observedWellFormed prog ∧
          (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
            tr.queries = 0 ∧
            tr.gates ≤ j * (primitiveWordGateBound imageT preT probT ratioT p k b + R + 3 * m) ∧
            tr.measurements ≤ j * R) ∧
          L ≤ primitiveCleanupWidthBound imageT preT probT ratioT p k b ∧
          W'.length ≤ primitiveWordGateBound imageT preT probT ratioT p k b ∧
          B_loop ≤ primitiveDriverBudgetBitsBound imageT preT probT ratioT p k b j ∧
          B_emit ≤ primitiveInitialEmitBudgetBound imageT preT probT ratioT p k b j) ∧
        -- (3) & (4) Multi-event DenoteUnfolds, raw TM0 realizability, budget & repeat-fuel conservation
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
        -- (5) End-to-end trace-distance convergence to stationary target
        (IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε) := by
  obtain ⟨qL, ML, qG, MG, qM, MM, C_raw, hC_raw, hRaw⟩ := ExternalTranscript.raw_machines
  refine ⟨qL, ML, qG, MG, qM, MM, C_raw, hC_raw, ?_⟩
  intro m B R J p n κ S G π P imageT image preT pre hMatch probT prob ratioT ratio
    k hB hcap himage hpre hprob hratio hp hd C ep er hC0 hep her hC hpe hre
    b hb hb2 j hj ε hε hε1 hrot hepb herb hround ρ hρ c u hc hmass hsurv hmix
  dsimp only
  let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
  let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
  let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio
  let ws := GrandObserved.seedWires e
  let V := GrandReturned.swapWord e
  let prog := repeatedProgramFromTables κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio j
  let ch := repeatedChannelFromTables κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio j
  have hW' : W' = RegisteredScanPartialCleanup.word g image pre b hb hcap :=
    partialCleanupWordFromTables_eq κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
  have hprog_eq : prog = RegisteredScanReturned.repeatedProgram g image pre b hb hcap j :=
    repeatedProgramFromTables_eq κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio j
  have hch_eq : ch.map = (RegisteredScanReturned.repeatedChannel g image pre b hb hcap j).map :=
    repeatedChannelFromTables_map κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio j
  have hstate_init : stateDenote W' ws V (initial j) = prog :=
    stateDenote_initial_fromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio j
  have hprim := original_density_precision_primitive_tables G π P
    imageT image preT pre hMatch probT prob ratioT ratio k hB hcap
    himage hpre hprob hratio hp hd C ep er hC0 hep her hC hpe hre
    b hb hb2 j hj ε hε hε1 hrot hepb herb hround ρ hρ c u hc hmass hsurv hmix
  dsimp only at hprim
  obtain ⟨hY_dens, hY_err, hprog_wf, hprog_traces,
    hL_bound, hW_bound, hBloop_bound, hBemit_bound⟩ := hprim
  have hprog_wf' : observedWellFormed prog := by
    rw [hprog_eq]; exact hprog_wf
  have hprog_traces' :
      ∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
        tr.queries = 0 ∧
        tr.gates ≤ j * (primitiveWordGateBound imageT preT probT ratioT p k b + R + 3 * m) ∧
        tr.measurements ≤ j * R := by
    rw [hprog_eq]; exact hprog_traces
  have hY_dens' :
      IsDensityOperator (ch.map (RegisteredScanObserved.inputFrame g image pre b hb n * ρ *
        (RegisteredScanObserved.inputFrame g image pre b hb n).conjTranspose)) := by
    rw [hch_eq]; exact hY_dens
  have hY_err' :
      Matrix.traceNorm
        (ch.map (RegisteredScanObserved.inputFrame g image pre b hb n * ρ *
          (RegisteredScanObserved.inputFrame g image pre b hb n).conjTranspose) -
          RegisteredScanObserved.inputFrame g image pre b hb n * sourceTarget π *
            (RegisteredScanObserved.inputFrame g image pre b hb n).conjTranspose) / 2 ≤ ε := by
    rw [hch_eq]; exact hY_err
  refine ⟨⟨hW', hprog_eq, hch_eq, hstate_init⟩,
    ⟨hprog_wf', hprog_traces', hL_bound, hW_bound, hBloop_bound, hBemit_bound⟩,
    ?_, ⟨hY_dens', hY_err'⟩⟩
  intro k₀ totalSteps ev₀ evFinal st₀ stFinal fbs h₀ htr
  obtain ⟨hrun₀, htrRuns, hshape, hbud, hstepBound, execRep, hfuel, hfinRep⟩ :=
    hRaw W' ws V j h₀ htr
  have hev₀ : eventStateDenote W' ws V ev₀ st₀ = prog := by
    rw [← firstEvent_initial_denote_eq W' ws V j k₀ ev₀ st₀ h₀, hstate_init]
  have hunfold : DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal) := by
    rw [← hev₀]
    exact htr.denoteUnfolds
  have hV_len : V.length = 3 * m := GrandReturned.swapWord_length e
  have hws_len : ws.length = R := by simp [ws, GrandObserved.seedWires]
  have hprimStepBound :
      k₀ + totalSteps ≤
        j * (primitiveWordGateBound imageT preT probT ratioT p k b + 3 * m + 4 * R + 4) + 2 := by
    have hinner :
        W'.length + V.length + 4 * ws.length + 4 ≤
          primitiveWordGateBound imageT preT probT ratioT p k b + 3 * m + 4 * R + 4 := by
      rw [hV_len, hws_len]
      exact Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.add_le_add_right hW_bound (3 * m)) (4 * R)) 4
    exact hstepBound.trans (Nat.add_le_add_right (Nat.mul_le_mul_left j hinner) 2)
  refine ⟨hrun₀, htrRuns, hshape, hev₀, hunfold, hbud, hstepBound, hprimStepBound,
    execRep, hfuel, ?_⟩
  intro hfin
  obtain ⟨hstFin, hdenFin⟩ := htr.finish_eventStateDenote W' ws V h₀ hfin
  have hunfoldFin : DenoteUnfolds prog fbs (.halt false) := by
    rw [← hdenFin]
    exact hunfold
  exact ⟨hfinRep hfin, hstFin, hdenFin, hunfoldFin⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanTranscriptCompletion

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanTranscriptCompletion
  (DenoteUnfolds registered_scan_master_transcript_completion)
end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanTranscriptCompletion
  (DenoteUnfolds registered_scan_master_transcript_completion)
end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanTranscriptCompletion
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanTranscriptCompletion
  (DenoteUnfolds registered_scan_master_transcript_completion)
end QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanTranscriptCompletion

namespace QuantumAlgorithmResearch.CouplingCPCharacterization
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanTranscriptCompletion
  (DenoteUnfolds registered_scan_master_transcript_completion)
end QuantumAlgorithmResearch.CouplingCPCharacterization
