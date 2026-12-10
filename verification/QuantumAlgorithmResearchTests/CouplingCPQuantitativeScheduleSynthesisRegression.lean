import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeScheduleSynthesis
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedHermitianSpectrum
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedStage.CertifiedHermitianSpectrum
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Strict regression tests for `RegisteredScanQuantitativeScheduleSynthesis`:
literal type restatements for `one_le_quantitativeMixingSteps_succ`,
`prefactor_mul_pow_quantitativeMixingSteps_succ_le_quarter_sq`,
`g2_height_zero_quantitative_schedule_synthesis`,
`g2_height_zero_concrete_identity_quantitative_schedule`,
`g2_positive_height_quantitative_schedule_synthesis`, and
`g2_full_rational_bank_and_quantitative_mixing_synthesis`, namespace re-export
identity checks, concrete finite-instance checks across all three G2 regimes,
and `#check` / `#print axioms` checks. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace QuantumAlgorithmResearchTests.CouplingCPQuantitativeScheduleSynthesisRegression

open Turing

open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix GrandDAGScan FixedAngle GrandObserved
open RegisteredScanMass RegisteredScanCleanupLayout
open RegisteredScanController RegisteredScanFiniteSourcePlan RegisteredScanExternalEventStep
open RegisteredScanExternalTranscript RegisteredScan
open RegisteredScanPrimitiveTableBudget
open RegisteredScanTranscriptSemantics RegisteredScanTranscriptCompletion
open GrandDAGTableHostBill GrandSingletonTableEndpoint DyadicPattern
open GrandDAGConcreteTableInstances
open RegisteredScanUnifiedG2 RegisteredScanQuantitativeSchedule
open RegisteredScanDriverLoopTrace (FirstEvent)
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## 1. Literal Type Restatements -/

example {γ : ℝ} (hγ0 : 0 ≤ γ)
    {N_ε : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ) (B_c K : ℕ) :
    1 ≤ quantitativeMixingSteps N_ε B_c (K + 1) :=
  one_le_quantitativeMixingSteps_succ hγ0 hN B_c K

example {γ c : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {N_ε B_c : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
    (hc0 : 0 ≤ c) (hcB : c ≤ (2 : ℝ) ^ B_c) (K : ℕ) :
    c * (1 - γ) ^ (quantitativeMixingSteps N_ε B_c (K + 1)) ≤
      ((1 / 2 : ℝ) ^ K) ^ 2 / 4 :=
  prefactor_mul_pow_quantitativeMixingSteps_succ_le_quarter_sq hγ0 hγ1 hN hc0 hcB K

example
    {n m L : ℕ} {S : CouplingSource (Fin n)}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre)
    (π : StationaryLaw S) (bg : Reg L)
    (N_ε B_c K : ℕ) :
    let t := quantitativeMixingSteps N_ε B_c K
    let W := GrandSingletonTableEndpoint.wordFromTables imageT image preT pre e himage hpre
    let Wt := GrandSingletonTableEndpoint.repeatedWordFromTables imageT image preT pre e himage hpre t
    let prog1 := GrandSingletonTableEndpoint.stepProgramFromTables imageT image preT pre e himage hpre
    let prog := GrandSingletonTableEndpoint.repeatedProgramFromTables imageT image preT pre e himage hpre t
    let chan := GrandSingletonTableEndpoint.repeatedChannelFromTables imageT image preT pre e himage hpre t
    (t = N_ε * (B_c + 2 * K) ∧
      W = GrandSingletonWord.word image pre e ∧
      prog1 = GrandSingletonWord.stepProgram image pre e ∧
      Wt = GrandSingletonWord.repeatedWord image pre e t ∧
      prog = GrandSingletonWord.repeatedProgram image pre e t ∧
      chan.map = (GrandSingletonWord.repeatedChannel image pre e t).map) ∧
    ((GrandDAGScan.blockTable (J := 0) imageT preT).nodes =
        imageT.nodes + preT.nodes + 3 * m + 5 ∧
      descriptorBitBound imageT ≤ tableBlockBitBill (m + 0) imageT.nodes m ∧
      descriptorBitBound preT ≤ tableBlockBitBill (m + 0 + 0) preT.nodes (m + 1) ∧
      descriptorBitBound (GrandDAGScan.copyTable preT) ≤
        tableBlockBitBill (m + 0 + 0) preT.nodes m ∧
      descriptorBitBound (GrandDAGScan.blockTable (J := 0) imageT preT) ≤
        tableBlockBitBill (m + 0) (scannerTableNodeBound imageT preT) (m + 0) ∧
      Data.descriptorBitBound (copyTableData image preT pre e hpre) ≤
        dataBitBill (m + 0 + 0) preT.nodes m L ∧
      Data.descriptorBitBound (clearTableData imageT image preT pre e himage hpre) ≤
        dataBitBill (m + 0) (scannerTableNodeBound imageT preT) (m + 0) L) ∧
    (finiteWordLegal L Wt = true ∧
      QueryCount (finiteCodeCircuit L Wt) = 0 ∧
      GateCount (finiteCodeCircuit L Wt) = t * W.length ∧
      Wt.length ≤ t * (30 * (imageT.nodes + 2 * preT.nodes + 3 * m + 5) + 5 * m) ∧
      (∀ a : Fin n,
        ApplyGate (finiteCodeWordMatrix L W)
          (Qatlib.Foundations.PureStateMath.Ket (GrandSingletonWord.inputBasis image pre e bg a)) =
          Qatlib.Foundations.PureStateMath.Ket (GrandSingletonWord.inputBasis image pre e bg
            ((GrandSingletonSource.imageEquiv G P).symm a))) ∧
      (∀ (q : ℕ) (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ),
        tensorLeft (labelQuantumMap prog)
          (GrandSingletonWord.embedReference image pre e bg X) =
          GrandSingletonWord.embedReference image pre e bg
            (((fun Y => tensorLeft (weightedMap S π) Y)^[t]) X))) ∧
    (∀ (ρ : Operator n), IsDensityOperator ρ →
      ∀ (c γ : ℝ), 0 ≤ c → c ≤ (2 : ℝ) ^ B_c → 0 ≤ γ → γ ≤ 1 →
        (1 : ℝ) ≤ (N_ε : ℝ) * γ →
        (∀ x : Fin n, 1 ≤ c * π.prob x) →
        (∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ) →
        let Y := chan.map (GrandSingletonWord.embed image pre e bg ρ)
        Real.sqrt c * Real.sqrt ((1 - γ) ^ t) ≤ (1 / 2 : ℝ) ^ K ∧
        IsDensityOperator Y ∧
        Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤
          Real.sqrt (c * (1 - γ) ^ t) ∧
        Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤
          (1 / 2 : ℝ) ^ K ∧
        observedWellFormed prog ∧
        (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
          tr.queries = 0 ∧
          tr.gates = t * W.length ∧
          tr.gates ≤ t * (30 * (imageT.nodes + 2 * preT.nodes + 3 * m + 5) + 5 * m) ∧
          tr.measurements = 0)) :=
  g2_height_zero_quantitative_schedule_synthesis
    imageT image preT pre e himage hpre G P hMatch π bg N_ε B_c K

example
    {n m L : ℕ} {S : CouplingSource (Fin n)}
    (e : GrandDAGWord.Wires m 0 0 (identityPreimageBlock m 0 0).nodes
      (GrandDAGScan.block (identityImageBlock m 0) (identityPreimageBlock m 0 0)).nodes ↪ Fin L)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup
      (identityImageBlock m 0) (identityPreimageBlock m 0 0))
    (π : StationaryLaw S) (bg : Reg L)
    (N_ε B_c K : ℕ) :
    let imageT := identityImageTable m 0
    let image := identityImageBlock m 0
    let preT := identityPreimageTable m 0 0
    let pre := identityPreimageBlock m 0 0
    let himage := matches_identityImageTable m 0
    let hpre := matches_identityPreimageTable m 0 0
    let t := quantitativeMixingSteps N_ε B_c K
    let W := GrandSingletonTableEndpoint.wordFromTables imageT image preT pre e himage hpre
    let Wt := GrandSingletonTableEndpoint.repeatedWordFromTables imageT image preT pre e himage hpre t
    let prog := GrandSingletonTableEndpoint.repeatedProgramFromTables imageT image preT pre e himage hpre t
    let chan := GrandSingletonTableEndpoint.repeatedChannelFromTables imageT image preT pre e himage hpre t
    (GrandDAGScan.blockTable (J := 0) imageT preT).nodes = 3 * m + 6 ∧
      descriptorBitBound imageT ≤ tableBlockBitBill (m + 0) 0 m ∧
      descriptorBitBound preT ≤ tableBlockBitBill (m + 0 + 0) 1 (m + 1) ∧
      finiteWordLegal L Wt = true ∧
      QueryCount (finiteCodeCircuit L Wt) = 0 ∧
      GateCount (finiteCodeCircuit L Wt) = t * W.length ∧
      Wt.length ≤ (N_ε * (B_c + 2 * K)) * (95 * m + 210) ∧
      (∀ (ρ : Operator n), IsDensityOperator ρ →
        ∀ (c γ : ℝ), 0 ≤ c → c ≤ (2 : ℝ) ^ B_c → 0 ≤ γ → γ ≤ 1 →
          (1 : ℝ) ≤ (N_ε : ℝ) * γ →
          (∀ x : Fin n, 1 ≤ c * π.prob x) →
          (∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ) →
          let Y := chan.map (GrandSingletonWord.embed image pre e bg ρ)
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤
            (1 / 2 : ℝ) ^ K ∧
          observedWellFormed prog ∧
          (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
            tr.queries = 0 ∧
            tr.gates = t * W.length ∧
            tr.gates ≤ (N_ε * (B_c + 2 * K)) * (95 * m + 210) ∧
            tr.measurements = 0)) :=
  g2_height_zero_concrete_identity_quantitative_schedule e G P hMatch π bg N_ε B_c K

example :
    ∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1)))
      (C_raw : ℕ),
      0 < C_init ∧ 0 < C_raw ∧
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
        (_hp : ∀ r : Fin κ,
          0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).probability r).2)
        (_hd : ∀ x a : Fin n,
          0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).ratio x a).2)
        (C ep er : ℝ) (_hC0 : 0 ≤ C) (_hep : 0 ≤ ep) (_her : 0 ≤ er)
        (_hC : ∀ x a : Fin n, π.prob x / π.prob a ≤ C)
        (_hpe : ∀ r : Fin κ,
          |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).probabilityValue r -
            G.probability r| ≤ ep)
        (_hre : ∀ x a : Fin n,
          |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).ratioValue x a -
            π.prob x / π.prob a| ≤ er)
        (b : ℕ) (hb : 0 < b) (_hb2 : 2 ≤ b)
        (N_ε B_c K : ℕ) (γ c : ℝ)
        (_hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1) (_hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
        (_hc0 : 0 ≤ c) (_hcB : c ≤ (2 : ℝ) ^ B_c)
        (_hmass : ∀ x : Fin n, 1 ≤ c * π.prob x)
        (_hstep1 : ∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ)
        (_hrot :
          48 * (quantitativeMixingSteps N_ε B_c (K + 1) : ℝ) * ((p + 1 : ℕ) : ℝ) /
            ((1 / 2 : ℝ) ^ K) ≤ ((2 ^ b : ℕ) : ℝ))
        (_hepb :
          ep ≤
            (((1 / 2 : ℝ) ^ K) ^ 2 /
              (128 * ((κ * 2 ^ J : ℕ) : ℝ) *
                (quantitativeMixingSteps N_ε B_c (K + 1) : ℝ) ^ 2)) / (C + 1))
        (_herb :
          er ≤
            ((1 / 2 : ℝ) ^ K) ^ 2 /
              (128 * ((κ * 2 ^ J : ℕ) : ℝ) *
                (quantitativeMixingSteps N_ε B_c (K + 1) : ℝ) ^ 2))
        (_hround :
          1 / ((2 ^ k : ℕ) : ℝ) ≤
            ((1 / 2 : ℝ) ^ K) ^ 2 /
              (128 * ((κ * 2 ^ J : ℕ) : ℝ) *
                (quantitativeMixingSteps N_ε B_c (K + 1) : ℝ) ^ 2))
        (ρ : Operator n) (_hρ : IsDensityOperator ρ),
        let j := quantitativeMixingSteps N_ε B_c (K + 1)
        let ε := (1 / 2 : ℝ) ^ K
        let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
        let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
        let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let ws := GrandObserved.seedWires e
        let V := GrandReturned.swapWord e
        let prog := RegisteredScan.repeatedProgramFromTables
          κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let ch := RegisteredScan.repeatedChannelFromTables
          κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let I := RegisteredScanObserved.inputFrame g image pre b hb n
        let Y := ch.map (I * ρ * I.conjTranspose)
        let B_loop := RegisteredScanDriverLoopStorage.budgetBits W' ws V j
        let B_emit := RegisteredScanInitialEmit.budget W' ws V j
        let U := hostScaleU imageT preT probT ratioT k b j
        let L_bound := primitiveCleanupWidthBound imageT preT probT ratioT p k b
        let G_bound := primitiveWordGateBound imageT preT probT ratioT p k b
        (j = N_ε * (B_c + 2 * (K + 1)) ∧
          1 ≤ j ∧
          Real.sqrt (c * (1 - γ) ^ j) ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
          W' = RegisteredScanPartialCleanup.word g image pre b hb hcap ∧
          prog = RegisteredScanReturned.repeatedProgram g image pre b hb hcap j ∧
          ch.map = (RegisteredScanReturned.repeatedChannel g image pre b hb hcap j).map ∧
          stateDenote W' ws V (initial j) = prog) ∧
        (primitiveDescriptorBill imageT preT probT ratioT ≤
            primitiveDescriptorBillBound imageT preT probT ratioT ∧
          primitiveDescriptorBill imageT preT probT ratioT ≤ U ∧
          U ≤ hostScaleUBound imageT preT probT ratioT k b j ∧
          slots p ≤ U ∧
          descriptorBitBound (RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap) ≤
            tableBlockBitBill m (leafArrayTableNodeBound preT probT ratioT p k) (slots p * (k + 1)) ∧
          descriptorBitBound (GrandDAGScan.copyTable preT) ≤
            tableBlockBitBill (m + R + J) preT.nodes m ∧
          descriptorBitBound (GrandDAGScan.blockTable (J := J) imageT preT) ≤
            tableBlockBitBill (m + R) (scannerTableNodeBound imageT preT) (m + J) ∧
          Data.descriptorBitBound
            (leafArrayTableData κ preT pre probT prob ratioT ratio k hB hcap b hb hpre hprob hratio) ≤
            dataBitBill m (leafArrayTableNodeBound preT probT ratioT p k)
              (slots p * (k + 1)) (countFrameWidthBound preT probT ratioT p k b) ∧
          Data.descriptorBitBound (copyTableData image preT pre e hpre) ≤
            dataBitBill (m + R + J) preT.nodes m L_bound ∧
          Data.descriptorBitBound (clearTableData imageT image preT pre e himage hpre) ≤
            dataBitBill (m + R) (scannerTableNodeBound imageT preT) (m + J) L_bound ∧
          L ≤ L_bound ∧
          W'.length ≤ G_bound ∧
          B_loop ≤ primitiveDriverBudgetBitsBound imageT preT probT ratioT p k b j ∧
          B_emit ≤ primitiveInitialEmitBudgetBound imageT preT probT ratioT p k b j ∧
          B_loop ≤ B_emit) ∧
        (∃ (k₀ : ℕ) (event₀ : Event L) (next₀ : State L),
          FirstEvent W' ws V [.repeat j] k₀ event₀ next₀ ∧
          1 ≤ k₀ ∧
          k₀ ≤ stateBudget W' ws V (initial j) ∧
          event₀ ≠ .silent ∧
          Execution W' ws V k₀ (initial j) next₀ ∧
          stateRepeatFuel next₀ ≤ j ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V event₀ next₀)
            (C_init * k₀ * B_emit ^ 12)
            (C_init * k₀ * B_emit ^ 12)) ∧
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
          k₀ + totalSteps ≤ j * (G_bound + 3 * m + 4 * R + 4) + 2 ∧
          ∃ executedRepeats : ℕ,
            executedRepeats + stateRepeatFuel stFinal = j ∧
            (evFinal = .finish →
              executedRepeats = j ∧
              stFinal = .finished ∧
              eventStateDenote W' ws V evFinal stFinal = .halt false ∧
              DenoteUnfolds prog fbs (.halt false))) ∧
        (observedWellFormed prog ∧
          (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
            tr.queries = 0 ∧
            tr.gates ≤ j * (G_bound + R + 3 * m) ∧
            tr.measurements ≤ j * R) ∧
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε) :=
  g2_positive_height_quantitative_schedule_synthesis

example
    {R_ref : Type*} [Fintype R_ref] [DecidableEq R_ref]
    {n : ℕ} (S₀ : CouplingSource (Fin n)) (π : StationaryLaw S₀)
    (hCP₀ : CompletelyPositive (weightedMap S₀ π))
    (hker : S₀.kernel = (coalescingSource π.prob π.positive π.normalized).kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S₀.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S₀.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits n T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn : n ≤ 2 ^ s)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
    (N_ε B_c K : ℕ) (hN : (1 : ℝ) ≤ (N_ε : ℝ) * ε)
    (c : ℝ) (hc0 : 0 ≤ c) (hcB : c ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ c * π.prob x) :
    let r := T.registerBits
    let w := allStatesBankWord s r q checked
    let U := allStatesBankIdealMatrix s r q checked
    let S₁ := coalescingSource π.prob π.positive π.normalized
    let S_ε := convexSource S₀ S₁ hker ε hε0 hε1
    let π_ε := π.toConvex hker ε hε0 hε1
    let t_K := quantitativeMixingSteps N_ε B_c K
    let t_K1 := quantitativeMixingSteps N_ε B_c (K + 1)
    (finiteWordLegal (sharedWidth s r q) w = true ∧
      finiteCodeWordMatrix (sharedWidth s r q) w ∈
        Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
      GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
        n * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q) ∧
      ‖((finiteCodeWordMatrix (sharedWidth s r q) w - U) * sharedFreshColumns s r q) ⊗ₖ
          (1 : Matrix R_ref R_ref ℂ)‖ ≤ 1 / (2 : ℝ) ^ (k + 2) ∧
      (∀ (o : Fin (2 ^ s)) (j₀ : Fin (2 ^ r)),
        ApplyGate U (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
          if ho : o.val < n then
            ∑ j : Fin (2 ^ r),
              ((emittedProduct (checked ⟨o.val, ho⟩).block.directions
                (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j j₀ : ℝ) : ℂ) •
                Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j.val)
          else
            Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) ∧
      (∀ (o₁ o₂ : Fin (2 ^ s)), o₁ ≠ o₂ → ∀ (ψ₁ ψ₂ : Fin (2 ^ r) → ℂ),
        Qatlib.Foundations.PureStateMath.Inner
          (ApplyGate U (sharedSectorSystemState s r q o₁.val ψ₁))
          (ApplyGate U (sharedSectorSystemState s r q o₂.val ψ₂)) = 0 ∧
        Qatlib.Foundations.PureStateMath.Inner
          (ApplyGate (finiteCodeWordMatrix (sharedWidth s r q) w)
            (sharedSectorSystemState s r q o₁.val ψ₁))
          (ApplyGate (finiteCodeWordMatrix (sharedWidth s r q) w)
            (sharedSectorSystemState s r q o₂.val ψ₂)) = 0) ∧
      (∀ (x y a b : Fin n), 0 < P a x → 0 < P b y →
        ∀ (aD bD : Fin (2 ^ r)), aD.val = a.val → bD.val = b.val →
          |(∑ j : Fin (2 ^ r),
              emittedProduct (checked x).block.directions
                (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j aD *
                emittedProduct (checked y).block.directions
                  (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j bD) -
            S₀.coupling a b x y / (Real.sqrt (S₀.kernel a x) * Real.sqrt (S₀.kernel b y))| ≤
            1 / (2 : ℝ) ^ (k + 2))) ∧
    (CompletelyPositive (weightedMap S_ε π_ε) ∧
      (∀ x y : Fin n, x ≠ y → SourcePair.survival S_ε 1 x y ≤ 1 - ε) ∧
      (∀ ρ : Operator n, IsDensityOperator ρ →
        Matrix.traceNorm (((weightedLift S_ε π_ε)^[t_K]) ρ - sourceTarget π_ε) / 2 ≤
          (1 / 2 : ℝ) ^ K ∧
        Matrix.traceNorm (((weightedLift S_ε π_ε)^[t_K1]) ρ - sourceTarget π_ε) / 2 ≤
          (1 / 2 : ℝ) ^ (K + 1)) ∧
      (∀ {D : ℕ} (Enc : Operator n →ₗ[ℂ] Operator D),
        (∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B) →
        ∀ (ρ : Operator n), IsDensityOperator ρ →
        ∀ (Φ_phys : Operator D) (δ_step : ℝ),
          Matrix.traceNorm (Φ_phys - Enc (((weightedLift S_ε π_ε)^[t_K1]) ρ)) / 2 ≤
            (t_K1 : ℝ) * δ_step →
          (t_K1 : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) →
          Matrix.traceNorm (Φ_phys - Enc (sourceTarget π_ε)) / 2 ≤ (1 / 2 : ℝ) ^ K)) :=
  g2_full_rational_bank_and_quantitative_mixing_synthesis
    S₀ π hCP₀ hker ε hε0 hε1 C P hC hP k T hT s q hq hs hn checked hchk N_ε B_c K hN c hc0 hcB hmass

/-! ## 2. Namespace Re-Export Checks -/

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeSchedule.g2_height_zero_quantitative_schedule_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeSchedule.g2_height_zero_quantitative_schedule_synthesis := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeSchedule.g2_height_zero_concrete_identity_quantitative_schedule =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeSchedule.g2_height_zero_concrete_identity_quantitative_schedule := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeSchedule.g2_positive_height_quantitative_schedule_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeSchedule.g2_positive_height_quantitative_schedule_synthesis := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeSchedule.g2_full_rational_bank_and_quantitative_mixing_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeSchedule.g2_full_rational_bank_and_quantitative_mixing_synthesis := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeSchedule.g2_height_zero_quantitative_schedule_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeSchedule.g2_height_zero_quantitative_schedule_synthesis := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeSchedule.g2_height_zero_concrete_identity_quantitative_schedule =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeSchedule.g2_height_zero_concrete_identity_quantitative_schedule := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeSchedule.g2_positive_height_quantitative_schedule_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeSchedule.g2_positive_height_quantitative_schedule_synthesis := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeSchedule.g2_full_rational_bank_and_quantitative_mixing_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeSchedule.g2_full_rational_bank_and_quantitative_mixing_synthesis := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.g2_height_zero_quantitative_schedule_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeSchedule.g2_height_zero_quantitative_schedule_synthesis := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.g2_height_zero_concrete_identity_quantitative_schedule =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeSchedule.g2_height_zero_concrete_identity_quantitative_schedule := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.g2_positive_height_quantitative_schedule_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeSchedule.g2_positive_height_quantitative_schedule_synthesis := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.g2_full_rational_bank_and_quantitative_mixing_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeSchedule.g2_full_rational_bank_and_quantitative_mixing_synthesis := rfl

/-! ## 3. Concrete Finite-Instance Checks Across All Three Regimes -/

/-- Concrete quantitative step schedule check at `γ = 1 / 4`, `N_ε = 4`, `B_c = 2`, `K = 3`:
`quantitativeMixingSteps 4 2 3 = 32` and `quantitativeMixingSteps 4 2 4 = 40`. -/
example :
    quantitativeMixingSteps 4 2 3 = 32 ∧
      quantitativeMixingSteps 4 2 4 = 40 ∧
      1 ≤ quantitativeMixingSteps 4 2 (3 + 1) ∧
      (3 : ℝ) * (1 - (1 / 4 : ℝ)) ^ (quantitativeMixingSteps 4 2 (3 + 1)) ≤
        ((1 / 2 : ℝ) ^ 3) ^ 2 / 4 :=
  ⟨rfl, rfl,
    one_le_quantitativeMixingSteps_succ (γ := (1 / 4 : ℝ)) (by norm_num) (by norm_num) 2 3,
    prefactor_mul_pow_quantitativeMixingSteps_succ_le_quarter_sq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 3⟩

/-- Concrete `H > 0` identity/unitPair table host-scale `U` bound at
`j := quantitativeMixingSteps 4 2 (3 + 1) = 40`. -/
example :
    let imageT := identityImageTable 2 1
    let preT := identityPreimageTable 2 1 1
    let probT := unitPairTable 1 2
    let ratioT := unitPairTable (2 * 2) 2
    let j := quantitativeMixingSteps 4 2 (3 + 1)
    2 ≤ hostScaleU imageT preT probT ratioT 3 4 j ∧
      primitiveDescriptorBill imageT preT probT ratioT ≤
        hostScaleU imageT preT probT ratioT 3 4 j ∧
      hostScaleU imageT preT probT ratioT 3 4 j ≤
        hostScaleUBound imageT preT probT ratioT 3 4 j ∧
      slots 1 ≤ hostScaleU imageT preT probT ratioT 3 4 j :=
  ⟨two_le_hostScaleU _ _ _ _ 3 4 _,
    primitiveDescriptorBill_le_hostScaleU _ _ _ _ 3 4 _,
    hostScaleU_le_bound _ _ _ _ 3 4 _,
    slots_le_hostScaleU _ _ _ _ 3 4 _ rfl⟩

/-- Concrete quantitative step-complexity check for `swapCoalescingConvexSource3` at
`ε = 1 / 4`, `N_ε = 4`, `K = 3`. -/
example (ρ : Operator 3) (hρ : IsDensityOperator ρ) :
    Matrix.traceNorm
        (((weightedLift (swapCoalescingConvexSource3 (1 / 4 : ℝ) (by norm_num) (by norm_num))
            (swapCoalescingConvexLaw3 (1 / 4 : ℝ) (by norm_num) (by norm_num)))^[32]) ρ -
          sourceTarget (swapCoalescingConvexLaw3 (1 / 4 : ℝ) (by norm_num) (by norm_num))) / 2 ≤
      (1 / 2 : ℝ) ^ 3 ∧
    Matrix.traceNorm
        (((weightedLift (swapCoalescingConvexSource3 (1 / 4 : ℝ) (by norm_num) (by norm_num))
            (swapCoalescingConvexLaw3 (1 / 4 : ℝ) (by norm_num) (by norm_num)))^[40]) ρ -
          sourceTarget (swapCoalescingConvexLaw3 (1 / 4 : ℝ) (by norm_num) (by norm_num))) / 2 ≤
      (1 / 2 : ℝ) ^ 4 :=
  swapCoalescingConvexSource3_quantitative_step_complexity
    (1 / 4 : ℝ) (by norm_num) (by norm_num) (N_ε := 4) (by norm_num) 3 ρ hρ

/-! ## 4. `#check` & `#print axioms` Audit -/

#check @one_le_quantitativeMixingSteps_succ
#check @prefactor_mul_pow_quantitativeMixingSteps_succ_le_quarter_sq
#check @g2_height_zero_quantitative_schedule_synthesis
#check @g2_height_zero_concrete_identity_quantitative_schedule
#check @g2_positive_height_quantitative_schedule_synthesis
#check @g2_full_rational_bank_and_quantitative_mixing_synthesis

#print axioms one_le_quantitativeMixingSteps_succ
#print axioms prefactor_mul_pow_quantitativeMixingSteps_succ_le_quarter_sq
#print axioms g2_height_zero_quantitative_schedule_synthesis
#print axioms g2_height_zero_concrete_identity_quantitative_schedule
#print axioms g2_positive_height_quantitative_schedule_synthesis
#print axioms g2_full_rational_bank_and_quantitative_mixing_synthesis

end QuantumAlgorithmResearchTests.CouplingCPQuantitativeScheduleSynthesisRegression
