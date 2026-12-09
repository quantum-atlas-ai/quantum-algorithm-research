import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPrecisionToComplexityEndpoint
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

/-!
# Regression Suite for `RegisteredScanPrecisionToComplexityEndpoint` (Wave 10 Track 10C)

Verifies:
1. Namespace exports across `QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization.General`, and
   `QuantumAlgorithmResearch.CouplingCPCharacterization`,
2. Concrete numerical evaluations of `positiveHeightMixingSchedule`,
3. Full literal type signatures of `one_le_positiveHeightMixingSchedule`,
   `multiStep_doeblin_mixing_bound_succ`, `precisionToComplexityEnvelope`,
   `precisionToHostScaleU`, `registered_scan_precision_to_complexity_endpoint`, and
   `height_zero_precision_to_complexity_endpoint`,
4. Axiom hygiene (`{propext, Classical.choice, Quot.sound}`).
-/

namespace QuantumAlgorithmResearchTests.CouplingCPPrecisionToComplexityRegression

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open Turing

open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix GrandDAGScan FixedAngle GrandObserved
open RegisteredScanMass RegisteredScanCleanupLayout
open RegisteredScanController RegisteredScanFiniteSourcePlan
open RegisteredScanExternalEventStep RegisteredScanExternalTranscript
open RegisteredScan RegisteredScanPrimitiveTableBudget
open RegisteredScanTranscriptSemantics RegisteredScanTranscriptCompletion
open GrandDAGTableHostBill GrandDAGLookupTableSynthesis
open GrandDAGTotalHostComplexity GrandSingletonTableEndpoint
open RegisteredScanUnifiedG2 RegisteredScanQuantitativeSchedule
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## 1. Namespace Export Checks -/

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity.positiveHeightMixingSchedule
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity.one_le_positiveHeightMixingSchedule
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity.multiStep_doeblin_mixing_bound_succ
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity.precisionToComplexityEnvelope
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity.precisionToHostScaleU
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity.registered_scan_precision_to_complexity_endpoint
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity.height_zero_precision_to_complexity_endpoint

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity.positiveHeightMixingSchedule
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity.one_le_positiveHeightMixingSchedule
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity.multiStep_doeblin_mixing_bound_succ
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity.precisionToComplexityEnvelope
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity.precisionToHostScaleU
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity.registered_scan_precision_to_complexity_endpoint
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity.height_zero_precision_to_complexity_endpoint

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity.positiveHeightMixingSchedule
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity.one_le_positiveHeightMixingSchedule
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity.multiStep_doeblin_mixing_bound_succ
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity.precisionToComplexityEnvelope
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity.precisionToHostScaleU
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity.registered_scan_precision_to_complexity_endpoint
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity.height_zero_precision_to_complexity_endpoint

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.positiveHeightMixingSchedule
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.one_le_positiveHeightMixingSchedule
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.multiStep_doeblin_mixing_bound_succ
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.precisionToComplexityEnvelope
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.precisionToHostScaleU
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.registered_scan_precision_to_complexity_endpoint
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.height_zero_precision_to_complexity_endpoint

/-! ## 2. Concrete Numerical Schedule Evaluations -/

example : positiveHeightMixingSchedule 1 2 3 0 = 10 := rfl
example : positiveHeightMixingSchedule 2 4 3 5 = 120 := rfl
example : positiveHeightMixingSchedule 3 5 2 4 = 180 := rfl

/-! ## 3. Literal Signature Restatements -/

example {r_step : ℕ} (hr : 1 ≤ r_step)
    {γ : ℝ} (hγ0 : 0 ≤ γ) {N_ε : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ) (B_c K : ℕ) :
    1 ≤ positiveHeightMixingSchedule r_step N_ε B_c K :=
  one_le_positiveHeightMixingSchedule hr hγ0 hN B_c K

example {n : ℕ} (S : CouplingSource (Fin n))
    {r_step N_ε B_c : ℕ} {γ c : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
    (hc0 : 0 ≤ c) (hcB : c ≤ (2 : ℝ) ^ B_c)
    (hstep_r : ∀ x y : Fin n, x ≠ y → SourcePair.survival S r_step x y ≤ 1 - γ)
    (K : ℕ) :
    let q := quantitativeMixingSteps N_ε B_c (K + 1)
    let j := multiStepQuantitativeMixingSteps r_step N_ε B_c (K + 1)
    (∀ x y : Fin n, SourcePair.survival S j x y ≤ (1 - γ) ^ q) ∧
      c * (1 - γ) ^ q ≤ ((1 / 2 : ℝ) ^ K) ^ 2 / 4 ∧
      Real.sqrt (c * (1 - γ) ^ q) ≤ (1 / 2 : ℝ) ^ (K + 1) :=
  multiStep_doeblin_mixing_bound_succ S hγ0 hγ1 hN hc0 hcB hstep_r K

example :
    ∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop ∧
      ∀ {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S κ) (π : StationaryLaw S)
        (P : WeightedGrandSlots G (2 ^ J))
        (D : GrandNumericalFields n κ)
        (_hN : n ≤ 2 ^ m) (_hR : κ ≤ 2 ^ R)
        (_hprob_lt : ∀ r : Fin κ, (D.probability r).1 < 2 ^ B ∧ (D.probability r).2 < 2 ^ B)
        (_hratio_lt : ∀ x a : Fin n, (D.ratio x a).1 < 2 ^ B ∧ (D.ratio x a).2 < 2 ^ B)
        (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1)
        (_hp : ∀ r : Fin κ, 0 < (D.probability r).2)
        (_hd : ∀ x a : Fin n, 0 < (D.ratio x a).2)
        (C ep er : ℝ) (_hC0 : 0 ≤ C) (_hep : 0 ≤ ep) (_her : 0 ≤ er)
        (_hC : ∀ x a : Fin n, π.prob x / π.prob a ≤ C)
        (_hpe : ∀ r : Fin κ, |D.probabilityValue r - G.probability r| ≤ ep)
        (_hre : ∀ x a : Fin n, |D.ratioValue x a - π.prob x / π.prob a| ≤ er)
        (b : ℕ) (hb : 0 < b) (_hb2 : 2 ≤ b)
        (r_step N_ε B_c K : ℕ) (_hr_step : 1 ≤ r_step)
        (γ c : ℝ) (_hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1)
        (_hN_ε : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
        (_hc0 : 0 ≤ c) (_hcB : c ≤ (2 : ℝ) ^ B_c)
        (_hmass : ∀ x : Fin n, 1 ≤ c * π.prob x)
        (_hstep_r : ∀ x y : Fin n, x ≠ y → SourcePair.survival S r_step x y ≤ 1 - γ)
        (_hrot :
          48 * (positiveHeightMixingSchedule r_step N_ε B_c K : ℝ) *
            ((p + 1 : ℕ) : ℝ) / ((1 / 2 : ℝ) ^ K) ≤ ((2 ^ b : ℕ) : ℝ))
        (_hepb :
          ep ≤
            (((1 / 2 : ℝ) ^ K) ^ 2 /
              (128 * ((κ * 2 ^ J : ℕ) : ℝ) *
                (positiveHeightMixingSchedule r_step N_ε B_c K : ℝ) ^ 2)) / (C + 1))
        (_herb :
          er ≤
            ((1 / 2 : ℝ) ^ K) ^ 2 /
              (128 * ((κ * 2 ^ J : ℕ) : ℝ) *
                (positiveHeightMixingSchedule r_step N_ε B_c K : ℝ) ^ 2))
        (_hround :
          1 / ((2 ^ k : ℕ) : ℝ) ≤
            ((1 / 2 : ℝ) ^ K) ^ 2 /
              (128 * ((κ * 2 ^ J : ℕ) : ℝ) *
                (positiveHeightMixingSchedule r_step N_ε B_c K : ℝ) ^ 2))
        (ρ : Operator n) (_hρ : IsDensityOperator ρ),
        let j := positiveHeightMixingSchedule r_step N_ε B_c K
        let q := quantitativeMixingSteps N_ε B_c (K + 1)
        let ε := (1 / 2 : ℝ) ^ K
        let imageT := synthImageTable G m R
        let image := synthImageBlock G m R
        let preT := synthPreimageTable m R J P.lookup
        let pre := synthPreimageBlock m R J P.lookup
        let probT := synthProbTable D R B
        let prob := synthProbBlock D R B
        let ratioT := synthRatioTable D m B
        let ratio := synthRatioBlock D m B
        let himage := matches_synthImageTable G m R
        let hpre := matches_synthPreimageTable m R J P.lookup
        let hprob := matches_synthProbTable D R B
        let hratio := matches_synthRatioTable D m B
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
        let U := precisionToHostScaleU m B R J G P.lookup D k b r_step N_ε B_c (K + 1)
        let env := precisionToComplexityEnvelope m B R J G P.lookup D C_init C_loop p k b r_step N_ε B_c (K + 1)
        (j = N_ε * (B_c + 2 * (K + 1)) * r_step ∧
          1 ≤ j ∧
          Real.sqrt (c * (1 - γ) ^ q) ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
          W' = RegisteredScanPartialCleanup.word g image pre b hb hcap ∧
          prog = RegisteredScanReturned.repeatedProgram g image pre b hb hcap j ∧
          ch.map = (RegisteredScanReturned.repeatedChannel g image pre b hb hcap j).map ∧
          stateDenote W' ws V (initial j) = prog) ∧
        (primitiveDescriptorBill imageT preT probT ratioT ≤ env.descriptorBits ∧
          primitiveDescriptorBill imageT preT probT ratioT ≤ U ∧
          U ≤ env.hostScale ∧
          slots p ≤ U ∧
          L ≤ env.layoutWidth ∧
          W'.length ≤ env.wordGates ∧
          B_loop ≤ env.driverLoopBudgetBits ∧
          B_emit ≤ env.initialEmitBudgetBits ∧
          B_loop ≤ B_emit) ∧
        (∃ (k₀ : ℕ) (event₀ : Event L) (next₀ : State L),
          RegisteredScanDriverLoopTrace.FirstEvent W' ws V [.repeat j] k₀ event₀ next₀ ∧
          1 ≤ k₀ ∧
          k₀ ≤ stateBudget W' ws V (initial j) ∧
          event₀ ≠ .silent ∧
          Execution W' ws V k₀ (initial j) next₀ ∧
          stateRepeatFuel next₀ ≤ j ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V event₀ next₀)
            (C_init * k₀ * B_emit ^ 12)
            (C_init * k₀ * B_emit ^ 12)) ∧
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr,
          RegisteredScanDriverLoopTrace.FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
          ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
          tr ∈ observedTraces 1 prog ψ →
          (actualExecutionLedger κ imageT image preT pre probT prob ratioT ratio
            k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr).Le env ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            env.initialEmitTM0Steps env.initialEmitTM0Steps ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * env.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * env.driverLoopBudgetBits ^ 3) ∧
          ExternalTranscriptRunsBounded MG MM C_loop env.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          RegisteredScanControllerStorage.Shape W' ws V j stFinal ∧
          eventStateDenote W' ws V ev₀ st₀ = prog ∧
          DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal) ∧
          k₀ + totalSteps + stateBudget W' ws V stFinal ≤ stateBudget W' ws V (initial j) ∧
          k₀ + totalSteps ≤ env.transcriptControllerSteps ∧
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
            tr.gates ≤ env.quantumGates ∧
            tr.measurements ≤ env.quantumMeasurements) ∧
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε) :=
  registered_scan_precision_to_complexity_endpoint

example {n m L : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hN : n ≤ 2 ^ m)
    (e : GrandDAGWord.Wires m 0 0 (synthPreimageBlock m 0 0 P.lookup).nodes
      (GrandDAGScan.block (synthImageBlock G m 0) (synthPreimageBlock m 0 0 P.lookup)).nodes ↪ Fin L)
    (π : StationaryLaw S) (bg : Reg L)
    (r_step N_ε B_c K : ℕ) (hr_step : 1 ≤ r_step)
    (γ c : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hN_ε : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
    (hc0 : 0 ≤ c) (hcB : c ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ c * π.prob x)
    (hstep_r : ∀ x y : Fin n, x ≠ y → SourcePair.survival S r_step x y ≤ 1 - γ)
    (ρ : Operator n) (hρ : IsDensityOperator ρ) :
    let t := multiStepQuantitativeMixingSteps r_step N_ε B_c K
    let q := quantitativeMixingSteps N_ε B_c K
    let imageT := synthImageTable G m 0
    let image := synthImageBlock G m 0
    let preT := synthPreimageTable m 0 0 P.lookup
    let pre := synthPreimageBlock m 0 0 P.lookup
    let himage := matches_synthImageTable G m 0
    let hpre := matches_synthPreimageTable m 0 0 P.lookup
    let W := GrandSingletonTableEndpoint.wordFromTables imageT image preT pre e himage hpre
    let Wt := GrandSingletonTableEndpoint.repeatedWordFromTables imageT image preT pre e himage hpre t
    let prog1 := GrandSingletonTableEndpoint.stepProgramFromTables imageT image preT pre e himage hpre
    let prog := GrandSingletonTableEndpoint.repeatedProgramFromTables imageT image preT pre e himage hpre t
    let chan := GrandSingletonTableEndpoint.repeatedChannelFromTables imageT image preT pre e himage hpre t
    let Y := chan.map (GrandSingletonWord.embed image pre e bg ρ)
    (t = N_ε * (B_c + 2 * K) * r_step ∧
      Real.sqrt (c * (1 - γ) ^ q) ≤ (1 / 2 : ℝ) ^ K ∧
      W = GrandSingletonWord.word image pre e ∧
      prog1 = GrandSingletonWord.stepProgram image pre e ∧
      Wt = GrandSingletonWord.repeatedWord image pre e t ∧
      prog = GrandSingletonWord.repeatedProgram image pre e t ∧
      chan.map = (GrandSingletonWord.repeatedChannel image pre e t).map) ∧
    (imageT.nodes ≤ 2 ^ m * (3 * m + 2) ∧
      preT.nodes ≤ 2 ^ m * (3 * m + 5) ∧
      (GrandDAGScan.blockTable (J := 0) imageT preT).nodes =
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
      Wt.length ≤ t * (30 * (2 ^ m * (9 * m + 12) + 3 * m + 5) + 5 * m) ∧
      (∀ a : Fin n,
        ApplyGate (finiteCodeWordMatrix L W)
          (Qatlib.Foundations.PureStateMath.Ket (GrandSingletonWord.inputBasis image pre e bg a)) =
          Qatlib.Foundations.PureStateMath.Ket (GrandSingletonWord.inputBasis image pre e bg
            ((GrandSingletonSource.imageEquiv G P).symm a))) ∧
      (∀ (q_ref : ℕ) (X : Matrix (Fin n × Fin q_ref) (Fin n × Fin q_ref) ℂ),
        tensorLeft (labelQuantumMap prog)
          (GrandSingletonWord.embedReference image pre e bg X) =
          GrandSingletonWord.embedReference image pre e bg
            (((fun Y => tensorLeft (weightedMap S π) Y)^[t]) X))) ∧
    (IsDensityOperator Y ∧
      Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤
        Real.sqrt (c * (1 - γ) ^ q) ∧
      Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤
        (1 / 2 : ℝ) ^ K ∧
      observedWellFormed prog ∧
      (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
        tr.queries = 0 ∧
        tr.gates = t * W.length ∧
        tr.gates ≤ t * (30 * (2 ^ m * (9 * m + 12) + 3 * m + 5) + 5 * m) ∧
        tr.measurements = 0)) :=
  height_zero_precision_to_complexity_endpoint G P hN e π bg
    r_step N_ε B_c K hr_step γ c hγ0 hγ1 hN_ε hc0 hcB hmass hstep_r ρ hρ

/-! ## 4. Axiom Hygiene Audit -/

#print axioms one_le_positiveHeightMixingSchedule
#print axioms multiStep_doeblin_mixing_bound_succ
#print axioms registered_scan_precision_to_complexity_endpoint
#print axioms height_zero_precision_to_complexity_endpoint

end QuantumAlgorithmResearchTests.CouplingCPPrecisionToComplexityRegression
