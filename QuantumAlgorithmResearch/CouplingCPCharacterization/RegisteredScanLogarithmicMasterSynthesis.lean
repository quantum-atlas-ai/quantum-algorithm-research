import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGMasterComplexityDominance
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanCompleteG2GrandEndpoint
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGLogarithmicComplexitySynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanCanonicalSourceSynthesis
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
# Closed-Form Logarithmic-Schedule Master G2 Synthesis & Canonical-Source Endpoints

This module unifies the logarithmic precision schedules of `GrandDAGLogarithmicComplexitySynthesis`
with the four-level complexity hierarchy of `GrandDAGMasterComplexityDominance`, the complete
G2 endpoints of `RegisteredScanCompleteG2GrandEndpoint`, and the canonical source instantiations
of `RegisteredScanCanonicalSourceSynthesis`:

1. **Part 1 — Logarithmic-Schedule Lower-Level Envelopes & Three-Level Chain**:
   Defines `logarithmicPrimitiveEnvelope` and `logarithmicUniversalEnvelope` at
   `k := registeredScanLogCountPrecision p r_step N_ε B_c B_M K`,
   `b := registeredScanLogAngleBits p r_step N_ε B_c K`, and
   `j := positiveHeightMixingSchedule r_step N_ε B_c K`, and proves the three-level envelope
   domination chain `logarithmic_envelope_three_level_chain`:
   `prim_log.Le univ_log ∧ univ_log.Le poly_log ∧ prim_log.Le poly_log`.
2. **Part 2 — Complete Positive-Height Logarithmic-Schedule G2 Master Endpoint
   (`g2_logarithmic_positive_height_master_endpoint`)**:
   Eliminates the external precision parameters `k` and `b` and automatically discharges
   `hb`, `hb2`, `hrot`, `hround`, and the shared-rational compilation precision bound
   `multiStepTrajectoryCompilationPrecision r_step N_ε B_c B_M K ≤ k`.
3. **Part 3 — Unconditional Logarithmic-Schedule Master Endpoints for Canonical Sources**:
   Specializes `g2_logarithmic_positive_height_master_endpoint` to `uniformCoalescingSource n`
   (`uniformCoalescingSource_logarithmic_master_endpoint`) and `swapRefreshSource3 num den hnum hle`
   (`swapRefreshSource3_logarithmic_master_endpoint`), discharging all precision and numerical
   error budgets (`hb`, `hb2`, `hrot`, `hround`, `hepb`, `herb`) automatically.
4. **Part 4 — Three-Regime Logarithmic-Schedule Grand Synthesis
   (`g2_logarithmic_three_regime_master_synthesis`)**:
   Unites Regime I (`H = 0`), Regime II (`H > 0` at `registeredScanLogCountPrecision` and
   `registeredScanLogAngleBits`), and Regime III (shared rational bank trajectory driven by
   `k := registeredScanLogCountPrecision p r_step N_ε B_c B_M K`).
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Turing


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingCost
open Matrix GrandDAGScan FixedAngle GrandObserved
open RegisteredScanMass RegisteredScanCleanupLayout
open RegisteredScanController RegisteredScanFiniteSourcePlan
open RegisteredScanExternalEventStep RegisteredScanExternalTranscript
open RegisteredScanDriverLoopTrace RegisteredScanPrimitiveTableBudget GrandDAGTableHostBill
open GrandDAGLookupTableSynthesis GrandDAGTotalHostComplexity RegisteredScan
open GrandDAGUniversalRegisteredScan GrandDAGUniversalHostAndTableSynthesis
open GrandDAGCardinalityPolynomialSynthesis RegisteredScanQuantitativeSchedule
open RegisteredScanPrecisionToComplexity
open GrandDAGMasterComplexityDominance RegisteredScanCompleteG2
open GrandDAGLogarithmicComplexitySynthesis RegisteredScanCanonicalSourceSynthesis
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Logarithmic-Schedule Lower-Level Envelopes & Three-Level Chain -/

/-- Closed-form primitive-table 12-component execution envelope evaluated on the universally
synthesized tables `(synthImageTable G m R, synthPreimageTable m R J lookup, synthProbTable D R B,
synthRatioTable D m B)` at the logarithmic schedules
`k := registeredScanLogCountPrecision p r_step N_ε B_c B_M K`,
`b := registeredScanLogAngleBits p r_step N_ε B_c K`, and
`j := positiveHeightMixingSchedule r_step N_ε B_c K`. -/
def logarithmicPrimitiveEnvelope {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop p r_step N_ε B_c B_M K : ℕ) : TotalExecutionLedger :=
  precisionToComplexityEnvelope m B R J G lookup D C_init C_loop p
    (registeredScanLogCountPrecision p r_step N_ε B_c B_M K)
    (registeredScanLogAngleBits p r_step N_ε B_c K)
    r_step N_ε B_c (K + 1)

/-- Source-independent dimension-only 12-component execution envelope evaluated at the
logarithmic schedules `k := registeredScanLogCountPrecision p r_step N_ε B_c B_M K`,
`b := registeredScanLogAngleBits p r_step N_ε B_c K`, and
`j := positiveHeightMixingSchedule r_step N_ε B_c K`. -/
def logarithmicUniversalEnvelope
    (m B R J C_init C_loop p r_step N_ε B_c B_M K : ℕ) : TotalExecutionLedger :=
  precisionToUniversalEnvelope m B R J C_init C_loop p
    (registeredScanLogCountPrecision p r_step N_ε B_c B_M K)
    (registeredScanLogAngleBits p r_step N_ε B_c K)
    r_step N_ε B_c (K + 1)

/-- Three-level logarithmic-schedule envelope domination chain:
`logarithmicPrimitiveEnvelope ≤ logarithmicUniversalEnvelope ≤ logarithmicExecutionPolyEnvelope`. -/
theorem logarithmic_envelope_three_level_chain {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop p r_step N_ε B_c B_M K : ℕ) :
    let prim_log := logarithmicPrimitiveEnvelope m B R J G lookup D
      C_init C_loop p r_step N_ε B_c B_M K
    let univ_log := logarithmicUniversalEnvelope m B R J
      C_init C_loop p r_step N_ε B_c B_M K
    let poly_log := logarithmicExecutionPolyEnvelope m B R J
      C_init C_loop p r_step N_ε B_c B_M K
    prim_log.Le univ_log ∧
    univ_log.Le poly_log ∧
    prim_log.Le poly_log :=
  precision_envelope_three_level_chain m B R J G lookup D C_init C_loop p
    (registeredScanLogCountPrecision p r_step N_ε B_c B_M K)
    (registeredScanLogAngleBits p r_step N_ε B_c K)
    r_step N_ε B_c (K + 1)

/-! ## Part 2: Complete Positive-Height Logarithmic-Schedule G2 Master Endpoint (`g2_logarithmic_positive_height_master_endpoint`) -/

/-- Complete positive-height (`R + J = p + 1`) G2 master endpoint evaluated at the closed-form
logarithmic schedules `k := registeredScanLogCountPrecision p r_step N_ε B_c B_M K`,
`b := registeredScanLogAngleBits p r_step N_ε B_c K`, and
`j := positiveHeightMixingSchedule r_step N_ε B_c K`:
automatically discharges `hb : 0 < b`, `hb2 : 2 ≤ b`, `hrot`, `hround`, and the shared-rational
compilation precision bound `multiStepTrajectoryCompilationPrecision r_step N_ε B_c B_M K ≤ k`. -/
theorem g2_logarithmic_positive_height_master_endpoint :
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
        (hB : 0 < B) (hcap : R + J = p + 1)
        (_hp : ∀ r : Fin κ, 0 < (D.probability r).2)
        (_hd : ∀ x a : Fin n, 0 < (D.ratio x a).2)
        (C ep er : ℝ) (_hC0 : 0 ≤ C) (_hep : 0 ≤ ep) (_her : 0 ≤ er)
        (_hC : ∀ x a : Fin n, π.prob x / π.prob a ≤ C)
        (_hpe : ∀ r : Fin κ, |D.probabilityValue r - G.probability r| ≤ ep)
        (_hre : ∀ x a : Fin n, |D.ratioValue x a - π.prob x / π.prob a| ≤ er)
        (r_step N_ε B_c B_M K : ℕ) (_hr_step : 1 ≤ r_step)
        (γ c : ℝ) (_hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1)
        (_hN_ε : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
        (_hc0 : 0 ≤ c) (_hcB : c ≤ (2 : ℝ) ^ B_c)
        (_hmass : ∀ x : Fin n, 1 ≤ c * π.prob x)
        (_hstep_r : ∀ x y : Fin n, x ≠ y → SourcePair.survival S r_step x y ≤ 1 - γ)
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
        (ρ : Operator n) (_hρ : IsDensityOperator ρ),
        let j := positiveHeightMixingSchedule r_step N_ε B_c K
        let q := quantitativeMixingSteps N_ε B_c (K + 1)
        let k := registeredScanLogCountPrecision p r_step N_ε B_c B_M K
        let b := registeredScanLogAngleBits p r_step N_ε B_c K
        let hb := pos_registeredScanLogAngleBits p r_step N_ε B_c K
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
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes
          (GrandDAGScan.block image pre).nodes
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
        let U_log := logarithmicHostScalePoly m B R J p r_step N_ε B_c B_M K
        let c_roll := fullSourceRollingCost imageT preT probT ratioT k b
        let env_log := logarithmicExecutionPolyEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K
        -- (1) Schedule, shared-rational compilation precision bridge, field recovery & TableBlock.toData lowering
        (j = N_ε * (B_c + 2 * (K + 1)) * r_step ∧
          1 ≤ j ∧
          2 ≤ b ∧
          multiStepTrajectoryCompilationPrecision r_step N_ε B_c B_M K ≤ k ∧
          (j : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
          Real.sqrt (c * (1 - γ) ^ q) ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
          GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio = D ∧
          imageT.nodes ≤ synthImageNodePoly m R ∧
          preT.nodes ≤ synthPreimageNodePoly m R J ∧
          probT.nodes ≤ synthProbNodePoly R B ∧
          ratioT.nodes ≤ synthRatioNodePoly m B ∧
          W' = RegisteredScanPartialCleanup.word g image pre b hb hcap ∧
          prog = RegisteredScanReturned.repeatedProgram g image pre b hb hcap j ∧
          ch.map = (RegisteredScanReturned.repeatedChannel g image pre b hb hcap j).map ∧
          stateDenote W' ws V (initial j) = prog) ∧
        -- (2) Logarithmic-schedule descriptor, host scale, rolling cost, width, gate & budget bounds
        (primitiveDescriptorBill imageT preT probT ratioT ≤ env_log.descriptorBits ∧
          primitiveDescriptorBill imageT preT probT ratioT ≤ U ∧
          U ≤ U_log ∧
          slots p ≤ U_log ∧
          c_roll.workSteps ≤ 20000 * U_log ^ 4 ∧
          c_roll.bitTraffic ≤ 51200200000 * U_log ^ 8 ∧
          c_roll.peakLiveBits ≤ 12300000000000 * U_log ^ 8 ∧
          L ≤ env_log.layoutWidth ∧
          W'.length ≤ env_log.wordGates ∧
          B_loop ≤ env_log.driverLoopBudgetBits ∧
          B_emit ≤ env_log.initialEmitBudgetBits ∧
          B_loop ≤ B_emit) ∧
        -- (3) Paid TM0 initial plan emission to the first external event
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
        -- (4) Direct 12-component logarithmic-polynomial ledger domination, bounded TM0 runs & DenoteUnfolds
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr,
          RegisteredScanDriverLoopTrace.FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
          ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
          tr ∈ observedTraces 1 prog ψ →
          (actualExecutionLedger κ imageT image preT pre probT prob ratioT ratio
            k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr).Le env_log ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            env_log.initialEmitTM0Steps env_log.initialEmitTM0Steps ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * env_log.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * env_log.driverLoopBudgetBits ^ 3) ∧
          ExternalTranscriptRunsBounded MG MM C_loop env_log.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          RegisteredScanControllerStorage.Shape W' ws V j stFinal ∧
          eventStateDenote W' ws V ev₀ st₀ = prog ∧
          DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal) ∧
          k₀ + totalSteps + stateBudget W' ws V stFinal ≤ stateBudget W' ws V (initial j) ∧
          k₀ + totalSteps ≤ env_log.transcriptControllerSteps ∧
          ∃ executedRepeats : ℕ,
            executedRepeats + stateRepeatFuel stFinal = j ∧
            (evFinal = .finish →
              executedRepeats = j ∧
              stFinal = .finished ∧
              eventStateDenote W' ws V evFinal stFinal = .halt false ∧
              DenoteUnfolds prog fbs (.halt false))) ∧
        -- (5) End-to-end 2^(-K) quantum density convergence and path trace bounds
        (observedWellFormed prog ∧
          (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
            tr.queries = 0 ∧
            tr.gates ≤ env_log.quantumGates ∧
            tr.measurements ≤ env_log.quantumMeasurements) ∧
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, hG2⟩ :=
    g2_complete_positive_height_cardinality_and_precision_endpoint
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, ?_⟩
  intro m B R J p n κ S G π P D hN hR hprob_lt hratio_lt
    hB hcap hp hd C ep er hC0 hep her hC hpe hre
    r_step N_ε B_c B_M K hr_step γ c hγ0 hγ1 hN_ε hc0 hcB hmass hstep_r
    hepb herb ρ hρ
  dsimp only
  let j := positiveHeightMixingSchedule r_step N_ε B_c K
  let k := registeredScanLogCountPrecision p r_step N_ε B_c B_M K
  let b := registeredScanLogAngleBits p r_step N_ε B_c K
  let hb := pos_registeredScanLogAngleBits p r_step N_ε B_c K
  have hb2 : 2 ≤ b := two_le_registeredScanLogAngleBits p r_step N_ε B_c K
  have hrot := registeredScanLogAngleBits_rot_budget p r_step N_ε B_c K
  have hκ : 0 < κ := grandRepresentation_pos G
  have hj_pos : 1 ≤ j := one_le_positiveHeightMixingSchedule hr_step hγ0 hN_ε B_c K
  have hround := registeredScanLogCountPrecision_rounding_budget
    hκ hR hcap r_step N_ε B_c B_M K hj_pos
  have hk_shared :=
    multiStepTrajectoryCompilationPrecision_le_registeredScanLogCountPrecision
      p r_step N_ε B_c B_M K
  have hstep_err :=
    registeredScanLogCountPrecision_step_error_budget p r_step N_ε B_c B_M K
  have hInst := hG2 G π P D hN hR hprob_lt hratio_lt
    k hB hcap hp hd C ep er hC0 hep her hC hpe hre
    b hb hb2 r_step N_ε B_c K hr_step γ c hγ0 hγ1 hN_ε hc0 hcB hmass hstep_r
    hrot hepb herb hround ρ hρ
  dsimp only at hInst
  obtain ⟨⟨hj_eq, hj_pos', hsqrt, hfields, himg, hpre, hprob, hratio, hW', hprog, hch, hstate⟩,
    h2, h3, h4, h5⟩ := hInst
  exact ⟨⟨hj_eq, hj_pos', hb2, hk_shared, hstep_err, hsqrt, hfields, himg, hpre, hprob, hratio,
      hW', hprog, hch, hstate⟩,
    h2, h3, h4, h5⟩

/-! ## Part 3: Unconditional Logarithmic-Schedule Master Endpoints for Canonical Sources -/

/-- Unconditional logarithmic-schedule complete G2 master endpoint for `uniformCoalescingSource n`:
evaluates at `k := registeredScanLogCountPrecision p 1 1 B_c B_M K`,
`b := registeredScanLogAngleBits p 1 1 B_c K`, and
`j := positiveHeightMixingSchedule 1 1 B_c K`, automatically discharging all precision,
angle, rounding, and numerical error hypotheses (`hb`, `hb2`, `hrot`, `hround`, `hepb`, `herb`). -/
theorem uniformCoalescingSource_logarithmic_master_endpoint :
    ∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop ∧
      ∀ {n m B R J p : ℕ}
        (_hN : n + 1 ≤ 2 ^ m) (_hR : n + 1 ≤ 2 ^ R) (hJ : n + 1 ≤ 2 ^ J)
        (_hB_lt : n + 1 < 2 ^ B)
        (hB : 0 < B) (hcap : R + J = p + 1)
        (B_c B_M K : ℕ) (_hcB : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ B_c)
        (ρ : Operator (n + 1)) (_hρ : IsDensityOperator ρ),
        let G := uniformCoalescingGrandRep n
        let π := uniformCoalescingLaw n
        let P := coalescingWeightedSlots n J hJ
        let D := uniformCoalescingFields n
        let j := positiveHeightMixingSchedule 1 1 B_c K
        let k := registeredScanLogCountPrecision p 1 1 B_c B_M K
        let b := registeredScanLogAngleBits p 1 1 B_c K
        let hb := pos_registeredScanLogAngleBits p 1 1 B_c K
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
        let g := RegisteredScanSourceBank.leafArray (n + 1) pre prob ratio k hB hcap
        let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes
          (GrandDAGScan.block image pre).nodes
        let W' := partialCleanupWordFromTables (n + 1) imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let ws := GrandObserved.seedWires e
        let V := GrandReturned.swapWord e
        let prog := RegisteredScan.repeatedProgramFromTables
          (n + 1) imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let ch := RegisteredScan.repeatedChannelFromTables
          (n + 1) imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let I := RegisteredScanObserved.inputFrame g image pre b hb (n + 1)
        let Y := ch.map (I * ρ * I.conjTranspose)
        let U_log := logarithmicHostScalePoly m B R J p 1 1 B_c B_M K
        let c_roll := fullSourceRollingCost imageT preT probT ratioT k b
        let env_log := logarithmicExecutionPolyEnvelope m B R J C_init C_loop p 1 1 B_c B_M K
        (j = B_c + 2 * (K + 1) ∧
          multiStepTrajectoryCompilationPrecision 1 1 B_c B_M K ≤ k ∧
          (j : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
          GrandDAGCounts.fields (b := m) (B := B) (R := R) (n + 1) (n + 1) prob ratio = D ∧
          imageT.nodes ≤ synthImageNodePoly m R ∧
          preT.nodes ≤ synthPreimageNodePoly m R J ∧
          probT.nodes ≤ synthProbNodePoly R B ∧
          ratioT.nodes ≤ synthRatioNodePoly m B ∧
          c_roll.workSteps ≤ 20000 * U_log ^ 4 ∧
          c_roll.bitTraffic ≤ 51200200000 * U_log ^ 8 ∧
          c_roll.peakLiveBits ≤ 12300000000000 * U_log ^ 8 ∧
          L ≤ env_log.layoutWidth ∧
          W'.length ≤ env_log.wordGates) ∧
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr,
          RegisteredScanDriverLoopTrace.FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
          ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
          tr ∈ observedTraces 1 prog ψ →
          (actualExecutionLedger (n + 1) imageT image preT pre probT prob ratioT ratio
            k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr).Le env_log ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            env_log.initialEmitTM0Steps env_log.initialEmitTM0Steps ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * env_log.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * env_log.driverLoopBudgetBits ^ 3) ∧
          ExternalTranscriptRunsBounded MG MM C_loop env_log.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal)) ∧
        (observedWellFormed prog ∧
          (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
            tr.queries = 0 ∧
            tr.gates ≤ env_log.quantumGates ∧
            tr.measurements ≤ env_log.quantumMeasurements) ∧
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, hLog⟩ :=
    g2_logarithmic_positive_height_master_endpoint
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, ?_⟩
  intro n m B R J p hN hR hJ hB_lt hB hcap B_c B_M K hcB ρ hρ
  dsimp only
  have hlt := uniformCoalescingFields_lt_two_pow n hB_lt
  have hden := uniformCoalescingFields_den_pos n
  have hexact := uniformCoalescingFields_exact_zero_error n
  have hC : ∀ x a : Fin (n + 1),
      (uniformCoalescingLaw n).prob x / (uniformCoalescingLaw n).prob a ≤ 1 := by
    intro x a
    have hpos : (uniformCoalescingLaw n).prob a ≠ 0 :=
      ne_of_gt ((uniformCoalescingLaw n).positive a)
    have hprob : (uniformCoalescingLaw n).prob x = (uniformCoalescingLaw n).prob a := rfl
    rw [hprob, div_self hpos]
  have hmass : ∀ x : Fin (n + 1), 1 ≤ ((n + 1 : ℕ) : ℝ) * (uniformCoalescingLaw n).prob x := by
    intro x
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    change 1 ≤ ((n + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ))
    rw [mul_one_div_cancel hn]
  have hInst := hLog
    (uniformCoalescingGrandRep n) (uniformCoalescingLaw n)
    (coalescingWeightedSlots n J hJ) (uniformCoalescingFields n)
    hN hR hlt.1 hlt.2 hB hcap hden.1 hden.2
    1 0 0 (by norm_num) le_rfl le_rfl hC hexact.1 hexact.2
    1 1 B_c B_M K le_rfl 1 ((n + 1 : ℕ) : ℝ)
    (by norm_num) le_rfl (by norm_num) (by positivity) hcB hmass
    (fun x y _ => uniformCoalescingSource_survival_one_le n x y)
    (by positivity) (by positivity) ρ hρ
  dsimp only at hInst
  obtain ⟨⟨hj_eq, _, _, hk_sh, hstep_err, _, hfields, himg, hpre, hprob, hratio, _⟩,
    ⟨_, _, _, _, hwork, htraff, hpeak, hL, hW, _⟩,
    _, hTrans, hConv⟩ := hInst
  refine ⟨⟨by omega, hk_sh, hstep_err, hfields, himg, hpre, hprob, hratio,
      hwork, htraff, hpeak, hL, hW⟩,
    fun k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace => ?_,
    hConv⟩
  obtain ⟨hLe, hRunInit, hRunML, hTrB, _, _, hUnf, _⟩ :=
    hTrans k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace
  exact ⟨hLe, hRunInit, hRunML, hTrB, hUnf⟩

/-- Unconditional logarithmic-schedule complete G2 master endpoint for
`swapRefreshSource3 num den hnum hle` (`n = 3`, `κ = 3 + 3 = 6`, `r_step = 1`, `N_ε = den`,
`B_c = 2`, `C = 1`, `ep = 0`, `er = 0`, `c = 3`):
evaluates at `k := registeredScanLogCountPrecision p 1 den 2 B_M K`,
`b := registeredScanLogAngleBits p 1 den 2 K`, and
`j := positiveHeightMixingSchedule 1 den 2 K`, automatically discharging all precision,
angle, rounding, and numerical error hypotheses (`hb`, `hb2`, `hrot`, `hround`, `hepb`, `herb`). -/
theorem swapRefreshSource3_logarithmic_master_endpoint :
    ∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop ∧
      ∀ {m B R J p num den B_M K : ℕ}
        (hnum : 0 < num) (hle : num ≤ den)
        (_hm : 2 ≤ m) (_hR3 : 3 ≤ R) (hJ2 : 2 ≤ J)
        (_hB_lt : 3 * den < 2 ^ B)
        (hB : 0 < B) (hcap : R + J = p + 1)
        (ρ : Operator 3) (_hρ : IsDensityOperator ρ),
        let hJ : 3 ≤ 2 ^ J :=
          (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hJ2)
        let G := swapRefreshGrandRep3 num den hnum hle
        let π := swapRefreshLaw3 num den hnum hle
        let P := swapRefreshWeightedSlots3 num den hnum hle hJ
        let D := swapRefreshFields3 num den
        let j := positiveHeightMixingSchedule 1 den 2 K
        let k := registeredScanLogCountPrecision p 1 den 2 B_M K
        let b := registeredScanLogAngleBits p 1 den 2 K
        let hb := pos_registeredScanLogAngleBits p 1 den 2 K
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
        let g := RegisteredScanSourceBank.leafArray (3 + 3) pre prob ratio k hB hcap
        let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes
          (GrandDAGScan.block image pre).nodes
        let W' := partialCleanupWordFromTables (3 + 3) imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let ws := GrandObserved.seedWires e
        let V := GrandReturned.swapWord e
        let prog := RegisteredScan.repeatedProgramFromTables
          (3 + 3) imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let ch := RegisteredScan.repeatedChannelFromTables
          (3 + 3) imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let I := RegisteredScanObserved.inputFrame g image pre b hb 3
        let Y := ch.map (I * ρ * I.conjTranspose)
        let U_log := logarithmicHostScalePoly m B R J p 1 den 2 B_M K
        let c_roll := fullSourceRollingCost imageT preT probT ratioT k b
        let env_log := logarithmicExecutionPolyEnvelope m B R J C_init C_loop p 1 den 2 B_M K
        (j = den * (2 + 2 * (K + 1)) ∧
          multiStepTrajectoryCompilationPrecision 1 den 2 B_M K ≤ k ∧
          (j : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
          GrandDAGCounts.fields (b := m) (B := B) (R := R) 3 (3 + 3) prob ratio = D ∧
          imageT.nodes ≤ synthImageNodePoly m R ∧
          preT.nodes ≤ synthPreimageNodePoly m R J ∧
          probT.nodes ≤ synthProbNodePoly R B ∧
          ratioT.nodes ≤ synthRatioNodePoly m B ∧
          c_roll.workSteps ≤ 20000 * U_log ^ 4 ∧
          c_roll.bitTraffic ≤ 51200200000 * U_log ^ 8 ∧
          c_roll.peakLiveBits ≤ 12300000000000 * U_log ^ 8 ∧
          L ≤ env_log.layoutWidth ∧
          W'.length ≤ env_log.wordGates) ∧
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr,
          RegisteredScanDriverLoopTrace.FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
          ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
          tr ∈ observedTraces 1 prog ψ →
          (actualExecutionLedger (3 + 3) imageT image preT pre probT prob ratioT ratio
            k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr).Le env_log ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            env_log.initialEmitTM0Steps env_log.initialEmitTM0Steps ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * env_log.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * env_log.driverLoopBudgetBits ^ 3) ∧
          ExternalTranscriptRunsBounded MG MM C_loop env_log.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal)) ∧
        (observedWellFormed prog ∧
          (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
            tr.queries = 0 ∧
            tr.gates ≤ env_log.quantumGates ∧
            tr.measurements ≤ env_log.quantumMeasurements) ∧
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, hLog⟩ :=
    g2_logarithmic_positive_height_master_endpoint
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, ?_⟩
  intro m B R J p num den B_M K hnum hle hm hR3 hJ2 hB_lt hB hcap ρ hρ
  dsimp only
  have hN : 3 ≤ 2 ^ m :=
    (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hm)
  have hR : 3 + 3 ≤ 2 ^ R :=
    (by decide : 6 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) hR3)
  have hJ : 3 ≤ 2 ^ J :=
    (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hJ2)
  have hlt := swapRefreshFields3_lt_two_pow num den hnum hle hB_lt
  have hden := swapRefreshFields3_den_pos num den hnum hle
  have hexact := swapRefreshFields3_exact_zero_error num den hnum hle
  have hden_pos : 0 < den := lt_of_lt_of_le hnum hle
  have hdenR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden_pos)
  have hN_ε : (1 : ℝ) ≤ (den : ℝ) * ((num : ℝ) / (den : ℝ)) := by
    rw [mul_div_cancel₀ _ hdenR]
    exact_mod_cast hnum
  have hC : ∀ x a : Fin 3,
      (swapRefreshLaw3 num den hnum hle).prob x /
        (swapRefreshLaw3 num den hnum hle).prob a ≤ 1 := by
    intro x a
    norm_num [swapRefreshLaw3, refreshLaw, twoWayLaw, swapLaw3]
  have hmass : ∀ x : Fin 3, 1 ≤ (3 : ℝ) * (swapRefreshLaw3 num den hnum hle).prob x := by
    intro x
    norm_num [swapRefreshLaw3, refreshLaw, twoWayLaw, swapLaw3]
  have hInst := hLog
    (swapRefreshGrandRep3 num den hnum hle)
    (swapRefreshLaw3 num den hnum hle)
    (swapRefreshWeightedSlots3 num den hnum hle hJ)
    (swapRefreshFields3 num den)
    hN hR hlt.1 hlt.2 hB hcap hden.1 hden.2
    1 0 0 (by norm_num) le_rfl le_rfl hC hexact.1 hexact.2
    1 den 2 B_M K le_rfl
    ((num : ℝ) / (den : ℝ)) 3
    (rat_div_nonneg num den) (rat_div_le_one num den hle)
    hN_ε (by norm_num) (by norm_num) hmass
    (fun x y _ => swapRefreshSource3_survival_one_le num den hnum hle x y)
    (by positivity) (by positivity) ρ hρ
  dsimp only at hInst
  obtain ⟨⟨hj_eq, _, _, hk_sh, hstep_err, _, hfields, himg, hpre, hprob, hratio, _⟩,
    ⟨_, _, _, _, hwork, htraff, hpeak, hL, hW, _⟩,
    _, hTrans, hConv⟩ := hInst
  refine ⟨⟨by omega, hk_sh, hstep_err, hfields, himg, hpre, hprob, hratio,
      hwork, htraff, hpeak, hL, hW⟩,
    fun k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace => ?_,
    hConv⟩
  obtain ⟨hLe, hRunInit, hRunML, hTrB, _, _, hUnf, _⟩ :=
    hTrans k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace
  exact ⟨hLe, hRunInit, hRunML, hTrB, hUnf⟩

/-! ## Part 4: Three-Regime Logarithmic-Schedule Grand Synthesis (`g2_logarithmic_three_regime_master_synthesis`) -/

/-- Top-level three-regime G2 logarithmic-schedule master synthesis theorem uniting:
- **Regime I (`H = 0`)**: `g2_complete_height_zero_cardinality_and_precision_endpoint`
  (`W.length ≤ cardinalitySingletonGatePoly m`, `Wt.length ≤ t * cardinalitySingletonGatePoly m`,
  factored node bounds `synthImageNodePoly m 0`, `synthPreimageNodePoly m 0 0`, and
  `(1 / 2 : ℝ) ^ K` multi-step Doeblin density convergence),
- **Regime II (`H > 0`)**: `g2_logarithmic_positive_height_master_endpoint` at
  `k := registeredScanLogCountPrecision p r_step N_ε B_c B_M K`,
  `b := registeredScanLogAngleBits p r_step N_ε B_c K`, and
  `j := positiveHeightMixingSchedule r_step N_ε B_c K` (no external `k`, `b`, `hb`, `hb2`,
  `hrot`, or `hround` hypotheses; 12-component `(actualExecutionLedger ...).Le env_log`
  domination, bounded raw TM0 transcript execution, rolling-table construction bounds in `U_log`,
  and `(1 / 2 : ℝ) ^ K` multi-step Doeblin density convergence), and
- **Regime III (Shared Rational Bank Trajectory)**: `sharedRationalMultiStepTrajectoryPrecision_synthesis`
  driven directly by `k := registeredScanLogCountPrecision p r_step N_ε B_c B_M K` (automatically
  discharging `multiStepTrajectoryCompilationPrecision r_step N_ε B_c B_M K ≤ k`). -/
theorem g2_logarithmic_three_regime_master_synthesis :
    -- Regime I (H = 0): cardinality-polynomial & multi-step Doeblin singleton synthesis
    (∀ {n m L : ℕ} {S : CouplingSource (Fin n)}
      (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1) (_hN : n ≤ 2 ^ m)
      (e : GrandDAGWord.Wires m 0 0 (synthPreimageBlock m 0 0 P.lookup).nodes
        (GrandDAGScan.block (synthImageBlock G m 0) (synthPreimageBlock m 0 0 P.lookup)).nodes ↪ Fin L)
      (π : StationaryLaw S) (bg : Reg L)
      (r_step N_ε B_c K : ℕ) (_hr_step : 1 ≤ r_step)
      (γ c : ℝ) (_hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1)
      (_hN_ε : (1 : ℝ) ≤ (N_ε : ℝ) * γ) (_hc0 : 0 ≤ c) (_hcB : c ≤ (2 : ℝ) ^ B_c)
      (_hmass : ∀ x : Fin n, 1 ≤ c * π.prob x)
      (_hstep_r : ∀ x y : Fin n, x ≠ y → SourcePair.survival S r_step x y ≤ 1 - γ)
      (ρ : Operator n) (_hρ : IsDensityOperator ρ),
      let t := multiStepQuantitativeMixingSteps r_step N_ε B_c K
      let imageT := synthImageTable G m 0
      let image := synthImageBlock G m 0
      let preT := synthPreimageTable m 0 0 P.lookup
      let pre := synthPreimageBlock m 0 0 P.lookup
      let himage := matches_synthImageTable G m 0
      let hpre := matches_synthPreimageTable m 0 0 P.lookup
      let W := GrandSingletonTableEndpoint.wordFromTables imageT image preT pre e himage hpre
      let Wt := GrandSingletonTableEndpoint.repeatedWordFromTables imageT image preT pre e himage hpre t
      let chan := GrandSingletonTableEndpoint.repeatedChannelFromTables imageT image preT pre e himage hpre t
      let Y := chan.map (GrandSingletonWord.embed image pre e bg ρ)
      imageT.nodes ≤ synthImageNodePoly m 0 ∧
      preT.nodes ≤ synthPreimageNodePoly m 0 0 ∧
      W.length ≤ cardinalitySingletonGatePoly m ∧
      Wt.length ≤ t * cardinalitySingletonGatePoly m ∧
      IsDensityOperator Y ∧
      Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤
        (1 / 2 : ℝ) ^ K) ∧
    -- Regime II (H > 0): logarithmic-schedule registered-scan master synthesis
    (∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop ∧
      ∀ {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S κ) (π : StationaryLaw S)
        (P : WeightedGrandSlots G (2 ^ J)) (D : GrandNumericalFields n κ)
        (_hN : n ≤ 2 ^ m) (_hR : κ ≤ 2 ^ R)
        (_hprob_lt : ∀ r : Fin κ, (D.probability r).1 < 2 ^ B ∧ (D.probability r).2 < 2 ^ B)
        (_hratio_lt : ∀ x a : Fin n, (D.ratio x a).1 < 2 ^ B ∧ (D.ratio x a).2 < 2 ^ B)
        (hB : 0 < B) (hcap : R + J = p + 1)
        (_hp : ∀ r : Fin κ, 0 < (D.probability r).2)
        (_hd : ∀ x a : Fin n, 0 < (D.ratio x a).2)
        (C ep er : ℝ) (_hC0 : 0 ≤ C) (_hep : 0 ≤ ep) (_her : 0 ≤ er)
        (_hC : ∀ x a : Fin n, π.prob x / π.prob a ≤ C)
        (_hpe : ∀ r : Fin κ, |D.probabilityValue r - G.probability r| ≤ ep)
        (_hre : ∀ x a : Fin n, |D.ratioValue x a - π.prob x / π.prob a| ≤ er)
        (r_step N_ε B_c B_M K : ℕ) (_hr_step : 1 ≤ r_step)
        (γ c : ℝ) (_hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1)
        (_hN_ε : (1 : ℝ) ≤ (N_ε : ℝ) * γ) (_hc0 : 0 ≤ c) (_hcB : c ≤ (2 : ℝ) ^ B_c)
        (_hmass : ∀ x : Fin n, 1 ≤ c * π.prob x)
        (_hstep_r : ∀ x y : Fin n, x ≠ y → SourcePair.survival S r_step x y ≤ 1 - γ)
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
        (ρ : Operator n) (_hρ : IsDensityOperator ρ),
        let j := positiveHeightMixingSchedule r_step N_ε B_c K
        let k := registeredScanLogCountPrecision p r_step N_ε B_c B_M K
        let b := registeredScanLogAngleBits p r_step N_ε B_c K
        let hb := pos_registeredScanLogAngleBits p r_step N_ε B_c K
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
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes
          (GrandDAGScan.block image pre).nodes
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
        let U_log := logarithmicHostScalePoly m B R J p r_step N_ε B_c B_M K
        let c_roll := fullSourceRollingCost imageT preT probT ratioT k b
        let env_log := logarithmicExecutionPolyEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K
        c_roll.workSteps ≤ 20000 * U_log ^ 4 ∧
        c_roll.bitTraffic ≤ 51200200000 * U_log ^ 8 ∧
        c_roll.peakLiveBits ≤ 12300000000000 * U_log ^ 8 ∧
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr,
          RegisteredScanDriverLoopTrace.FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
          ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
          tr ∈ observedTraces 1 prog ψ →
          (actualExecutionLedger κ imageT image preT pre probT prob ratioT ratio
            k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr).Le env_log ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            env_log.initialEmitTM0Steps env_log.initialEmitTM0Steps ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * env_log.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * env_log.driverLoopBudgetBits ^ 3) ∧
          ExternalTranscriptRunsBounded MG MM C_loop env_log.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal) ∧
        IsDensityOperator Y ∧
        Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ (1 / 2 : ℝ) ^ K) ∧
    -- Regime III: Shared rational bank trajectory driven by registeredScanLogCountPrecision
    (∀ {n D_dim : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
      (_hCP : CompletelyPositive (weightedMap S π))
      (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
      (_hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
      (_hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
      (p r_step N_ε B_c B_M K : ℕ)
      (T : RoundedTargets n)
      (_hT : compileTargets n C P (registeredScanLogCountPrecision p r_step N_ε B_c B_M K) = some T)
      (s q : ℕ)
      (_hq : sharedFullBankSelectorBits n T.registerBits
        (registeredScanLogCountPrecision p r_step N_ε B_c B_M K) ≤ q)
      (_hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q) (_hn_s : n ≤ 2 ^ s)
      (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
      (_hchk : ∀ x : Fin n,
        compileCheckedBlock T (registeredScanLogCountPrecision p r_step N_ε B_c B_M K) x =
          some (checked x))
      {γ C_dom : ℝ} (_hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1)
      (_hstep_r : ∀ x y : Fin n, x ≠ y → SourcePair.survival S r_step x y ≤ 1 - γ)
      (_hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ) (_hC0 : 0 ≤ C_dom) (_hCB : C_dom ≤ (2 : ℝ) ^ B_c)
      (_hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x)
      (A : Operator n) (_hA : A.PosSemidef) (_htr : Matrix.trace A = 1)
      (Enc : Operator n →ₗ[ℂ] Operator D_dim)
      (_hEnc : ∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
      (Φ_step : Operator D_dim →ₗ[ℂ] Operator D_dim)
      (_hcontract : ∀ X : Operator D_dim, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
      (δ_step : ℝ)
      (_hlocal : ∀ m : ℕ,
        Matrix.traceNorm
            (Φ_step (Enc (((weightedLift S π)^[m]) A)) -
              Enc (((weightedLift S π)^[m + 1]) A)) / 2 ≤
          δ_step)
      (_hδ_step :
        δ_step ≤
          (2 : ℝ) ^ B_M *
            (1 / (2 : ℝ) ^ (registeredScanLogCountPrecision p r_step N_ε B_c B_M K + 2))),
      let r := T.registerBits
      let w := allStatesBankWord s r q checked
      let t := multiStepQuantitativeMixingSteps r_step N_ε B_c (K + 1)
      QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
      GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
        n * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q) ∧
      Matrix.traceNorm (((weightedLift S π)^[t]) A - sourceTarget π) / 2 +
          (t : ℝ) * δ_step ≤
        (1 / 2 : ℝ) ^ K ∧
      Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
        (1 / 2 : ℝ) ^ K) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n m L S G P hN e π bg r_step N_ε B_c K hr_step γ c hγ0 hγ1 hN_ε hc0 hcB hmass hstep_r ρ hρ
    have h1 := g2_complete_height_zero_cardinality_and_precision_endpoint
      G P hN e π bg r_step N_ε B_c K hr_step γ c hγ0 hγ1 hN_ε hc0 hcB hmass hstep_r ρ hρ
    exact ⟨h1.2.1.1, h1.2.1.2.1, h1.2.2.1.2.2.2.1, h1.2.2.1.2.2.2.2.1,
      h1.2.2.2.1, h1.2.2.2.2.2.1⟩
  · obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
      hC_init, hC_loop, hLog⟩ :=
      g2_logarithmic_positive_height_master_endpoint
    refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
      hC_init, hC_loop, ?_⟩
    intro m B R J p n κ S G π P D hN hR hprob_lt hratio_lt
      hB hcap hp hd C ep er hC0 hep her hC hpe hre
      r_step N_ε B_c B_M K hr_step γ c hγ0 hγ1 hN_ε hc0 hcB hmass hstep_r
      hepb herb ρ hρ
    have h2 := hLog G π P D hN hR hprob_lt hratio_lt
      hB hcap hp hd C ep er hC0 hep her hC hpe hre
      r_step N_ε B_c B_M K hr_step γ c hγ0 hγ1 hN_ε hc0 hcB hmass hstep_r
      hepb herb ρ hρ
    refine ⟨h2.2.1.2.2.2.2.1, h2.2.1.2.2.2.2.2.1, h2.2.1.2.2.2.2.2.2.1, ?_,
      h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2⟩
    intro k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace
    have htr2 := h2.2.2.2.1 k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace
    exact ⟨htr2.1, htr2.2.1, htr2.2.2.1, htr2.2.2.2.1⟩
  · intro n D_dim S π hCP C P hC hP p r_step N_ε B_c B_M K T hT
      s q hq hs hn_s checked hchk γ C_dom hγ0 hγ1 hstep_r hN hC0 hCB hmass
      A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
    have hk :=
      multiStepTrajectoryCompilationPrecision_le_registeredScanLogCountPrecision
        p r_step N_ε B_c B_M K
    have h3 := sharedRationalMultiStepTrajectoryPrecision_synthesis (R := Unit)
      S π hCP C P hC hP hk T hT s q hq hs hn_s checked hchk
      hγ0 hγ1 hstep_r hN hC0 hCB hmass A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
    exact ⟨h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.2.2⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis
  (logarithmicPrimitiveEnvelope
   logarithmicUniversalEnvelope
   logarithmic_envelope_three_level_chain
   g2_logarithmic_positive_height_master_endpoint
   uniformCoalescingSource_logarithmic_master_endpoint
   swapRefreshSource3_logarithmic_master_endpoint
   g2_logarithmic_three_regime_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis
  (logarithmicPrimitiveEnvelope
   logarithmicUniversalEnvelope
   logarithmic_envelope_three_level_chain
   g2_logarithmic_positive_height_master_endpoint
   uniformCoalescingSource_logarithmic_master_endpoint
   swapRefreshSource3_logarithmic_master_endpoint
   g2_logarithmic_three_regime_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis
  (logarithmicPrimitiveEnvelope
   logarithmicUniversalEnvelope
   logarithmic_envelope_three_level_chain
   g2_logarithmic_positive_height_master_endpoint
   uniformCoalescingSource_logarithmic_master_endpoint
   swapRefreshSource3_logarithmic_master_endpoint
   g2_logarithmic_three_regime_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
