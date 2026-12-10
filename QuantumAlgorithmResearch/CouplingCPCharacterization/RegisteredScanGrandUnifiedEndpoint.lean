import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanCompleteMasterSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGLogarithmicDegreeDominance
import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalPoincareAndErgodicBridge
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralCesaroMixingAndProjectorSynthesis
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
# Grand Unified G1 + G2 Endpoint: CP Characterization, Six-Level Logarithmic/Bivariate Degree Dominance, Shared-Register Rational KMS/Poincaré Synthesis & Von Neumann Cesàro Ergodic Telescoping

This module unites all four Wave 14 tracks together with the foundational G1 algebraic and
phase-lattice characterization into the top-level grand unified endpoint for
`CouplingCPCharacterization`:
1. **Part 1 — Unified Cesàro, Poincaré & Six-Level Degree Positive-Height Endpoint
   (`g2_cesaro_poincare_and_six_level_degree_endpoint`)**:
   Combines `g2_asymptotic_degree_positive_height_endpoint` (`RegisteredScanCompleteMasterSynthesis`),
   `logarithmic_degree_dominance_total_execution_endpoint` (`GrandDAGLogarithmicDegreeDominance`),
   and `general_cesaro_mixing_and_projector_master_synthesis`
   (`GeneralCesaroMixingAndProjectorSynthesis`) with Doeblin-refresh Poincaré / $L^2(\pi)$ variance /
   pure-phase Frobenius contraction.
2. **Part 2 — Canonical Coalescing Source Cesàro, Stationary-Projector & Six-Level Degree Grand
   Endpoint (`uniformCoalescingSource_cesaro_and_degree_grand_endpoint`)**:
   Combines `uniformCoalescingSource_asymptotic_master_endpoint`,
   `weightedLift_coalescingSource_eq_stationaryProjector`, `cesaroLift_coalescingSource`, and
   `cesaroLift_sub_weightedLift_cesaroLift`.
3. **Part 3 — Canonical Swap-Refresh Cesàro, Poincaré, Variance-Contraction & Shared-Rational KMS
   Grand Endpoint (`swapRefreshSource3_cesaro_poincare_and_kms_grand_endpoint`)**:
   Combines `swapRefreshSource3_asymptotic_and_poincare_master_endpoint`,
   `sharedRationalRefreshSwap3_poincare_and_kms_synthesis`, and
   `cesaroLift_refreshSource_phaseDeviation`.
4. **Part 4 — Flagship Five-Pillar G1 + G2 Grand Unified Endpoint
   (`coupling_cp_characterization_and_registered_scan_grand_unified_endpoint`)**:
   Unites:
   - **Pillar 1 (G1 Algebraic & Phase-Lattice Characterization)**: `general_channel_endpoint` and
     `general_cp_unique_pure_iff` (CP iff reshuffled matrix PSD; unique pure qsample iff
     `phaseLattice S o = ⊤`),
   - **Pillar 2 (G2 Height-Zero `H = 0` Regime)**:
     `g2_complete_height_zero_cardinality_and_precision_endpoint` (`cardinalitySingletonGatePoly m`
     gates and `(1 / 2 : ℝ) ^ K` half-trace distance),
   - **Pillar 3 (G2 Positive-Height `H > 0` Six-Level Logarithmic & Bivariate Degree Regime)**:
     `logarithmic_degree_dominance_total_execution_endpoint`
     (`actual ≤ prim_log ≤ univ_log ≤ env_log ≤ asymp_log ≤ bivar_log`, bounded raw TM0 transcript
     execution, and `(1 / 2 : ℝ) ^ K` half-trace distance),
   - **Pillar 4 (Shared-Register Rational Compilation, Poincaré Spectral Gap & Multi-Step KMS
     Trajectory)**: `sharedRationalRefreshPoincareAndKMS_master_synthesis`,
   - **Pillar 5 (Stationary Rank-1 Projector & Von Neumann Cesàro Ergodic Telescoping)**:
     `general_cesaro_mixing_and_projector_master_synthesis`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanGrandUnifiedEndpoint

set_option autoImplicit false
set_option maxHeartbeats 3000000

open Turing


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel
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
open RegisteredScanPrecisionToComplexity GrandDAGMasterComplexityDominance
open RegisteredScanCompleteG2 GrandDAGLogarithmicComplexitySynthesis
open RegisteredScanCanonicalSourceSynthesis GrandDAGAsymptoticDegreeSynthesis
open RegisteredScanLogarithmicMasterSynthesis GrandDAGLogarithmicDegreeDominance
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Unified Cesàro, Poincaré & Six-Level Degree Positive-Height Endpoint (`g2_cesaro_poincare_and_six_level_degree_endpoint`) -/

/-- Unified parameter-free positive-height G2 endpoint combining:
1. `g2_asymptotic_degree_positive_height_endpoint` (`RegisteredScanCompleteMasterSynthesis`),
2. `logarithmic_degree_dominance_total_execution_endpoint` (`GrandDAGLogarithmicDegreeDominance`)
   including bivariate host-scale dominance `U ≤ U_log ≤ U_bivar` and rolling-table construction
   costs bounded under both `U_log` and `U_bivar`,
3. `general_cesaro_mixing_and_projector_master_synthesis` (`GeneralCesaroMixingAndProjectorSynthesis`)
   for `stationaryProjector π`, `cesaroLift S π t`, and the von Neumann ergodic telescoping identity,
4. Doeblin-refresh Poincaré inequality, $L^2(\pi)$ variance contraction, pure-phase Frobenius decay,
   and geometric Cesàro phase-deviation contraction for `refreshSource S π α hα0 hα1`. -/
theorem g2_cesaro_poincare_and_six_level_degree_endpoint :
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
        let U_bivar := bivariateLogHostScaleBound m B R J p r_step N_ε B_c B_M K
        let c_roll := fullSourceRollingCost imageT preT probT ratioT k b
        let prim_log := logarithmicPrimitiveEnvelope m B R J G P.lookup D C_init C_loop p r_step N_ε B_c B_M K
        let univ_log := logarithmicUniversalEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K
        let env_log := logarithmicExecutionPolyEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K
        let asymp_log := logarithmicAsymptoticEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K
        let bivar_log := logarithmicBivariateEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K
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
        -- (2) Five-level envelope chain, host scale, rolling cost, width, gate & budget bounds
        (prim_log.Le univ_log ∧
          univ_log.Le env_log ∧
          env_log.Le asymp_log ∧
          asymp_log.Le bivar_log ∧
          U ≤ U_log ∧
          U_log ≤ U_bivar ∧
          c_roll.workSteps ≤ 20000 * U_log ^ 4 ∧
          c_roll.bitTraffic ≤ 51200200000 * U_log ^ 8 ∧
          c_roll.peakLiveBits ≤ 12300000000000 * U_log ^ 8 ∧
          L ≤ asymp_log.layoutWidth ∧
          W'.length ≤ asymp_log.wordGates ∧
          B_loop ≤ asymp_log.driverLoopBudgetBits ∧
          B_emit ≤ asymp_log.initialEmitBudgetBits) ∧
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
        -- (4) Full 6-level execution complexity chain & raw TM0 transcript execution bounded by env_log, asymp_log, and bivar_log
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr,
          RegisteredScanDriverLoopTrace.FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
          ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
          tr ∈ observedTraces 1 prog ψ →
          let actual := actualExecutionLedger κ imageT image preT pre probT prob ratioT ratio
            k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr
          actual.Le prim_log ∧
          prim_log.Le univ_log ∧
          univ_log.Le env_log ∧
          env_log.Le asymp_log ∧
          asymp_log.Le bivar_log ∧
          actual.Le env_log ∧
          actual.Le asymp_log ∧
          actual.Le bivar_log ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            env_log.initialEmitTM0Steps env_log.initialEmitTM0Steps ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            asymp_log.initialEmitTM0Steps asymp_log.initialEmitTM0Steps ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            bivar_log.initialEmitTM0Steps bivar_log.initialEmitTM0Steps ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * env_log.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * env_log.driverLoopBudgetBits ^ 3) ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * asymp_log.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * asymp_log.driverLoopBudgetBits ^ 3) ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * bivar_log.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * bivar_log.driverLoopBudgetBits ^ 3) ∧
          ExternalTranscriptRunsBounded MG MM C_loop env_log.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          ExternalTranscriptRunsBounded MG MM C_loop asymp_log.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          ExternalTranscriptRunsBounded MG MM C_loop bivar_log.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          RegisteredScanControllerStorage.Shape W' ws V j stFinal ∧
          eventStateDenote W' ws V ev₀ st₀ = prog ∧
          DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal) ∧
          k₀ + totalSteps + stateBudget W' ws V stFinal ≤ stateBudget W' ws V (initial j) ∧
          k₀ + totalSteps ≤ asymp_log.transcriptControllerSteps ∧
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
            tr.gates ≤ asymp_log.quantumGates ∧
            tr.gates ≤ bivar_log.quantumGates ∧
            tr.measurements ≤ env_log.quantumMeasurements ∧
            tr.measurements ≤ asymp_log.quantumMeasurements ∧
            tr.measurements ≤ bivar_log.quantumMeasurements) ∧
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε) ∧
        -- (6) Bivariate rolling-table construction cost bounds
        (c_roll.workSteps ≤ 20000 * U_bivar ^ 4 ∧
          c_roll.bitTraffic ≤ 51200200000 * U_bivar ^ 8 ∧
          c_roll.peakLiveBits ≤ 12300000000000 * U_bivar ^ 8) ∧
        -- (7) Stationary projector, Cesàro time-averaged quantum lift, von Neumann ergodic telescoping,
        -- and Doeblin-refresh Poincaré / variance / phase-Frobenius contraction
        (∀ (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (A : Operator n),
          let S_ref := refreshSource S π α hα0 hα1
          let π_ref := refreshLaw S π α hα0 hα1
          (stationaryProjector π (sourceTarget π) = sourceTarget π ∧
            Matrix.trace (stationaryProjector π A) = Matrix.trace A ∧
            stationaryProjector π (stationaryProjector π A) = stationaryProjector π A ∧
            (A.IsHermitian → (stationaryProjector π A).IsHermitian) ∧
            weightedLift S π (stationaryProjector π A) = stationaryProjector π A ∧
            stationaryProjector π (weightedLift S π A) = stationaryProjector π A ∧
            ((weightedLift S π)^[t] (stationaryProjector π A)) = stationaryProjector π A ∧
            stationaryProjector π (((weightedLift S π)^[t]) A) = stationaryProjector π A) ∧
          (cesaroLift S π 0 A = A ∧
            cesaroLift S π t (sourceTarget π) = sourceTarget π ∧
            cesaroLift S π t (stationaryProjector π A) = stationaryProjector π A ∧
            stationaryProjector π (cesaroLift S π t A) = stationaryProjector π A ∧
            Matrix.trace (cesaroLift S π t A) = Matrix.trace A ∧
            (A.IsHermitian → (cesaroLift S π t A).IsHermitian) ∧
            cesaroLift S π t A - weightedLift S π (cesaroLift S π t A) =
              (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A - ((weightedLift S π)^[t + 1] A))) ∧
          (cesaroLift (coalescingSource π.prob π.positive π.normalized)
              (coalescingLaw π.prob π.positive π.normalized) t A =
            (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) •
              (A + (t : ℂ) • stationaryProjector (coalescingLaw π.prob π.positive π.normalized) A)) ∧
          (∀ (z : Fin n → ℂ), UnitPhases z →
            weightedLift S π (phaseProjector π z) = phaseProjector π z →
            cesaroLift S_ref π_ref t (phaseProjector π z - sourceTarget π) =
              ((((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α) ^ s : ℝ)) : ℂ) •
                (phaseProjector π z - sourceTarget π)) ∧
          (∀ f : Fin n → ℝ,
            α * stationaryVariance π.prob f ≤ dirichletForm S_ref π.prob f ∧
            stationaryVariance π.prob (iterKernelAct S_ref t f) ≤
              (1 - α) ^ (2 * t) * stationaryVariance π.prob f)) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, hAsymp⟩ :=
    g2_asymptotic_degree_positive_height_endpoint
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, ?_⟩
  intro m B R J p n κ S G π P D hN hR hprob_lt hratio_lt
    hB hcap hp hd C ep er hC0 hep her hC hpe hre
    r_step N_ε B_c B_M K hr_step γ c hγ0 hγ1 hN_ε hc0 hcB hmass hstep_r
    hepb herb ρ hρ
  dsimp only
  have hInst := hAsymp G π P D hN hR hprob_lt hratio_lt
    hB hcap hp hd C ep er hC0 hep her hC hpe hre
    r_step N_ε B_c B_M K hr_step γ c hγ0 hγ1 hN_ε hc0 hcB hmass hstep_r
    hepb herb ρ hρ
  dsimp only at hInst
  obtain ⟨h1, h2, hInit, hTrans, h5⟩ := hInst
  have hroll_bivar := synth_rollingCost_le_bivariateLogHostScaleBound
    (m := m) (B := B) (R := R) G P.lookup D p r_step N_ε B_c B_M K
  refine ⟨h1, h2, hInit, hTrans, h5, hroll_bivar, ?_⟩
  intro α hα0 hα1 t A
  have hces := general_cesaro_mixing_and_projector_master_synthesis S π α hα0 hα1 t A
  exact ⟨hces.1, hces.2.1, hces.2.2.1, hces.2.2.2,
    fun f =>
      ⟨poincare_inequality_refreshSource S π α hα0 hα1 f,
       stationaryVariance_iterKernelAct_refreshSource_le S π α hα0 hα1 t f⟩⟩

/-! ## Part 2: Canonical Coalescing Source Cesàro, Stationary-Projector & Six-Level Degree Grand Endpoint (`uniformCoalescingSource_cesaro_and_degree_grand_endpoint`) -/

/-- Unconditional Cesàro, rank-1 stationary projector, spectral-variance, and six-level
univariate/bivariate degree grand endpoint for `uniformCoalescingSource n`:
combines `uniformCoalescingSource_asymptotic_master_endpoint`,
`weightedLift_coalescingSource_eq_stationaryProjector`, `cesaroLift_coalescingSource`, and
`cesaroLift_sub_weightedLift_cesaroLift`. -/
theorem uniformCoalescingSource_cesaro_and_degree_grand_endpoint :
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
        let S_coal := uniformCoalescingSource n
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
        let prim_log := logarithmicPrimitiveEnvelope m B R J G P.lookup D C_init C_loop p 1 1 B_c B_M K
        let univ_log := logarithmicUniversalEnvelope m B R J C_init C_loop p 1 1 B_c B_M K
        let env_log := logarithmicExecutionPolyEnvelope m B R J C_init C_loop p 1 1 B_c B_M K
        let asymp_log := logarithmicAsymptoticEnvelope m B R J C_init C_loop p 1 1 B_c B_M K
        let bivar_log := logarithmicBivariateEnvelope m B R J C_init C_loop p 1 1 B_c B_M K
        (j = B_c + 2 * (K + 1) ∧
          multiStepTrajectoryCompilationPrecision 1 1 B_c B_M K ≤ k ∧
          (j : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
          GrandDAGCounts.fields (b := m) (B := B) (R := R) (n + 1) (n + 1) prob ratio = D ∧
          c_roll.workSteps ≤ 20000 * U_log ^ 4 ∧
          c_roll.bitTraffic ≤ 51200200000 * U_log ^ 8 ∧
          c_roll.peakLiveBits ≤ 12300000000000 * U_log ^ 8 ∧
          L ≤ asymp_log.layoutWidth ∧
          W'.length ≤ asymp_log.wordGates) ∧
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr,
          RegisteredScanDriverLoopTrace.FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
          ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
          tr ∈ observedTraces 1 prog ψ →
          let actual := actualExecutionLedger (n + 1) imageT image preT pre probT prob ratioT ratio
            k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr
          actual.Le prim_log ∧
          prim_log.Le univ_log ∧
          univ_log.Le env_log ∧
          env_log.Le asymp_log ∧
          asymp_log.Le bivar_log ∧
          actual.Le env_log ∧
          actual.Le asymp_log ∧
          actual.Le bivar_log ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            asymp_log.initialEmitTM0Steps asymp_log.initialEmitTM0Steps ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * asymp_log.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * asymp_log.driverLoopBudgetBits ^ 3) ∧
          ExternalTranscriptRunsBounded MG MM C_loop asymp_log.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal)) ∧
        (observedWellFormed prog ∧
          (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
            tr.queries = 0 ∧
            tr.gates ≤ asymp_log.quantumGates ∧
            tr.measurements ≤ asymp_log.quantumMeasurements) ∧
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε ∧
          (∀ f : Fin (n + 1) → ℝ,
            dirichletForm S_coal π.prob f = stationaryVariance π.prob f) ∧
          (∀ A : Operator (n + 1),
            weightedLift S_coal π A = stationaryProjector π A ∧
            stationaryProjector π (stationaryProjector π A) = stationaryProjector π A) ∧
          (∀ (t : ℕ) (A : Operator (n + 1)),
            cesaroLift S_coal π t A =
              (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A + (t : ℂ) • stationaryProjector π A) ∧
            cesaroLift S_coal π t A - weightedLift S_coal π (cesaroLift S_coal π t A) =
              (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A - ((weightedLift S_coal π)^[t + 1] A)))) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, hAsymp⟩ :=
    uniformCoalescingSource_asymptotic_master_endpoint
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, ?_⟩
  intro n m B R J p hN hR hJ hB_lt hB hcap B_c B_M K hcB ρ hρ
  dsimp only
  have hInst := hAsymp hN hR hJ hB_lt hB hcap B_c B_M K hcB ρ hρ
  dsimp only at hInst
  obtain ⟨h1, hTrans, ⟨hwf, htraces, hY_dens, hY_err, hDir⟩⟩ := hInst
  exact ⟨h1, hTrans,
    ⟨hwf, htraces, hY_dens, hY_err, hDir,
      fun A =>
        ⟨weightedLift_coalescingSource_eq_stationaryProjector
          (uniformProb n) (uniformProb_pos n) (uniformProb_sum n) A,
         stationaryProjector_idempotent (uniformCoalescingLaw n) A⟩,
      fun t A =>
        ⟨cesaroLift_coalescingSource (uniformProb n) (uniformProb_pos n) (uniformProb_sum n) t A,
         cesaroLift_sub_weightedLift_cesaroLift
           (uniformCoalescingSource n) (uniformCoalescingLaw n) t A⟩⟩⟩

/-! ## Part 3: Canonical Swap-Refresh Cesàro, Poincaré, Variance-Contraction & Shared-Rational KMS Grand Endpoint (`swapRefreshSource3_cesaro_poincare_and_kms_grand_endpoint`) -/

/-- Unconditional Cesàro, Poincaré, Markov variance-contraction, pure-phase Frobenius decay,
six-level univariate/bivariate degree, and shared-register rational KMS grand endpoint for
`swapRefreshSource3 num den hnum hle`:
combines `swapRefreshSource3_asymptotic_and_poincare_master_endpoint`,
`sharedRationalRefreshSwap3_poincare_and_kms_synthesis`, and
`cesaroLift_refreshSource_phaseDeviation`. -/
theorem swapRefreshSource3_cesaro_poincare_and_kms_grand_endpoint :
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
        let S_ref := swapRefreshSource3 num den hnum hle
        let G := swapRefreshGrandRep3 num den hnum hle
        let π := swapRefreshLaw3 num den hnum hle
        let P := swapRefreshWeightedSlots3 num den hnum hle hJ
        let D := swapRefreshFields3 num den
        let α := (num : ℝ) / (den : ℝ)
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
        let prim_log := logarithmicPrimitiveEnvelope m B R J G P.lookup D C_init C_loop p 1 den 2 B_M K
        let univ_log := logarithmicUniversalEnvelope m B R J C_init C_loop p 1 den 2 B_M K
        let env_log := logarithmicExecutionPolyEnvelope m B R J C_init C_loop p 1 den 2 B_M K
        let asymp_log := logarithmicAsymptoticEnvelope m B R J C_init C_loop p 1 den 2 B_M K
        let bivar_log := logarithmicBivariateEnvelope m B R J C_init C_loop p 1 den 2 B_M K
        (j = den * (2 + 2 * (K + 1)) ∧
          multiStepTrajectoryCompilationPrecision 1 den 2 B_M K ≤ k ∧
          (j : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
          GrandDAGCounts.fields (b := m) (B := B) (R := R) 3 (3 + 3) prob ratio = D ∧
          c_roll.workSteps ≤ 20000 * U_log ^ 4 ∧
          c_roll.bitTraffic ≤ 51200200000 * U_log ^ 8 ∧
          c_roll.peakLiveBits ≤ 12300000000000 * U_log ^ 8 ∧
          L ≤ asymp_log.layoutWidth ∧
          W'.length ≤ asymp_log.wordGates) ∧
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr,
          RegisteredScanDriverLoopTrace.FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
          ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
          tr ∈ observedTraces 1 prog ψ →
          let actual := actualExecutionLedger (3 + 3) imageT image preT pre probT prob ratioT ratio
            k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr
          actual.Le prim_log ∧
          prim_log.Le univ_log ∧
          univ_log.Le env_log ∧
          env_log.Le asymp_log ∧
          asymp_log.Le bivar_log ∧
          actual.Le env_log ∧
          actual.Le asymp_log ∧
          actual.Le bivar_log ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            asymp_log.initialEmitTM0Steps asymp_log.initialEmitTM0Steps ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * asymp_log.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * asymp_log.driverLoopBudgetBits ^ 3) ∧
          ExternalTranscriptRunsBounded MG MM C_loop asymp_log.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal)) ∧
        (observedWellFormed prog ∧
          (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
            tr.queries = 0 ∧
            tr.gates ≤ asymp_log.quantumGates ∧
            tr.measurements ≤ asymp_log.quantumMeasurements) ∧
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε ∧
          (∀ f : Fin 3 → ℝ,
            α * stationaryVariance swapLaw3.prob f ≤ dirichletForm S_ref swapLaw3.prob f) ∧
          (∀ (t : ℕ) (f : Fin 3 → ℝ),
            stationaryVariance swapLaw3.prob (iterKernelAct S_ref t f) ≤
              (1 - α) ^ (2 * t) * stationaryVariance swapLaw3.prob f) ∧
          (∀ (z : Fin 3 → ℂ), UnitPhases z →
            ∑ x : Fin 3, (swapLaw3.prob x : ℂ) * z x = 0 →
            weightedLift swapSource3 swapLaw3 (phaseProjector swapLaw3 z) =
              phaseProjector swapLaw3 z →
            ∀ t : ℕ,
              (Matrix.trace
                ((((weightedLift S_ref π)^[t]) (phaseProjector swapLaw3 z) -
                    sourceTarget π).conjTranspose *
                  (((weightedLift S_ref π)^[t]) (phaseProjector swapLaw3 z) -
                    sourceTarget π))).re =
                2 * (1 - α) ^ (2 * t)) ∧
          (∀ (z : Fin 3 → ℂ), UnitPhases z →
            weightedLift swapSource3 swapLaw3 (phaseProjector swapLaw3 z) =
              phaseProjector swapLaw3 z →
            ∀ t : ℕ,
              cesaroLift S_ref π t (phaseProjector swapLaw3 z - sourceTarget swapLaw3) =
                ((((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α) ^ s : ℝ)) : ℂ) •
                  (phaseProjector swapLaw3 z - sourceTarget swapLaw3)) ∧
          (∀ (t : ℕ) (A : Operator 3),
            cesaroLift S_ref π t A - weightedLift S_ref π (cesaroLift S_ref π t A) =
              (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A - ((weightedLift S_ref π)^[t + 1] A)))) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, hAsymp⟩ :=
    swapRefreshSource3_asymptotic_and_poincare_master_endpoint
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, ?_⟩
  intro m B R J p num den B_M K hnum hle hm hR3 hJ2 hB_lt hB hcap ρ hρ
  dsimp only
  have hInst := hAsymp (B_M := B_M) (K := K) hnum hle hm hR3 hJ2 hB_lt hB hcap ρ hρ
  dsimp only at hInst
  obtain ⟨h1, hTrans, ⟨hwf, htraces, hY_dens, hY_err, hPoinc, hVar, hFrob⟩⟩ := hInst
  exact ⟨h1, hTrans,
    ⟨hwf, htraces, hY_dens, hY_err, hPoinc, hVar, hFrob,
      fun _ hz hphase t =>
        cesaroLift_refreshSource_phaseDeviation swapSource3 swapLaw3
          ((num : ℝ) / (den : ℝ)) (rat_div_nonneg num den) (rat_div_le_one num den hle)
          hz hphase t,
      fun t A =>
        cesaroLift_sub_weightedLift_cesaroLift
          (swapRefreshSource3 num den hnum hle) (swapRefreshLaw3 num den hnum hle) t A⟩⟩

/-! ## Part 4: Flagship Five-Pillar G1 + G2 Grand Unified Endpoint (`coupling_cp_characterization_and_registered_scan_grand_unified_endpoint`) -/

/-- Flagship five-pillar grand unified G1 + G2 synthesis theorem uniting:
- **Pillar 1 (G1 Algebraic & Phase-Lattice Characterization)**: `general_channel_endpoint` and
  `general_cp_unique_pure_iff` (CP iff `(reshuffled S).PosSemidef`; unique pure qsample iff
  `phaseLattice S o = ⊤`),
- **Pillar 2 (G2 Height-Zero `H = 0` Regime)**:
  `g2_complete_height_zero_cardinality_and_precision_endpoint` (`cardinalitySingletonGatePoly m`
  gates and `(1 / 2 : ℝ) ^ K` half-trace distance),
- **Pillar 3 (G2 Positive-Height `H > 0` Six-Level Logarithmic & Bivariate Degree Regime)**:
  `logarithmic_degree_dominance_total_execution_endpoint`
  (`actual ≤ prim_log ≤ univ_log ≤ env_log ≤ asymp_log ≤ bivar_log`, bounded raw TM0 transcript
  execution, and `(1 / 2 : ℝ) ^ K` half-trace distance),
- **Pillar 4 (Shared-Register Rational Compilation, Poincaré Spectral Gap & Multi-Step KMS
  Trajectory)**: `sharedRationalRefreshPoincareAndKMS_master_synthesis`,
- **Pillar 5 (Stationary Rank-1 Projector & Von Neumann Cesàro Ergodic Telescoping)**:
  `general_cesaro_mixing_and_projector_master_synthesis`. -/
theorem coupling_cp_characterization_and_registered_scan_grand_unified_endpoint :
    -- Pillar 1 (G1 Algebraic & Phase-Lattice Characterization)
    (GeneralChannelEndpoint ∧
      ∀ (n : ℕ) (S : CouplingSource (Fin n)) (π : StationaryLaw S)
        (_hi : Irreducible S) (o : Fin n),
        (CompletelyPositive (weightedMap S π) ∧
          ∀ A, IsPureDensityOperator A → weightedLift S π A = A → A = sourceTarget π) ↔
          (reshuffled S).PosSemidef ∧ phaseLattice S o = ⊤) ∧
    -- Pillar 2 (G2 Height-Zero H = 0 Singleton Cardinality-Polynomial & Multi-Step Doeblin Regime)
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
    -- Pillar 3 (G2 Positive-Height H > 0 Six-Level Logarithmic & Bivariate Degree Regime)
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
        let U_bivar := bivariateLogHostScaleBound m B R J p r_step N_ε B_c B_M K
        let c_roll := fullSourceRollingCost imageT preT probT ratioT k b
        let prim_log := logarithmicPrimitiveEnvelope m B R J G P.lookup D C_init C_loop p r_step N_ε B_c B_M K
        let univ_log := logarithmicUniversalEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K
        let env_log := logarithmicExecutionPolyEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K
        let asymp_log := asymptoticLogHostScaleEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K
        let bivar_log := bivariateLogDegreeEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K
        U_log ≤ U_bivar ∧
        c_roll.workSteps ≤ 20000 * U_bivar ^ 4 ∧
        c_roll.bitTraffic ≤ 51200200000 * U_bivar ^ 8 ∧
        c_roll.peakLiveBits ≤ 12300000000000 * U_bivar ^ 8 ∧
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr,
          RegisteredScanDriverLoopTrace.FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
          ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
          tr ∈ observedTraces 1 prog ψ →
          let actual := actualExecutionLedger κ imageT image preT pre probT prob ratioT ratio
            k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr
          actual.Le prim_log ∧
          prim_log.Le univ_log ∧
          univ_log.Le env_log ∧
          env_log.Le asymp_log ∧
          asymp_log.Le bivar_log ∧
          actual.Le env_log ∧
          actual.Le asymp_log ∧
          actual.Le bivar_log ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            bivar_log.initialEmitTM0Steps bivar_log.initialEmitTM0Steps ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * bivar_log.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * bivar_log.driverLoopBudgetBits ^ 3) ∧
          ExternalTranscriptRunsBounded MG MM C_loop bivar_log.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal) ∧
        IsDensityOperator Y ∧
        Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ (1 / 2 : ℝ) ^ K) ∧
    -- Pillar 4 (Shared-Register Rational Compilation, Poincaré Spectral Gap & Multi-Step KMS Trajectory)
    (∀ {n D_dim : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
      (_hCP : CompletelyPositive (weightedMap S π))
      (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
      (π_q : Fin n → ℚ)
      (_hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
      (_hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
      (_hπ : ∀ x, (π_q x : ℝ) = π.prob x)
      (_hDB_q : IsRationalDetailedBalanced P π_q)
      (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
      {N_ε B_c B_M K k : ℕ}
      (_hk : trajectoryCompilationPrecision (quantitativeMixingSteps N_ε B_c (K + 1)) B_M K ≤ k)
      (T : RoundedTargets n)
      (_hT : compileTargets n (refreshRationalCoupling C π_q α_q)
        (refreshRationalKernel P π_q α_q) k = some T)
      (s q : ℕ) (_hq : sharedFullBankSelectorBits n T.registerBits k ≤ q)
      (_hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
      (_hn_s : n ≤ 2 ^ s)
      (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
      (_hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
      (_hN : (1 : ℝ) ≤ (N_ε : ℝ) * (α_q : ℝ))
      {C_dom : ℝ} (_hC0 : 0 ≤ C_dom) (_hCB : C_dom ≤ (2 : ℝ) ^ B_c)
      (_hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x)
      (A : Operator n) (_hA : A.PosSemidef) (_htr : Matrix.trace A = 1)
      (Enc : Operator n →ₗ[ℂ] Operator D_dim)
      (_hEnc : ∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
      (Φ_step : Operator D_dim →ₗ[ℂ] Operator D_dim)
      (_hcontract : ∀ X : Operator D_dim, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
      (δ_step : ℝ)
      (_hlocal : ∀ m : ℕ,
        Matrix.traceNorm
            (Φ_step
                (Enc (((weightedLift (refreshSource S π (α_q : ℝ) hα0 hα1)
                  (refreshLaw S π (α_q : ℝ) hα0 hα1))^[m]) A)) -
              Enc (((weightedLift (refreshSource S π (α_q : ℝ) hα0 hα1)
                (refreshLaw S π (α_q : ℝ) hα0 hα1))^[m + 1]) A)) / 2 ≤
          δ_step)
      (_hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))),
      let S_ref := refreshSource S π (α_q : ℝ) hα0 hα1
      let π_ref := refreshLaw S π (α_q : ℝ) hα0 hα1
      let r := T.registerBits
      let w := allStatesBankWord s r q checked
      let t := quantitativeMixingSteps N_ε B_c (K + 1)
      (IsRationalDetailedBalanced (refreshRationalKernel P π_q α_q) π_q ∧
        S_ref.DetailedBalanced π.prob ∧
        CompletelyPositive (weightedMap S_ref π_ref)) ∧
      (QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
        GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
          n * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q) ∧
        Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
          (1 / 2 : ℝ) ^ K) ∧
      (∀ f : Fin n → ℝ,
        (α_q : ℝ) * stationaryVariance π.prob f ≤ dirichletForm S_ref π.prob f ∧
        stationaryVariance π.prob (iterKernelAct S_ref t f) ≤
          (1 - (α_q : ℝ)) ^ (2 * t) * stationaryVariance π.prob f)) ∧
    -- Pillar 5 (Stationary Rank-1 Projector & Von Neumann Cesàro Ergodic Telescoping)
    (∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
      (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (A : Operator n),
      let S_ref := refreshSource S π α hα0 hα1
      let π_ref := refreshLaw S π α hα0 hα1
      (stationaryProjector π (sourceTarget π) = sourceTarget π ∧
        Matrix.trace (stationaryProjector π A) = Matrix.trace A ∧
        stationaryProjector π (stationaryProjector π A) = stationaryProjector π A ∧
        (A.IsHermitian → (stationaryProjector π A).IsHermitian) ∧
        weightedLift S π (stationaryProjector π A) = stationaryProjector π A ∧
        stationaryProjector π (weightedLift S π A) = stationaryProjector π A ∧
        ((weightedLift S π)^[t] (stationaryProjector π A)) = stationaryProjector π A ∧
        stationaryProjector π (((weightedLift S π)^[t]) A) = stationaryProjector π A) ∧
      (cesaroLift S π 0 A = A ∧
        cesaroLift S π t (sourceTarget π) = sourceTarget π ∧
        cesaroLift S π t (stationaryProjector π A) = stationaryProjector π A ∧
        stationaryProjector π (cesaroLift S π t A) = stationaryProjector π A ∧
        Matrix.trace (cesaroLift S π t A) = Matrix.trace A ∧
        (A.IsHermitian → (cesaroLift S π t A).IsHermitian) ∧
        cesaroLift S π t A - weightedLift S π (cesaroLift S π t A) =
          (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A - ((weightedLift S π)^[t + 1] A))) ∧
      (cesaroLift (coalescingSource π.prob π.positive π.normalized)
          (coalescingLaw π.prob π.positive π.normalized) t A =
        (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) •
          (A + (t : ℂ) • stationaryProjector (coalescingLaw π.prob π.positive π.normalized) A)) ∧
      (∀ (z : Fin n → ℂ), UnitPhases z →
        weightedLift S π (phaseProjector π z) = phaseProjector π z →
        cesaroLift S_ref π_ref t (phaseProjector π z - sourceTarget π) =
          ((((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α) ^ s : ℝ)) : ℂ) •
            (phaseProjector π z - sourceTarget π))) := by
  refine ⟨⟨general_channel_endpoint, general_cp_unique_pure_iff⟩,
    g2_complete_four_pillar_master_synthesis.1,
    ?_, ?_,
    fun S π α hα0 hα1 t A =>
      general_cesaro_mixing_and_projector_master_synthesis S π α hα0 hα1 t A⟩
  · obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
      hC_init, hC_loop, hDom⟩ :=
      logarithmic_degree_dominance_total_execution_endpoint
    refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
      hC_init, hC_loop, ?_⟩
    intro m B R J p n κ S G π P D hN hR hprob_lt hratio_lt
      hB hcap hp hd C ep er hC0 hep her hC hpe hre
      r_step N_ε B_c B_M K hr_step γ c hγ0 hγ1 hN_ε hc0 hcB hmass hstep_r
      hepb herb ρ hρ
    have hInst := hDom G π P D hN hR hprob_lt hratio_lt
      hB hcap hp hd C ep er hC0 hep her hC hpe hre
      r_step N_ε B_c B_M K hr_step γ c hγ0 hγ1 hN_ε hc0 hcB hmass hstep_r
      hepb herb ρ hρ
    dsimp only at hInst
    obtain ⟨_, _, _, hTrans, ⟨_, _, hY_dens, hY_err⟩⟩ := hInst
    have hU_bivar := logarithmicHostScalePoly_le_bivariateLogHostScaleBound
      m B R J p r_step N_ε B_c B_M K
    have hroll_bivar := synth_rollingCost_le_bivariateLogHostScaleBound
      (m := m) (B := B) (R := R) G P.lookup D p r_step N_ε B_c B_M K
    refine ⟨hU_bivar, hroll_bivar.1, hroll_bivar.2.1, hroll_bivar.2.2,
      ?_, hY_dens, hY_err⟩
    intro k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace
    obtain ⟨h12, h23, h34, h45, h56, h14, h15, h16, hRunInit, hRunML, hTrB, _⟩ :=
      hTrans k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace
    exact ⟨h12, h23, h34, h45, h56, h14, h15, h16, hRunInit, hRunML, hTrB⟩
  · intro n D_dim S π hCP C P π_q hC hP hπ hDB_q α_q hα0 hα1
      N_ε B_c B_M K k hk T hT s q hq hs hn_s checked hchk
      hN C_dom hC0 hCB hmass A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
    have hsyn := sharedRationalRefreshPoincareAndKMS_master_synthesis (R := Unit)
      S π hCP C P π_q hC hP hπ hDB_q α_q hα0 hα1 hk T hT s q hq hs hn_s checked hchk
      hN hC0 hCB hmass A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
    dsimp only at hsyn
    obtain ⟨hc1, ⟨_, _, _, hqueries, hgate⟩, _, ⟨_, _, hphys⟩, _, hspec, _⟩ := hsyn
    exact ⟨hc1, ⟨hqueries, hgate, hphys⟩,
      fun f => ⟨(hspec f).2.1, (hspec f).2.2.1⟩⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanGrandUnifiedEndpoint

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanGrandUnifiedEndpoint
  (g2_cesaro_poincare_and_six_level_degree_endpoint
   uniformCoalescingSource_cesaro_and_degree_grand_endpoint
   swapRefreshSource3_cesaro_poincare_and_kms_grand_endpoint
   coupling_cp_characterization_and_registered_scan_grand_unified_endpoint)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanGrandUnifiedEndpoint
  (g2_cesaro_poincare_and_six_level_degree_endpoint
   uniformCoalescingSource_cesaro_and_degree_grand_endpoint
   swapRefreshSource3_cesaro_poincare_and_kms_grand_endpoint
   coupling_cp_characterization_and_registered_scan_grand_unified_endpoint)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanGrandUnifiedEndpoint
  (g2_cesaro_poincare_and_six_level_degree_endpoint
   uniformCoalescingSource_cesaro_and_degree_grand_endpoint
   swapRefreshSource3_cesaro_poincare_and_kms_grand_endpoint
   coupling_cp_characterization_and_registered_scan_grand_unified_endpoint)

end QuantumAlgorithmResearch.CouplingCPCharacterization
