import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanParameterEliminatedMasterSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGLazyRefreshAndMultiRegimeLedger
import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalLazyRefreshAndSpectralBridge
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumCoherenceDecayAndSpectralProjector
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedHermitianSpectrum
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedStage.CertifiedHermitianSpectrum
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# Complete Multi-Regime, Lazy-Refresh, and Quantum Coherence Master Synthesis

This module provides the Wave 17 Track 17C synthesis uniting all ten waves (Waves 8–17) of the
coupling complete-positivity characterization, parameter-eliminated Grand-DAG complexity
hierarchies, multi-regime lazy-refresh comparison ledgers, shared-register rational Cesàro
channels, and quantum diagonal/off-diagonal coherence decoupling:

1. **Part 1 — Parameter-Eliminated Coalescing Source Master Endpoint with Quantum Coherence Annihilation**
   (`uniformCoalescingSource_coherence_and_parameterEliminated_endpoint`):
   Extends `uniformCoalescingSource_parameterEliminated_master_endpoint` (`0 < m`, `n + 1 ≤ 2 ^ m`)
   with Pythagorean Frobenius splitting `frobNormSq_eq_diagPart_add_offDiagPart`, 1-step
   off-diagonal coherence annihilation `weightedLift_coalescingSource_offDiagPart_eq_zero`,
   stationary projector off-diagonal annihilation `stationaryProjector_offDiagPart`, diagonal
   population decoupling `diagPart_weightedLift_iter_eq_diagPart_weightedLift_iter_diagPart`, and
   $t$-step Pythagorean Frobenius decomposition `weightedLift_iter_frobNormSq_pythagorean`.
2. **Part 2 — Parameter-Eliminated 3-State Refresh-Swap Master Endpoint with Universal Coherence Damping & Cross-Regime Dominance**
   (`swapRefreshSource3_coherence_and_parameterEliminated_endpoint`):
   Extends `swapRefreshSource3_parameterEliminated_cesaro_master_endpoint` (`0 < num ≤ den`,
   `3 * den < 2 ^ B`) with universal `(1 - num / den) ^ t` off-diagonal coherence damping
   `weightedLift_iter_refreshSource_offDiagPart`, `(1 - num / den) ^ (2 * t)` squared Frobenius
   norm scaling `refreshSource_offDiagPart_frobNormSq_eq`, Cesàro coherence invariance and diagonal
   decoupling, and cross-regime complexity comparison `canonicalSwapRefresh3* ≤ canonicalLazyRefresh3*`.
3. **Part 3 — Canonical 3-State Lazy-Refresh Parameter-Eliminated Master Endpoint**
   (`lazyRefreshSwap3_parameterEliminated_master_endpoint`):
   Unites the parameter-eliminated 6-level execution hierarchy
   `canonicalLazyRefresh3_six_level_parameter_eliminated_hierarchy` (`m = 2, R = 3, J = 0, p = 2`),
   cross-regime envelope domination `canonicalSwapRefresh3* ≤ canonicalLazyRefresh3*`, shared
   rational lazy-refresh compilation and sharpened Poincaré spectral gap
   `sharedRationalLazyRefreshSwap3_master_synthesis`, and universal `(1 - α_ref) ^ t` quantum
   off-diagonal coherence damping `weightedLift_iter_lazyRefreshSource_offDiagPart`.
4. **Part 4 — Grand Six-Pillar Multi-Regime and Quantum Coherence Master Synthesis**
   (`registered_scan_complete_multi_regime_and_coherence_master_synthesis`):
   Unites Pillar 1 (G1 algebraic & phase-lattice criterion), Pillar 2 (all four canonical
   parameter-eliminated endpoints with coherence decoupling), Pillar 3 (four-regime monotonic
   chain and inverse-refresh-rate horizon ledgers), Pillar 4 (shared rational lazy-refresh &
   compiled Cesàro synthesis), Pillar 5 (general two-parameter lazy-refresh spectral & sharpened
   Poincaré bridge), and Pillar 6 (general quantum diagonal/off-diagonal coherence decoupling).
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

set_option autoImplicit false
set_option maxHeartbeats 3000000

open Turing


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingCost
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSpectralContractionAndVarianceBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralCesaroMixingAndProjectorSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleSpectralAndLazyRefreshBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumCoherenceDecayAndSpectralProjector
open Matrix GrandDAGScan FixedAngle GrandObserved
open RegisteredScanMass RegisteredScanCleanupLayout
open RegisteredScanController RegisteredScanFiniteSourcePlan
open RegisteredScanExternalEventStep RegisteredScanExternalTranscript
open RegisteredScanDriverLoopTrace RegisteredScanPrimitiveTableBudget GrandDAGTableHostBill
open GrandDAGLookupTableSynthesis GrandDAGTotalHostComplexity
open GrandDAGUniversalRegisteredScan GrandDAGUniversalHostAndTableSynthesis
open GrandDAGCardinalityPolynomialSynthesis RegisteredScanQuantitativeSchedule
open RegisteredScanPrecisionToComplexity GrandDAGMasterComplexityDominance
open RegisteredScanCompleteG2 GrandDAGLogarithmicComplexitySynthesis
open RegisteredScanCanonicalSourceSynthesis RegisteredScanLogarithmicMasterSynthesis
open GrandDAGAsymptoticDegreeSynthesis GrandDAGLogarithmicDegreeDominance
open GrandDAGCanonicalParameterElimination
open GrandDAGLazyRefreshAndMultiRegimeLedger
open RegisteredScanGrandUnifiedEndpoint
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Parameter-Eliminated Coalescing Source Master Endpoint with Quantum Coherence Annihilation -/

/-- Parameter-eliminated master endpoint for `uniformCoalescingSource n` (`0 < m`,
`n + 1 ≤ 2 ^ m`) uniting the 6-level execution complexity hierarchy, `(1 / 2) ^ K` half-trace
convergence, unit spectral gap, and Cesàro projection of
`uniformCoalescingSource_parameterEliminated_master_endpoint` with quantum diagonal/off-diagonal
coherence decoupling:
- Pythagorean Frobenius norm identity `frobNormSq_eq_diagPart_add_offDiagPart A`,
- 1-step off-diagonal coherence annihilation `weightedLift S_coal π (offDiagPart A) = 0`,
- Stationary projector off-diagonal annihilation `stationaryProjector π (offDiagPart A) = 0` and
  diagonal localization `stationaryProjector π (diagPart A) = stationaryProjector π A`,
- Diagonal evolution decoupling `diagPart (((weightedLift S_coal π)^[t]) A) = diagPart (((weightedLift S_coal π)^[t]) (diagPart A))`
  and $t$-step Pythagorean Frobenius decomposition `weightedLift_iter_frobNormSq_pythagorean`. -/
theorem uniformCoalescingSource_coherence_and_parameterEliminated_endpoint :
    ∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop ∧
      ∀ {n m : ℕ} (hm : 0 < m) (hN : n + 1 ≤ 2 ^ m) (K : ℕ)
        (ρ : Operator (n + 1)) (_hρ : IsDensityOperator ρ),
        let S_coal := uniformCoalescingSource n
        let G := uniformCoalescingGrandRep n
        let π := uniformCoalescingLaw n
        let P := coalescingWeightedSlots n m hN
        let D := uniformCoalescingFields n
        let p := 2 * m - 1
        let hB : 0 < m + 1 := Nat.succ_pos m
        let hcap : m + m = p + 1 := coalescing_full_cap_eq hm
        let j := positiveHeightMixingSchedule 1 1 m K
        let k := registeredScanLogCountPrecision p 1 1 m (2 * m) K
        let b := registeredScanLogAngleBits p 1 1 m K
        let hb := pos_registeredScanLogAngleBits p 1 1 m K
        let imageT := synthImageTable G m m
        let image := synthImageBlock G m m
        let preT := synthPreimageTable m m m P.lookup
        let pre := synthPreimageBlock m m m P.lookup
        let probT := synthProbTable D m (m + 1)
        let prob := synthProbBlock D m (m + 1)
        let ratioT := synthRatioTable D m (m + 1)
        let ratio := synthRatioBlock D m (m + 1)
        let himage := matches_synthImageTable G m m
        let hpre := matches_synthPreimageTable m m m P.lookup
        let hprob := matches_synthProbTable D m (m + 1)
        let hratio := matches_synthRatioTable D m (m + 1)
        let g := RegisteredScanSourceBank.leafArray (n + 1) pre prob ratio k hB hcap
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes
          (GrandDAGScan.block image pre).nodes
        let W' := partialCleanupWordFromTables (n + 1) imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let ws := GrandObserved.seedWires e
        let V := GrandReturned.swapWord e
        let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes
          (GrandDAGScan.block image pre).nodes
        let prog := repeatedProgramFromTables (n + 1) imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let ch := RegisteredScan.repeatedChannelFromTables
          (n + 1) imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let I := RegisteredScanObserved.inputFrame g image pre b hb (n + 1)
        let Y := ch.map (I * ρ * I.conjTranspose)
        let ε : ℝ := (1 / 2 : ℝ) ^ K
        let c_roll := fullSourceRollingCost imageT preT probT ratioT k b
        let U_log := logarithmicHostScalePoly m (m + 1) m m p 1 1 m (2 * m) K
        let U_bivar := bivariateLogHostScaleBound m (m + 1) m m p 1 1 m (2 * m) K
        let prim_log := logarithmicPrimitiveEnvelope m (m + 1) m m G P.lookup D C_init C_loop p 1 1 m (2 * m) K
        let univ_log := logarithmicUniversalEnvelope m (m + 1) m m C_init C_loop p 1 1 m (2 * m) K
        let env_log := logarithmicExecutionPolyEnvelope m (m + 1) m m C_init C_loop p 1 1 m (2 * m) K
        let asymp_log := asymptoticLogHostScaleEnvelope m (m + 1) m m C_init C_loop p 1 1 m (2 * m) K
        let bivar_log := bivariateLogDegreeEnvelope m (m + 1) m m C_init C_loop p 1 1 m (2 * m) K
        (j = m + 2 * (K + 1) ∧
          U_log ≤ U_bivar ∧
          c_roll.workSteps ≤ 20000 * U_log ^ 4 ∧
          c_roll.bitTraffic ≤ 51200200000 * U_log ^ 8 ∧
          c_roll.peakLiveBits ≤ 12300000000000 * U_log ^ 8 ∧
          c_roll.workSteps ≤ 20000 * U_bivar ^ 4 ∧
          c_roll.bitTraffic ≤ 51200200000 * U_bivar ^ 8 ∧
          c_roll.peakLiveBits ≤ 12300000000000 * U_bivar ^ 8 ∧
          L ≤ bivar_log.layoutWidth ∧
          W'.length ≤ bivar_log.wordGates) ∧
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
            bivar_log.initialEmitTM0Steps bivar_log.initialEmitTM0Steps ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * bivar_log.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * bivar_log.driverLoopBudgetBits ^ 3) ∧
          ExternalTranscriptRunsBounded MG MM C_loop bivar_log.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal)) ∧
        (observedWellFormed prog ∧
          (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
            tr.queries = 0 ∧
            tr.gates ≤ bivar_log.quantumGates ∧
            tr.measurements ≤ bivar_log.quantumMeasurements) ∧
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
              (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A - ((weightedLift S_coal π)^[t + 1] A)))) ∧
        -- Quantum diagonal/off-diagonal coherence decoupling & 1-step annihilation
        ((∀ A : Operator (n + 1),
            (Matrix.trace (A.conjTranspose * A)).re =
              (Matrix.trace ((diagPart A).conjTranspose * diagPart A)).re +
                (Matrix.trace ((offDiagPart A).conjTranspose * offDiagPart A)).re ∧
            weightedLift S_coal π (offDiagPart A) = 0 ∧
            stationaryProjector π (offDiagPart A) = 0 ∧
            stationaryProjector π (diagPart A) = stationaryProjector π A) ∧
          (∀ (t : ℕ) (A : Operator (n + 1)),
            diagPart (((weightedLift S_coal π)^[t]) A) =
              diagPart (((weightedLift S_coal π)^[t]) (diagPart A)) ∧
            (Matrix.trace
              ((((weightedLift S_coal π)^[t]) A).conjTranspose *
                ((weightedLift S_coal π)^[t]) A)).re =
              (Matrix.trace
                ((diagPart (((weightedLift S_coal π)^[t]) (diagPart A))).conjTranspose *
                  diagPart (((weightedLift S_coal π)^[t]) (diagPart A)))).re +
                (Matrix.trace
                  ((offDiagPart (((weightedLift S_coal π)^[t]) A)).conjTranspose *
                    offDiagPart (((weightedLift S_coal π)^[t]) A))).re)) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, hMaster⟩ :=
    uniformCoalescingSource_parameterEliminated_master_endpoint
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, ?_⟩
  intro n m hm hN K ρ hρ
  dsimp only
  have hInst := hMaster hm hN K ρ hρ
  dsimp only at hInst
  obtain ⟨h1, h2, h3⟩ := hInst
  exact ⟨h1, h2, h3,
    ⟨fun A =>
      ⟨frobNormSq_eq_diagPart_add_offDiagPart A,
       weightedLift_coalescingSource_offDiagPart_eq_zero
         (uniformProb n) (uniformProb_pos n) (uniformProb_sum n) A,
       stationaryProjector_offDiagPart (uniformCoalescingLaw n) A,
       stationaryProjector_diagPart (uniformCoalescingLaw n) A⟩,
     fun t A =>
      ⟨diagPart_weightedLift_iter_eq_diagPart_weightedLift_iter_diagPart
         (uniformCoalescingSource n) (uniformCoalescingLaw n) t A,
       weightedLift_iter_frobNormSq_pythagorean
         (uniformCoalescingSource n) (uniformCoalescingLaw n) t A⟩⟩⟩

/-! ## Part 2: Parameter-Eliminated 3-State Refresh-Swap Master Endpoint with Universal Coherence Damping & Cross-Regime Dominance -/

/-- Parameter-eliminated master endpoint for `swapRefreshSource3 num den hnum hle`
(`0 < num ≤ den`, `3 * den < 2 ^ B`, at `m = 2, R = 3, J = 2, p = 4`), uniting
`swapRefreshSource3_parameterEliminated_cesaro_master_endpoint` with:
- Universal `(1 - num / den) ^ t` off-diagonal coherence damping
  `weightedLift_iter_refreshSource_offDiagPart` and `(1 - num / den) ^ (2 * t)` squared Frobenius
  norm scaling `refreshSource_offDiagPart_frobNormSq_eq`,
- Cesàro off-diagonal coherence invariance `offDiagPart (cesaroLift S_ref π t (offDiagPart A)) = cesaroLift S_ref π t (offDiagPart A)`
  and diagonal localization `diagPart (cesaroLift S_ref π t A) = diagPart (cesaroLift S_ref π t (diagPart A))`,
- Cross-regime complexity domination `canonicalSwapRefresh3* C_init C_loop B den K ≤ canonicalLazyRefresh3* C_init C_loop B den K`
  across host scales and all four universal/polynomial/asymptotic/bivariate execution envelopes. -/
theorem swapRefreshSource3_coherence_and_parameterEliminated_endpoint :
    ∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop ∧
      ∀ {m B R J p num den : ℕ} (_hm : m = 2) (hR : R = 3) (hJ2 : J = 2) (hp : p = 4)
        (hnum : 0 < num) (hle : num ≤ den)
        (hB_lt : 3 * den < 2 ^ B) (K : ℕ)
        (ρ : Operator 3) (_hρ : IsDensityOperator ρ),
        let hJ : 3 ≤ 2 ^ J := swapRefresh3_J_le hJ2
        let hB : 0 < B := swapRefresh3_B_pos hnum hle hB_lt
        let hcap : R + J = p + 1 := swapRefresh3_cap_eq hR hJ2 hp
        let S_ref := swapRefreshSource3 num den hnum hle
        let G := swapRefreshGrandRep3 num den hnum hle
        let π := swapRefreshLaw3 num den hnum hle
        let P := swapRefreshWeightedSlots3 num den hnum hle hJ
        let D := swapRefreshFields3 num den
        let α := (num : ℝ) / (den : ℝ)
        let j := positiveHeightMixingSchedule 1 den 2 K
        let k := registeredScanLogCountPrecision p 1 den 2 4 K
        let b := registeredScanLogAngleBits p 1 den 2 K
        let hb := pos_registeredScanLogAngleBits p 1 den 2 K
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
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes
          (GrandDAGScan.block image pre).nodes
        let W' := partialCleanupWordFromTables (3 + 3) imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let ws := GrandObserved.seedWires e
        let V := GrandReturned.swapWord e
        let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes
          (GrandDAGScan.block image pre).nodes
        let prog := repeatedProgramFromTables (3 + 3) imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let ch := RegisteredScan.repeatedChannelFromTables
          (3 + 3) imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let I := RegisteredScanObserved.inputFrame g image pre b hb 3
        let Y := ch.map (I * ρ * I.conjTranspose)
        let ε : ℝ := (1 / 2 : ℝ) ^ K
        let c_roll := fullSourceRollingCost imageT preT probT ratioT k b
        let U_log := logarithmicHostScalePoly m B R J p 1 den 2 4 K
        let U_bivar := bivariateLogHostScaleBound m B R J p 1 den 2 4 K
        let prim_log := logarithmicPrimitiveEnvelope m B R J G P.lookup D C_init C_loop p 1 den 2 4 K
        let univ_log := logarithmicUniversalEnvelope m B R J C_init C_loop p 1 den 2 4 K
        let env_log := logarithmicExecutionPolyEnvelope m B R J C_init C_loop p 1 den 2 4 K
        let asymp_log := asymptoticLogHostScaleEnvelope m B R J C_init C_loop p 1 den 2 4 K
        let bivar_log := bivariateLogDegreeEnvelope m B R J C_init C_loop p 1 den 2 4 K
        (j = den * (2 + 2 * (K + 1)) ∧
          U_log ≤ U_bivar ∧
          c_roll.workSteps ≤ 20000 * U_log ^ 4 ∧
          c_roll.bitTraffic ≤ 51200200000 * U_log ^ 8 ∧
          c_roll.peakLiveBits ≤ 12300000000000 * U_log ^ 8 ∧
          c_roll.workSteps ≤ 20000 * U_bivar ^ 4 ∧
          c_roll.bitTraffic ≤ 51200200000 * U_bivar ^ 8 ∧
          c_roll.peakLiveBits ≤ 12300000000000 * U_bivar ^ 8 ∧
          L ≤ bivar_log.layoutWidth ∧
          W'.length ≤ bivar_log.wordGates) ∧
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
            bivar_log.initialEmitTM0Steps bivar_log.initialEmitTM0Steps ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * bivar_log.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * bivar_log.driverLoopBudgetBits ^ 3) ∧
          ExternalTranscriptRunsBounded MG MM C_loop bivar_log.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal)) ∧
        (observedWellFormed prog ∧
          (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
            tr.queries = 0 ∧
            tr.gates ≤ bivar_log.quantumGates ∧
            tr.measurements ≤ bivar_log.quantumMeasurements) ∧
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
              (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A - ((weightedLift S_ref π)^[t + 1] A)))) ∧
        -- Universal off-diagonal coherence damping, Cesàro decoupling & cross-regime domination
        ((∀ (t : ℕ) (A : Operator 3),
            ((weightedLift S_ref π)^[t]) (offDiagPart A) =
              (((1 - α) ^ t : ℝ) : ℂ) • ((weightedLift swapSource3 swapLaw3)^[t]) (offDiagPart A) ∧
            (Matrix.trace
              ((((weightedLift S_ref π)^[t]) (offDiagPart A)).conjTranspose *
                ((weightedLift S_ref π)^[t]) (offDiagPart A))).re =
              (1 - α) ^ (2 * t) *
                (Matrix.trace
                  ((((weightedLift swapSource3 swapLaw3)^[t]) (offDiagPart A)).conjTranspose *
                    ((weightedLift swapSource3 swapLaw3)^[t]) (offDiagPart A))).re ∧
            offDiagPart (cesaroLift S_ref π t (offDiagPart A)) =
              cesaroLift S_ref π t (offDiagPart A) ∧
            diagPart (cesaroLift S_ref π t A) =
              diagPart (cesaroLift S_ref π t (diagPart A))) ∧
          (canonicalSwapRefresh3LogHostScale B den K ≤ canonicalLazyRefresh3LogHostScale B den K ∧
            canonicalSwapRefresh3BivariateScale B den K ≤ canonicalLazyRefresh3BivariateScale B den K ∧
            (canonicalSwapRefresh3UniversalEnvelope C_init C_loop B den K).Le
              (canonicalLazyRefresh3UniversalEnvelope C_init C_loop B den K) ∧
            (canonicalSwapRefresh3PolyEnvelope C_init C_loop B den K).Le
              (canonicalLazyRefresh3PolyEnvelope C_init C_loop B den K) ∧
            (canonicalSwapRefresh3AsymptoticEnvelope C_init C_loop B den K).Le
              (canonicalLazyRefresh3AsymptoticEnvelope C_init C_loop B den K) ∧
            (canonicalSwapRefresh3BivariateEnvelope C_init C_loop B den K).Le
              (canonicalLazyRefresh3BivariateEnvelope C_init C_loop B den K))) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, hMaster⟩ :=
    swapRefreshSource3_parameterEliminated_cesaro_master_endpoint
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, ?_⟩
  intro m B R J p num den hm hR hJ2 hp hnum hle hB_lt K ρ hρ
  dsimp only
  have hInst := hMaster hm hR hJ2 hp hnum hle hB_lt K ρ hρ
  dsimp only at hInst
  obtain ⟨h1, h2, h3⟩ := hInst
  exact ⟨h1, h2, h3,
    ⟨fun t A =>
      ⟨weightedLift_iter_refreshSource_offDiagPart swapSource3 swapLaw3
         ((num : ℝ) / (den : ℝ)) (rat_div_nonneg num den) (rat_div_le_one num den hle) t A,
       refreshSource_offDiagPart_frobNormSq_eq swapSource3 swapLaw3
         ((num : ℝ) / (den : ℝ)) (rat_div_nonneg num den) (rat_div_le_one num den hle) t A,
       offDiagPart_cesaroLift_offDiagPart
         (swapRefreshSource3 num den hnum hle) (swapRefreshLaw3 num den hnum hle) t A,
       diagPart_cesaroLift_eq_diagPart_cesaroLift_diagPart
         (swapRefreshSource3 num den hnum hle) (swapRefreshLaw3 num den hnum hle) t A⟩,
     ⟨canonicalSwapRefresh3LogHostScale_le_lazyRefresh3 B den K,
      canonicalSwapRefresh3BivariateScale_le_lazyRefresh3 B den K,
      canonicalSwapRefresh3UniversalEnvelope_le_lazyRefresh3 C_init C_loop B den K,
      canonicalSwapRefresh3PolyEnvelope_le_lazyRefresh3 C_init C_loop B den K,
      canonicalSwapRefresh3AsymptoticEnvelope_le_lazyRefresh3 C_init C_loop B den K,
      canonicalSwapRefresh3BivariateEnvelope_le_lazyRefresh3 C_init C_loop B den K⟩⟩⟩

/-! ## Part 3: Canonical 3-State Lazy-Refresh Parameter-Eliminated Master Endpoint (`lazyRefreshSwap3_parameterEliminated_master_endpoint`) -/
/-- Parameter-eliminated master endpoint for the canonical 3-state two-parameter lazy-refresh
regime (`lazyRefreshSource swapSource3 swapLaw3`, `lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q`)
with rational parameters `α_lazy_q, α_ref_q : ℚ` and refresh-horizon denominator `den_ref`
(`0 < num_ref ≤ den_ref`, `3 * den_ref < 2 ^ B`), uniting:
1. Five-level canonical lazy-refresh envelope chain `prim_lazy ≤ univ_lazy ≤ poly_lazy ≤ asymp_lazy ≤ bivar_lazy`
   and six-level parameter-eliminated actual-to-bivariate execution hierarchy
   `canonicalLazyRefresh3_six_level_parameter_eliminated_hierarchy` (`m = 2, R = 3, J = 0, p = 2`,
   with `0 < B` discharged automatically from `3 * den_ref < 2 ^ B`),
2. Cross-regime domination `canonicalSwapRefresh3* C_init C_loop B den_ref K ≤ canonicalLazyRefresh3* C_init C_loop B den_ref K`
   across Universal, Poly, Asymptotic, and Bivariate execution envelopes,
3. Shared-register rational lazy-refresh compilation, detailed balance, simultaneous aperiodicity
   and Doeblin minorization, sharpened Poincaré inequality, variance contraction, and compiled
   Cesàro precision budget (`sharedRationalLazyRefreshSwap3_master_synthesis`),
4. Universal `(1 - α_ref_q) ^ t` quantum off-diagonal coherence damping
   `weightedLift_iter_lazyRefreshSource_offDiagPart`, $t$-step Pythagorean Frobenius decomposition
   `weightedLift_iter_frobNormSq_pythagorean`, and Cesàro off-diagonal coherence invariance
   `offDiagPart_cesaroLift_offDiagPart`. -/
theorem lazyRefreshSwap3_parameterEliminated_master_endpoint
    (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    {num_ref den_ref B : ℕ}
    (hnum_ref : 0 < num_ref) (hle_ref : num_ref ≤ den_ref)
    (hB_lt : 3 * den_ref < 2 ^ B)
    (C_init C_loop K : ℕ) :
    let hB : 0 < B := swapRefresh3_B_pos hnum_ref hle_ref hB_lt
    let S_lr := lazyRefreshSource swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
    let π_lr := lazyRefreshLaw swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
    let S_lazy := lazySource swapSource3 (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0)
    let π_lazy := lazyLaw swapSource3 (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) swapLaw3
    -- (1) Parameter-eliminated 5-level envelope chain & 6-level execution ledger hierarchy
    (∀ {n κ : ℕ} {S : CouplingSource (Fin n)}
      (G : GrandRepresentation S κ)
      (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
      (D : GrandNumericalFields n κ),
      let k := canonicalLazyRefresh3CountPrecision den_ref K
      let b := canonicalLazyRefresh3AngleBits den_ref K
      let hb := pos_canonicalLazyRefresh3AngleBits den_ref K
      let j := canonicalLazyRefresh3MixingSteps den_ref K
      let imageT := synthImageTable G 2 3
      let image := synthImageBlock G 2 3
      let preT := synthPreimageTable 2 3 0 lookup
      let pre := synthPreimageBlock 2 3 0 lookup
      let probT := synthProbTable D 3 B
      let prob := synthProbBlock D 3 B
      let ratioT := synthRatioTable D 2 B
      let ratio := synthRatioBlock D 2 B
      let himage := matches_synthImageTable G 2 3
      let hpre := matches_synthPreimageTable 2 3 0 lookup
      let hprob := matches_synthProbTable D 3 B
      let hratio := matches_synthRatioTable D 2 B
      let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB (rfl : 3 + 0 = 2 + 1)
      let e := RegisteredScanCleanupLayout.wires g b hb (rfl : 3 + 0 = 2 + 1) pre.nodes
        (GrandDAGScan.block image pre).nodes
      let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
        k hB (rfl : 3 + 0 = 2 + 1) b hb himage hpre hprob hratio
      let ws := GrandObserved.seedWires e
      let V := GrandReturned.swapWord e
      let prog := repeatedProgramFromTables κ imageT image preT pre probT prob ratioT ratio
        k hB (rfl : 3 + 0 = 2 + 1) b hb himage hpre hprob hratio j
      let prim := canonicalLazyRefresh3PrimitiveEnvelope G lookup D C_init C_loop B den_ref K
      let univ := canonicalLazyRefresh3UniversalEnvelope C_init C_loop B den_ref K
      let poly := canonicalLazyRefresh3PolyEnvelope C_init C_loop B den_ref K
      let asymp := canonicalLazyRefresh3AsymptoticEnvelope C_init C_loop B den_ref K
      let bivar := canonicalLazyRefresh3BivariateEnvelope C_init C_loop B den_ref K
      (canonicalLazyRefresh3LogHostScale B den_ref K ≤
          canonicalLazyRefresh3BivariateScale B den_ref K ∧
        prim.Le univ ∧ univ.Le poly ∧ poly.Le asymp ∧ asymp.Le bivar ∧ prim.Le bivar) ∧
      (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr,
        FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
        ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
        tr ∈ observedTraces 1 prog ψ →
        let actual := actualExecutionLedger κ imageT image preT pre probT prob ratioT ratio
          k hB (rfl : 3 + 0 = 2 + 1) b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr
        actual.Le prim ∧ prim.Le univ ∧ univ.Le poly ∧ poly.Le asymp ∧ asymp.Le bivar ∧
        actual.Le poly ∧ actual.Le asymp ∧ actual.Le bivar)) ∧
    -- (2) Cross-regime envelope comparison (SwapRefresh3 ≤ LazyRefresh3)
    ((canonicalSwapRefresh3UniversalEnvelope C_init C_loop B den_ref K).Le
        (canonicalLazyRefresh3UniversalEnvelope C_init C_loop B den_ref K) ∧
      (canonicalSwapRefresh3PolyEnvelope C_init C_loop B den_ref K).Le
        (canonicalLazyRefresh3PolyEnvelope C_init C_loop B den_ref K) ∧
      (canonicalSwapRefresh3AsymptoticEnvelope C_init C_loop B den_ref K).Le
        (canonicalLazyRefresh3AsymptoticEnvelope C_init C_loop B den_ref K) ∧
      (canonicalSwapRefresh3BivariateEnvelope C_init C_loop B den_ref K).Le
        (canonicalLazyRefresh3BivariateEnvelope C_init C_loop B den_ref K)) ∧
    -- (3) Shared rational lazy-refresh compilation, sharpened Poincaré & Cesàro trajectory budget
    (∀ {D : ℕ} {B_M k : ℕ}
      (_hk : trajectoryCompilationPrecision (quantitativeMixingSteps den_ref 2 (K + 1)) B_M K ≤ k)
      (T : RoundedTargets 3)
      (_hT : compileTargets 3 (lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q)
        (lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q) k = some T)
      (s q : ℕ) (_hq : sharedFullBankSelectorBits 3 T.registerBits k ≤ q)
      (_hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
      (_hn_s : 3 ≤ 2 ^ s)
      (checked : Fin 3 → CheckedCompletion (2 ^ T.registerBits))
      (_hchk : ∀ x : Fin 3, compileCheckedBlock T k x = some (checked x))
      (_hN : (1 : ℝ) ≤ (den_ref : ℝ) * (α_ref_q : ℝ))
      (A : Operator 3) (_hA : A.PosSemidef) (_htr : Matrix.trace A = 1)
      (Enc : Operator 3 →ₗ[ℂ] Operator D)
      (_hEnc : ∀ B : Operator 3, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
      (Φ_step : Operator D →ₗ[ℂ] Operator D)
      (_hcontract : ∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
      (δ_step : ℝ)
      (_hlocal : ∀ m : ℕ,
        Matrix.traceNorm
            (Φ_step (Enc (((weightedLift S_lr π_lr)^[m]) A)) -
              Enc (((weightedLift S_lr π_lr)^[m + 1]) A)) / 2 ≤
          δ_step)
      (_hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))),
      let t := quantitativeMixingSteps den_ref 2 (K + 1)
      let K_ideal := idealStepKraus S_lr π_lr
        (lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q) T
      S_lr.DetailedBalanced swapLaw3.prob ∧
      CompletelyPositive (weightedMap S_lr π_lr) ∧
      Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget swapLaw3)) / 2 ≤
        (1 / 2 : ℝ) ^ K ∧
      compiledCesaroChannel K_ideal t A = cesaroLift S_lr π_lr t A ∧
      (∀ {γ : ℝ},
        (∀ g : Fin 3 → ℝ,
          γ * stationaryVariance swapLaw3.prob g ≤ dirichletForm swapSource3 swapLaw3.prob g) →
        ∀ f : Fin 3 → ℝ,
          ((α_ref_q : ℝ) + (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * γ) *
              stationaryVariance swapLaw3.prob f ≤
            dirichletForm S_lr swapLaw3.prob f) ∧
      (∀ f : Fin 3 → ℝ,
        stationaryVariance swapLaw3.prob (iterKernelAct S_lr t f) ≤
          (1 - (α_ref_q : ℝ)) ^ (2 * t) * stationaryVariance swapLaw3.prob f)) ∧
    -- (4) Quantum diagonal/off-diagonal coherence decoupling & damping
    (∀ (t : ℕ) (A : Operator 3),
      weightedLift S_lr π_lr (offDiagPart A) =
        ((1 - (α_ref_q : ℝ) : ℝ) : ℂ) • (((α_lazy_q : ℝ) : ℂ) • offDiagPart A) +
          ((1 - (α_ref_q : ℝ) : ℝ) : ℂ) •
            (((1 - (α_lazy_q : ℝ) : ℝ) : ℂ) • weightedLift swapSource3 swapLaw3 (offDiagPart A)) ∧
      ((weightedLift S_lr π_lr)^[t]) (offDiagPart A) =
        (((1 - (α_ref_q : ℝ)) ^ t : ℝ) : ℂ) • ((weightedLift S_lazy π_lazy)^[t]) (offDiagPart A) ∧
      (Matrix.trace
        ((((weightedLift S_lr π_lr)^[t]) A).conjTranspose *
          ((weightedLift S_lr π_lr)^[t]) A)).re =
        (Matrix.trace
          ((diagPart (((weightedLift S_lr π_lr)^[t]) (diagPart A))).conjTranspose *
            diagPart (((weightedLift S_lr π_lr)^[t]) (diagPart A)))).re +
          (Matrix.trace
            ((offDiagPart (((weightedLift S_lr π_lr)^[t]) A)).conjTranspose *
              offDiagPart (((weightedLift S_lr π_lr)^[t]) A))).re ∧
      diagPart (cesaroLift S_lr π_lr t (offDiagPart A)) = 0 ∧
      offDiagPart (cesaroLift S_lr π_lr t (offDiagPart A)) =
        cesaroLift S_lr π_lr t (offDiagPart A)) := by
  dsimp only
  have hB : 0 < B := swapRefresh3_B_pos hnum_ref hle_ref hB_lt
  refine ⟨fun G lookup D => ?_,
    ⟨canonicalSwapRefresh3UniversalEnvelope_le_lazyRefresh3 C_init C_loop B den_ref K,
     canonicalSwapRefresh3PolyEnvelope_le_lazyRefresh3 C_init C_loop B den_ref K,
     canonicalSwapRefresh3AsymptoticEnvelope_le_lazyRefresh3 C_init C_loop B den_ref K,
     canonicalSwapRefresh3BivariateEnvelope_le_lazyRefresh3 C_init C_loop B den_ref K⟩,
    fun hk T hT s q hq hs hn_s checked hchk hN A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step => ?_,
    fun t A =>
      ⟨weightedLift_lazyRefreshSource_offDiagPart swapSource3 swapLaw3
         (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1 A,
       weightedLift_iter_lazyRefreshSource_offDiagPart swapSource3 swapLaw3
         (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1 t A,
       weightedLift_iter_frobNormSq_pythagorean _ _ t A,
       diagPart_cesaroLift_offDiagPart_eq_zero _ _ t A,
       offDiagPart_cesaroLift_offDiagPart _ _ t A⟩⟩
  · have h5 := canonicalLazyRefresh3_envelope_five_level_chain G lookup D C_init C_loop B den_ref K
    exact ⟨⟨canonicalLazyRefresh3LogHostScale_le_bivariateScale B den_ref K,
      h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2.2.2⟩,
      fun k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace =>
        canonicalLazyRefresh3_six_level_parameter_eliminated_hierarchy
          G lookup D hB C_init C_loop den_ref K h₀ htr htrace⟩
  · have hSyn := sharedRationalLazyRefreshSwap3_master_synthesis (R := Unit)
      α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hk T hT s q hq hs hn_s checked hchk hN
      A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
    exact ⟨hSyn.2.1.2.1, hSyn.2.1.2.2.1, hSyn.2.2.2.1.2.2.2.2,
      hSyn.2.2.2.2.1.1, hSyn.2.2.2.2.2.1.2,
      fun f => (hSyn.2.2.2.2.2.1.1 f).2.2⟩
/-! ## Part 4: Grand Six-Pillar Multi-Regime and Quantum Coherence Master Synthesis (`registered_scan_complete_multi_regime_and_coherence_master_synthesis`) -/

/-- Flagship six-pillar synthesis theorem uniting:
- **Pillar 1 (G1 Algebraic & Phase-Lattice Characterization)**: `GeneralChannelEndpoint` and
  `general_cp_unique_pure_iff`,
- **Pillar 2 (Complete Parameter-Eliminated Endpoints across All Four Canonical Regimes)**:
  `uniformCoalescingSource_coherence_and_parameterEliminated_endpoint`,
  `swapSource3_parameterEliminated_master_endpoint`,
  `swapRefreshSource3_coherence_and_parameterEliminated_endpoint`, and
  `lazyRefreshSwap3_parameterEliminated_master_endpoint`,
- **Pillar 3 (Multi-Regime Lazy-Refresh and Inverse-Refresh-Rate Horizon Ledgers)**:
  `grandDAG_lazyRefresh_and_multiRegime_master_synthesis`,
- **Pillar 4 (Shared Rational Lazy-Refresh & Compiled Cesàro Synthesis)**:
  `sharedRationalLazyRefresh_master_synthesis` and
  `sharedRationalLazyRefreshSwap3_master_synthesis`,
- **Pillar 5 (General Reversible Spectral and Lazy-Refresh Bridge)**:
  `general_reversible_lazyRefresh_master_synthesis`,
- **Pillar 6 (General Quantum Coherence Decay and Diagonal/Off-Diagonal Projector Decoupling)**:
  `general_quantum_coherence_and_diagonal_decoupling_synthesis`. -/
theorem registered_scan_complete_multi_regime_and_coherence_master_synthesis :
    -- Pillar 1: G1 Algebraic & Integer Phase-Lattice Characterization
    (GeneralChannelEndpoint ∧
      ∀ (n : ℕ) (S : CouplingSource (Fin n)) (π : StationaryLaw S)
        (_hi : Irreducible S) (o : Fin n),
        (CompletelyPositive (weightedMap S π) ∧
          ∀ A, IsPureDensityOperator A → weightedLift S π A = A → A = sourceTarget π) ↔
          (reshuffled S).PosSemidef ∧ phaseLattice S o = ⊤) ∧
    -- Pillar 2: Complete Parameter-Eliminated Endpoints across All Canonical Regimes
    ((∃ (q_init : ℕ) (_M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
        (qL : ℕ) (_ML : TM0.Machine Symbol (Fin (qL + 1)))
        (qG : ℕ) (_MG : TM0.Machine Symbol (Fin (qG + 1)))
        (qM : ℕ) (_MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
        0 < C_init ∧ 0 < C_loop ∧
        ∀ {n m : ℕ} (hm : 0 < m) (hN : n + 1 ≤ 2 ^ m) (K : ℕ)
          (ρ : Operator (n + 1)) (_hρ : IsDensityOperator ρ),
          let S_coal := uniformCoalescingSource n
          let G := uniformCoalescingGrandRep n
          let π := uniformCoalescingLaw n
          let P := coalescingWeightedSlots n m hN
          let D := uniformCoalescingFields n
          let p := 2 * m - 1
          let hB : 0 < m + 1 := Nat.succ_pos m
          let hcap : m + m = p + 1 := coalescing_full_cap_eq hm
          let j := positiveHeightMixingSchedule 1 1 m K
          let k := registeredScanLogCountPrecision p 1 1 m (2 * m) K
          let b := registeredScanLogAngleBits p 1 1 m K
          let hb := pos_registeredScanLogAngleBits p 1 1 m K
          let imageT := synthImageTable G m m
          let image := synthImageBlock G m m
          let preT := synthPreimageTable m m m P.lookup
          let pre := synthPreimageBlock m m m P.lookup
          let probT := synthProbTable D m (m + 1)
          let prob := synthProbBlock D m (m + 1)
          let ratioT := synthRatioTable D m (m + 1)
          let ratio := synthRatioBlock D m (m + 1)
          let himage := matches_synthImageTable G m m
          let hpre := matches_synthPreimageTable m m m P.lookup
          let hprob := matches_synthProbTable D m (m + 1)
          let hratio := matches_synthRatioTable D m (m + 1)
          let g := RegisteredScanSourceBank.leafArray (n + 1) pre prob ratio k hB hcap
          let ch := RegisteredScan.repeatedChannelFromTables
            (n + 1) imageT image preT pre probT prob ratioT ratio
            k hB hcap b hb himage hpre hprob hratio j
          let I := RegisteredScanObserved.inputFrame g image pre b hb (n + 1)
          let Y := ch.map (I * ρ * I.conjTranspose)
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ (1 / 2 : ℝ) ^ K ∧
          (∀ A : Operator (n + 1),
            weightedLift S_coal π (offDiagPart A) = 0 ∧
            stationaryProjector π (offDiagPart A) = 0)) ∧
      (∀ (C_init C_loop N_ε K : ℕ),
        let G := swapGrandRep
        let lookup := (swapWeightedSlots3 (2 ^ 0)).lookup
        let D := swapNumericalFields3
        let π := swapLaw3
        let prim := canonicalSwapRefresh3PrimitiveEnvelope G lookup D C_init C_loop 2 N_ε K
        let bivar := canonicalSwapRefresh3BivariateEnvelope C_init C_loop 2 N_ε K
        prim.Le bivar ∧
        swapSource3.AmplitudeReversible π.prob ∧
        (∀ (t : ℕ) (A : Operator 3),
          cesaroLift swapSource3 π t A - weightedLift swapSource3 π (cesaroLift swapSource3 π t A) =
            (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A - ((weightedLift swapSource3 π)^[t + 1] A)))) ∧
      (∃ (q_init : ℕ) (_M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
        (qL : ℕ) (_ML : TM0.Machine Symbol (Fin (qL + 1)))
        (qG : ℕ) (_MG : TM0.Machine Symbol (Fin (qG + 1)))
        (qM : ℕ) (_MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
        0 < C_init ∧ 0 < C_loop ∧
        ∀ {m B R J p num den : ℕ} (_hm : m = 2) (hR : R = 3) (hJ2 : J = 2) (hp : p = 4)
          (hnum : 0 < num) (hle : num ≤ den)
          (hB_lt : 3 * den < 2 ^ B) (K : ℕ)
          (ρ : Operator 3) (_hρ : IsDensityOperator ρ),
          let hJ : 3 ≤ 2 ^ J := swapRefresh3_J_le hJ2
          let hB : 0 < B := swapRefresh3_B_pos hnum hle hB_lt
          let hcap : R + J = p + 1 := swapRefresh3_cap_eq hR hJ2 hp
          let S_ref := swapRefreshSource3 num den hnum hle
          let G := swapRefreshGrandRep3 num den hnum hle
          let π := swapRefreshLaw3 num den hnum hle
          let P := swapRefreshWeightedSlots3 num den hnum hle hJ
          let D := swapRefreshFields3 num den
          let α := (num : ℝ) / (den : ℝ)
          let j := positiveHeightMixingSchedule 1 den 2 K
          let k := registeredScanLogCountPrecision p 1 den 2 4 K
          let b := registeredScanLogAngleBits p 1 den 2 K
          let hb := pos_registeredScanLogAngleBits p 1 den 2 K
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
          let ch := RegisteredScan.repeatedChannelFromTables
            (3 + 3) imageT image preT pre probT prob ratioT ratio
            k hB hcap b hb himage hpre hprob hratio j
          let I := RegisteredScanObserved.inputFrame g image pre b hb 3
          let Y := ch.map (I * ρ * I.conjTranspose)
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ (1 / 2 : ℝ) ^ K ∧
          (∀ (t : ℕ) (A : Operator 3),
            ((weightedLift S_ref π)^[t]) (offDiagPart A) =
              (((1 - α) ^ t : ℝ) : ℂ) • ((weightedLift swapSource3 swapLaw3)^[t]) (offDiagPart A)) ∧
          (canonicalSwapRefresh3BivariateEnvelope C_init C_loop B den K).Le
            (canonicalLazyRefresh3BivariateEnvelope C_init C_loop B den K)) ∧
      (∀ (α_lazy_q α_ref_q : ℚ)
        (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
        (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
        {num_ref den_ref B : ℕ}
        (_hnum_ref : 0 < num_ref) (_hle_ref : num_ref ≤ den_ref)
        (_hB_lt : 3 * den_ref < 2 ^ B)
        (C_init C_loop K : ℕ),
        let S_lr := lazyRefreshSource swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
        let π_lr := lazyRefreshLaw swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
        let S_lazy := lazySource swapSource3 (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0)
        let π_lazy := lazyLaw swapSource3 (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) swapLaw3
        ((canonicalSwapRefresh3UniversalEnvelope C_init C_loop B den_ref K).Le
          (canonicalLazyRefresh3UniversalEnvelope C_init C_loop B den_ref K) ∧
         (canonicalSwapRefresh3BivariateEnvelope C_init C_loop B den_ref K).Le
          (canonicalLazyRefresh3BivariateEnvelope C_init C_loop B den_ref K)) ∧
        (∀ (t : ℕ) (A : Operator 3),
          ((weightedLift S_lr π_lr)^[t]) (offDiagPart A) =
            (((1 - (α_ref_q : ℝ)) ^ t : ℝ) : ℂ) •
              ((weightedLift S_lazy π_lazy)^[t]) (offDiagPart A)))) ∧
    -- Pillar 3: Multi-Regime Lazy-Refresh and Inverse-Refresh-Rate Horizon Ledgers
    (((∀ (n m L : ℕ)
        (e : GrandDAGWord.Wires m 0 0
          (synthPreimageBlock m 0 0 (identityWeightedSlots n 1).lookup).nodes
          (GrandDAGScan.block (synthImageBlock (identityGrandRep n) m 0)
            (synthPreimageBlock m 0 0 (identityWeightedSlots n 1).lookup)).nodes ↪ Fin L),
        (universalSingletonWord (identityGrandRep n) (identityWeightedSlots n 1) e).length ≤
          cardinalitySingletonGatePoly m) ∧
      (∀ {C_init C_loop B N₁ N₂ K : ℕ},
        N₁ ≤ N₂ →
        (canonicalSwapRefresh3BivariateEnvelope C_init C_loop B N₁ K).Le
          (canonicalLazyRefresh3BivariateEnvelope C_init C_loop B N₂ K))) ∧
      (∀ {n κ : ℕ} {S : CouplingSource (Fin n)}
        (G_swap : GrandRepresentation S κ)
        (lookup_swap : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
        (D_swap : GrandNumericalFields n κ)
        (G_lazy : GrandRepresentation S κ)
        (lookup_lazy : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
        (D_lazy : GrandNumericalFields n κ)
        (C_init C_loop B N_ε K : ℕ),
        let prim_swap := canonicalSwapRefresh3PrimitiveEnvelope G_swap lookup_swap D_swap
          C_init C_loop B N_ε K
        let prim_lazy := canonicalLazyRefresh3PrimitiveEnvelope G_lazy lookup_lazy D_lazy
          C_init C_loop B N_ε K
        let univ_lazy := canonicalLazyRefresh3UniversalEnvelope C_init C_loop B N_ε K
        let poly_lazy := canonicalLazyRefresh3PolyEnvelope C_init C_loop B N_ε K
        let asymp_lazy := canonicalLazyRefresh3AsymptoticEnvelope C_init C_loop B N_ε K
        let bivar_lazy := canonicalLazyRefresh3BivariateEnvelope C_init C_loop B N_ε K
        canonicalLazyRefresh3LogHostScale B N_ε K ≤ canonicalLazyRefresh3BivariateScale B N_ε K ∧
        prim_lazy.Le univ_lazy ∧
        univ_lazy.Le poly_lazy ∧
        poly_lazy.Le asymp_lazy ∧
        asymp_lazy.Le bivar_lazy ∧
        prim_lazy.Le bivar_lazy ∧
        prim_swap.Le univ_lazy ∧
        prim_swap.Le bivar_lazy) ∧
      (∀ {n κ m B R J : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S κ)
        (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
        (D : GrandNumericalFields n κ)
        (C_init C_loop p r_step den₁ den₂ B_c B_M K : ℕ),
        den₁ ≤ den₂ →
        (rationalRefreshHorizonPrimitiveEnvelope m B R J G lookup D
            C_init C_loop p r_step den₁ B_c B_M K).Le
          (rationalRefreshHorizonPrimitiveEnvelope m B R J G lookup D
            C_init C_loop p r_step den₂ B_c B_M K) ∧
        (rationalRefreshHorizonUniversalEnvelope m B R J
            C_init C_loop p r_step den₁ B_c B_M K).Le
          (rationalRefreshHorizonUniversalEnvelope m B R J
            C_init C_loop p r_step den₂ B_c B_M K) ∧
        (rationalRefreshHorizonPolyEnvelope m B R J
            C_init C_loop p r_step den₁ B_c B_M K).Le
          (rationalRefreshHorizonPolyEnvelope m B R J
            C_init C_loop p r_step den₂ B_c B_M K) ∧
        (rationalRefreshHorizonAsymptoticEnvelope m B R J
            C_init C_loop p r_step den₁ B_c B_M K).Le
          (rationalRefreshHorizonAsymptoticEnvelope m B R J
            C_init C_loop p r_step den₂ B_c B_M K) ∧
        (rationalRefreshHorizonBivariateEnvelope m B R J
            C_init C_loop p r_step den₁ B_c B_M K).Le
          (rationalRefreshHorizonBivariateEnvelope m B R J
            C_init C_loop p r_step den₂ B_c B_M K))) ∧
    -- Pillar 4: Shared Rational Lazy-Refresh & Compiled Cesàro Synthesis
    ((∀ {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
        (_hCP : CompletelyPositive (weightedMap S π))
        (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
        (π_q : Fin n → ℚ)
        (_hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
        (_hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
        (_hπ : ∀ x, (π_q x : ℝ) = π.prob x)
        (_hDB_q : IsRationalDetailedBalanced P π_q)
        (α_lazy_q α_ref_q : ℚ)
        (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
        (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
        {N_ε B_c B_M K k : ℕ}
        (_hk : trajectoryCompilationPrecision (quantitativeMixingSteps N_ε B_c (K + 1)) B_M K ≤ k)
        (T : RoundedTargets n)
        (_hT : compileTargets n (lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q)
          (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q) k = some T)
        (s q : ℕ) (_hq : sharedFullBankSelectorBits n T.registerBits k ≤ q)
        (_hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
        (_hn_s : n ≤ 2 ^ s)
        (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
        (_hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
        (_hN : (1 : ℝ) ≤ (N_ε : ℝ) * (α_ref_q : ℝ))
        {C_dom : ℝ} (_hC0 : 0 ≤ C_dom) (_hCB : C_dom ≤ (2 : ℝ) ^ B_c)
        (_hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x)
        (A : Operator n) (_hA : A.PosSemidef) (_htr : Matrix.trace A = 1)
        (Enc : Operator n →ₗ[ℂ] Operator D)
        (_hEnc : ∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
        (Φ_step : Operator D →ₗ[ℂ] Operator D)
        (_hcontract : ∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
        (δ_step : ℝ)
        (_hlocal : ∀ m : ℕ,
          Matrix.traceNorm
              (Φ_step
                  (Enc (((weightedLift
                    (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
                    (lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m]) A)) -
                Enc (((weightedLift
                  (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
                  (lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m + 1]) A)) / 2 ≤
            δ_step)
        (_hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))),
        let S_lr := lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
        let π_lr := lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
        let t := quantitativeMixingSteps N_ε B_c (K + 1)
        let K_ideal := idealStepKraus S_lr π_lr
          (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q) T
        Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
          (1 / 2 : ℝ) ^ K ∧
        compiledCesaroChannel K_ideal t A = cesaroLift S_lr π_lr t A ∧
        (∀ {γ : ℝ},
          (∀ g : Fin n → ℝ, γ * stationaryVariance π.prob g ≤ dirichletForm S π.prob g) →
          ∀ f : Fin n → ℝ,
            ((α_ref_q : ℝ) + (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * γ) *
                stationaryVariance π.prob f ≤
              dirichletForm S_lr π.prob f)) ∧
      (∀ {D : ℕ} (α_lazy_q α_ref_q : ℚ)
        (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
        (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
        {N_ε B_M K k : ℕ}
        (_hk : trajectoryCompilationPrecision (quantitativeMixingSteps N_ε 2 (K + 1)) B_M K ≤ k)
        (T : RoundedTargets 3)
        (_hT : compileTargets 3 (lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q)
          (lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q) k = some T)
        (s q : ℕ) (_hq : sharedFullBankSelectorBits 3 T.registerBits k ≤ q)
        (_hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
        (_hn_s : 3 ≤ 2 ^ s)
        (checked : Fin 3 → CheckedCompletion (2 ^ T.registerBits))
        (_hchk : ∀ x : Fin 3, compileCheckedBlock T k x = some (checked x))
        (_hN : (1 : ℝ) ≤ (N_ε : ℝ) * (α_ref_q : ℝ))
        (A : Operator 3) (_hA : A.PosSemidef) (_htr : Matrix.trace A = 1)
        (Enc : Operator 3 →ₗ[ℂ] Operator D)
        (_hEnc : ∀ B : Operator 3, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
        (Φ_step : Operator D →ₗ[ℂ] Operator D)
        (_hcontract : ∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
        (δ_step : ℝ)
        (_hlocal : ∀ m : ℕ,
          Matrix.traceNorm
              (Φ_step
                  (Enc (((weightedLift
                    (lazyRefreshSource swapSource3 swapLaw3
                      (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
                    (lazyRefreshLaw swapSource3 swapLaw3
                      (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m]) A)) -
                Enc (((weightedLift
                  (lazyRefreshSource swapSource3 swapLaw3
                    (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
                  (lazyRefreshLaw swapSource3 swapLaw3
                    (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m + 1]) A)) / 2 ≤
            δ_step)
        (_hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))),
        let S_lr := lazyRefreshSource swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
        let π_lr := lazyRefreshLaw swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
        let t := quantitativeMixingSteps N_ε 2 (K + 1)
        let K_ideal := idealStepKraus S_lr π_lr
          (lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q) T
        (∀ (m : ℕ) (x y : Fin 3),
          SourcePair.survival S_lr m x y ≤ if x = y then 0 else (1 - (α_ref_q : ℝ)) ^ m) ∧
        Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget swapLaw3)) / 2 ≤
          (1 / 2 : ℝ) ^ K ∧
        compiledCesaroChannel K_ideal t A = cesaroLift S_lr π_lr t A)) ∧
    -- Pillar 5: General Reversible Spectral and Lazy-Refresh Bridge
    (∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
      (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
      (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1),
      let S_lr := lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1
      let π_lr := lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1
      (π_lr.prob = π.prob ∧
       ∀ x : Fin n, (1 - α_ref) * α_lazy + α_ref * π.prob x ≤ S_lr.kernel x x) ∧
      (S.DetailedBalanced π.prob → S_lr.DetailedBalanced π.prob) ∧
      (∀ A : Matrix (Fin n) (Fin n) ℂ,
        weightedLift S_lr π_lr A =
          ((1 - α_ref : ℝ) : ℂ) • ((α_lazy : ℂ) • A) +
            ((1 - α_ref : ℝ) : ℂ) • (((1 - α_lazy : ℝ) : ℂ) • weightedLift S π A) +
            (α_ref : ℂ) • stationaryProjector π A) ∧
      (∀ f : Fin n → ℝ,
        dirichletForm S_lr π.prob f =
          (1 - α_ref) * (1 - α_lazy) * dirichletForm S π.prob f +
            α_ref * stationaryVariance π.prob f ∧
        α_ref * stationaryVariance π.prob f ≤ dirichletForm S_lr π.prob f) ∧
      (∀ {γ : ℝ},
        (∀ g : Fin n → ℝ, γ * stationaryVariance π.prob g ≤ dirichletForm S π.prob g) →
        ∀ f : Fin n → ℝ,
          ((1 - α_ref) * (1 - α_lazy) * γ + α_ref) * stationaryVariance π.prob f ≤
            dirichletForm S_lr π.prob f) ∧
      (∀ (t : ℕ) (f : Fin n → ℝ),
        stationaryVariance π.prob (iterKernelAct S_lr t f) ≤
          (1 - α_ref) ^ (2 * t) * stationaryVariance π.prob f) ∧
      (∀ (z : Fin n → ℂ), UnitPhases z →
        weightedLift S π (phaseProjector π z) = phaseProjector π z →
        ∀ t : ℕ,
          cesaroLift S_lr π_lr t (phaseProjector π z - sourceTarget π) =
            ((((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α_ref) ^ s : ℝ)) : ℂ) •
              (phaseProjector π z - sourceTarget π)) ∧
      (∀ (_hCP : CompletelyPositive (weightedMap S π))
         {C_dom : ℝ} {N_ε B_c : ℕ}
         (_hN : (1 : ℝ) ≤ (N_ε : ℝ) * α_ref)
         (_hC0 : 0 ≤ C_dom) (_hCB : C_dom ≤ (2 : ℝ) ^ B_c)
         (_hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x) (K : ℕ),
         CompletelyPositive (weightedMap S_lr π_lr) ∧
         ∀ A : Operator n, A.PosSemidef → Matrix.trace A = 1 →
           Matrix.traceNorm
               (((weightedLift S_lr π_lr)^[quantitativeMixingSteps N_ε B_c K]) A -
                 sourceTarget π) / 2 ≤
             (1 / 2 : ℝ) ^ K)) ∧
    -- Pillar 6: General Quantum Coherence Decay and Diagonal/Off-Diagonal Projector Decoupling
    (∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
      (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ),
      (diagPart A + offDiagPart A = A ∧
       diagPart (diagPart A) = diagPart A ∧
       offDiagPart (offDiagPart A) = offDiagPart A ∧
       diagPart (offDiagPart A) = 0 ∧
       offDiagPart (diagPart A) = 0 ∧
       Matrix.trace (diagPart A) = Matrix.trace A ∧
       Matrix.trace (offDiagPart A) = 0) ∧
      (Matrix.trace (A.conjTranspose * B) =
         Matrix.trace ((diagPart A).conjTranspose * diagPart B) +
           Matrix.trace ((offDiagPart A).conjTranspose * offDiagPart B) ∧
       (Matrix.trace (A.conjTranspose * A)).re =
         (Matrix.trace ((diagPart A).conjTranspose * diagPart A)).re +
           (Matrix.trace ((offDiagPart A).conjTranspose * offDiagPart A)).re) ∧
      (stationaryProjector π (offDiagPart A) = 0 ∧
       stationaryProjector π (diagPart A) = stationaryProjector π A ∧
       diagPart (((weightedLift S π)^[t]) (offDiagPart A)) = 0 ∧
       offDiagPart (((weightedLift S π)^[t]) (offDiagPart A)) =
         ((weightedLift S π)^[t]) (offDiagPart A) ∧
       diagPart (((weightedLift S π)^[t]) A) =
         diagPart (((weightedLift S π)^[t]) (diagPart A)) ∧
       diagPart (cesaroLift S π t (offDiagPart A)) = 0 ∧
       diagPart (cesaroLift S π t A) = diagPart (cesaroLift S π t (diagPart A))) ∧
      (weightedLift (coalescingSource π.prob π.positive π.normalized)
          (coalescingLaw π.prob π.positive π.normalized) (offDiagPart A) = 0 ∧
       ((weightedLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1))^[t])
          (offDiagPart A) =
         (((1 - α) ^ t : ℝ) : ℂ) • ((weightedLift S π)^[t]) (offDiagPart A))) := by
  refine ⟨⟨general_channel_endpoint,
      fun n S π hi o => general_cp_unique_pure_iff n S π hi o⟩,
    ⟨?_, ?_, ?_, ?_⟩,
    grandDAG_lazyRefresh_and_multiRegime_master_synthesis,
    ⟨?_, ?_⟩,
    fun S π α_lazy α_ref hl0 hl1 hr0 hr1 =>
      general_reversible_lazyRefresh_master_synthesis S π α_lazy α_ref hl0 hl1 hr0 hr1,
    fun S π α hα0 hα1 t A B =>
      general_quantum_coherence_and_diagonal_decoupling_synthesis S π α hα0 hα1 t A B⟩
  · obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
      hC_init, hC_loop, hCoal⟩ :=
      uniformCoalescingSource_coherence_and_parameterEliminated_endpoint
    refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
      hC_init, hC_loop, ?_⟩
    intro n m hm hN K ρ hρ
    have h := hCoal hm hN K ρ hρ
    exact ⟨h.2.2.1.2.2.1, h.2.2.1.2.2.2.1,
      fun A => ⟨(h.2.2.2.1 A).2.1, (h.2.2.2.1 A).2.2.1⟩⟩
  · intro C_init C_loop N_ε K
    have h := swapSource3_parameterEliminated_master_endpoint C_init C_loop N_ε K
    exact ⟨h.1.2.2.2.2.2, h.2.2.2.1, fun t A => (h.2.2.2.2.2 t A).2.2⟩
  · obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
      hC_init, hC_loop, hRef⟩ :=
      swapRefreshSource3_coherence_and_parameterEliminated_endpoint
    refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
      hC_init, hC_loop, ?_⟩
    intro m B R J p num den hm hR hJ2 hp hnum hle hB_lt K ρ hρ
    have h := hRef hm hR hJ2 hp hnum hle hB_lt K ρ hρ
    exact ⟨h.2.2.1.2.2.1, h.2.2.1.2.2.2.1,
      fun t A => (h.2.2.2.1 t A).1,
      h.2.2.2.2.2.2.2.2.2⟩
  · intro α_lazy_q α_ref_q hl0 hl1 hr0 hr1 num_ref den_ref B hnum_ref hle_ref hB_lt C_init C_loop K
    have h := lazyRefreshSwap3_parameterEliminated_master_endpoint
      α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hnum_ref hle_ref hB_lt C_init C_loop K
    exact ⟨⟨h.2.1.1, h.2.1.2.2.2⟩, fun t A => (h.2.2.2 t A).2.1⟩
  · intro n D S π hCP C P π_q hC hP hπ hDB_q α_lazy_q α_ref_q hl0 hl1 hr0 hr1
      N_ε B_c B_M K k hk T hT s q hq hs hn_s checked hchk hN C_dom hC0 hCB hmass
      A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
    have h := sharedRationalLazyRefresh_master_synthesis (R := Unit)
      S π hCP C P π_q hC hP hπ hDB_q α_lazy_q α_ref_q hl0 hl1 hr0 hr1
      hk T hT s q hq hs hn_s checked hchk hN hC0 hCB hmass
      A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
    exact ⟨h.2.2.1.2.2.2.2, h.2.2.2.1.1, h.2.2.2.2.1.2⟩
  · intro D α_lazy_q α_ref_q hl0 hl1 hr0 hr1 N_ε B_M K k hk T hT s q hq hs hn_s
      checked hchk hN A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
    have h := sharedRationalLazyRefreshSwap3_master_synthesis (R := Unit)
      α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hk T hT s q hq hs hn_s checked hchk hN
      A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
    exact ⟨h.1, h.2.2.2.1.2.2.2.2, h.2.2.2.2.1.1⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
  (uniformCoalescingSource_coherence_and_parameterEliminated_endpoint
   swapRefreshSource3_coherence_and_parameterEliminated_endpoint
   lazyRefreshSwap3_parameterEliminated_master_endpoint
   registered_scan_complete_multi_regime_and_coherence_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
  (uniformCoalescingSource_coherence_and_parameterEliminated_endpoint
   swapRefreshSource3_coherence_and_parameterEliminated_endpoint
   lazyRefreshSwap3_parameterEliminated_master_endpoint
   registered_scan_complete_multi_regime_and_coherence_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
