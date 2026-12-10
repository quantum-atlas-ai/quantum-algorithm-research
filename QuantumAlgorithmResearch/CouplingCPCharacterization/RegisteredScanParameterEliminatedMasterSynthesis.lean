import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCanonicalParameterElimination
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanGrandUnifiedEndpoint
import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalCesaroAndProjectorSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleSpectralAndLazyRefreshBridge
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
# Parameter-Eliminated Canonical G2 + Cesàro Master Endpoints and Five-Pillar Parameter-Eliminated Synthesis

This module unites all four Wave 15 tracks into the parameter-eliminated canonical master
synthesis layer for `CouplingCPCharacterization`:
1. **Part 1 — Parameter-Eliminated Coalescing Source Master Endpoint
   (`uniformCoalescingSource_parameterEliminated_master_endpoint`)**:
   Requires **only** `0 < m` and `n + 1 ≤ 2 ^ m` (eliminating `B, R, J, p, r_step, N_ε, B_c, B_M`)
   and combines `uniformCoalescingSource_parameter_eliminated_six_level_endpoint`
   (`GrandDAGCanonicalParameterElimination`) with `dirichletForm_coalescingSource_eq_stationaryVariance`,
   `weightedLift_coalescingSource_eq_stationaryProjector`, `stationaryProjector_idempotent`,
   `cesaroLift_coalescingSource`, and `cesaroLift_sub_weightedLift_cesaroLift`.
2. **Part 2 — Parameter-Eliminated 3-State Swap Source Master Endpoint
   (`swapSource3_parameterEliminated_master_endpoint`)**:
   Fixes `(m = 2, B = 2, R = 2, J = 0, p = 1)` for `swapSource3` (requiring **zero** dimensional
   inequalities from the caller) and combines the six-level canonical execution hierarchy
   `canonicalSwapRefresh3_six_level_parameter_eliminated_hierarchy` and five-level envelope chain
   `canonicalSwapRefresh3_envelope_five_level_chain` with `amplitudeReversible_swapSource3`,
   Hilbert–Schmidt self-adjointness `trace_conjTranspose_weightedLift_iter_mul_eq`,
   `stationaryProjector_idempotent`, and `cesaroLift_sub_weightedLift_cesaroLift`.
3. **Part 3 — Parameter-Eliminated 3-State Swap-Refresh Cesàro & Poincaré Master Endpoint
   (`swapRefreshSource3_parameterEliminated_cesaro_master_endpoint`)**:
   Requires **only** `0 < num`, `num ≤ den`, and `3 * den < 2 ^ B` (fixing `m = 2, R = 3, J = 2,
   p = 4, r_step = 1, N_ε = den, B_c = 2, B_M = 4`) and combines
   `swapRefreshSource3_parameter_eliminated_six_level_endpoint` with
   `poincare_inequality_refreshSource`, $(1 - \text{num}/\text{den})^{2t}$ Markov variance
   contraction, $2(1 - \text{num}/\text{den})^{2t}$ zero-sum pure-phase Frobenius decay,
   `cesaroLift_refreshSource_phaseDeviation`, and `cesaroLift_sub_weightedLift_cesaroLift`.
4. **Part 4 — Flagship Five-Pillar Parameter-Eliminated Master Synthesis
   (`registered_scan_parameter_eliminated_five_pillar_synthesis`)**:
   Unites:
   - **Pillar 1 (G1 Algebraic & Phase-Lattice Criterion)**: `GeneralChannelEndpoint` and
     `general_cp_unique_pure_iff`,
   - **Pillar 2 (Parameter-Eliminated Canonical G2 + Cesàro Endpoints)**:
     `identitySource_cardinality_polynomial_endpoint`,
     `uniformCoalescingSource_parameterEliminated_master_endpoint`,
     `swapSource3_parameterEliminated_master_endpoint`, and
     `swapRefreshSource3_parameterEliminated_cesaro_master_endpoint`,
   - **Pillar 3 (Parameter-Eliminated Six-Level Complexity Hierarchies)**:
     `grandDAG_canonical_parameter_elimination_master_synthesis`,
   - **Pillar 4 (Shared-Register Compiled Cesàro Channel & Stationary Projector Synthesis)**:
     `sharedRationalCesaroAndProjector_master_synthesis` and
     `sharedRationalRefreshSwap3_cesaro_and_projector_synthesis`,
   - **Pillar 5 (Two-Parameter Lazy-Refresh Spectral & Sharpened Poincaré Synthesis)**:
     `general_reversible_lazyRefresh_master_synthesis`.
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
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingCost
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
open RegisteredScanCanonicalSourceSynthesis GrandDAGAsymptoticDegreeSynthesis
open RegisteredScanLogarithmicMasterSynthesis GrandDAGLogarithmicDegreeDominance
open GrandDAGCanonicalParameterElimination RegisteredScanGrandUnifiedEndpoint
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Parameter-Eliminated Coalescing Source Master Endpoint (`uniformCoalescingSource_parameterEliminated_master_endpoint`) -/

/-- Parameter-eliminated six-level G2 execution, stationary-projector, and Cesàro master
endpoint for `uniformCoalescingSource n`:
requires **only** `hm : 0 < m` and `hN : n + 1 ≤ 2 ^ m` (automatically fixing `B = m + 1`,
`R = m`, `J = m`, `p = 2 * m - 1`, `r_step = 1`, `N_ε = 1`, `B_c = m`, `B_M = 2 * m`),
and combines `uniformCoalescingSource_parameter_eliminated_six_level_endpoint` with
`dirichletForm_coalescingSource_eq_stationaryVariance`,
`weightedLift_coalescingSource_eq_stationaryProjector`, `stationaryProjector_idempotent`,
`cesaroLift_coalescingSource`, and `cesaroLift_sub_weightedLift_cesaroLift`. -/
theorem uniformCoalescingSource_parameterEliminated_master_endpoint :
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
        let ε := (1 / 2 : ℝ) ^ K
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
        let U_log := logarithmicHostScalePoly m (m + 1) m m p 1 1 m (2 * m) K
        let U_bivar := bivariateLogHostScaleBound m (m + 1) m m p 1 1 m (2 * m) K
        let c_roll := fullSourceRollingCost imageT preT probT ratioT k b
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
              (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A - ((weightedLift S_coal π)^[t + 1] A)))) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, hElim⟩ :=
    uniformCoalescingSource_parameter_eliminated_six_level_endpoint
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, ?_⟩
  intro n m hm hN K ρ hρ
  dsimp only
  have hInst := hElim hm hN K ρ hρ
  dsimp only at hInst
  obtain ⟨h1, hTrans, ⟨hwf, htraces, hY_dens, hY_err⟩⟩ := hInst
  exact ⟨h1, hTrans,
    ⟨hwf, htraces, hY_dens, hY_err,
      fun f =>
        dirichletForm_coalescingSource_eq_stationaryVariance
          (uniformProb n) (uniformProb_pos n) (uniformProb_sum n) f,
      fun A =>
        ⟨weightedLift_coalescingSource_eq_stationaryProjector
          (uniformProb n) (uniformProb_pos n) (uniformProb_sum n) A,
         stationaryProjector_idempotent (uniformCoalescingLaw n) A⟩,
      fun t A =>
        ⟨cesaroLift_coalescingSource (uniformProb n) (uniformProb_pos n) (uniformProb_sum n) t A,
         cesaroLift_sub_weightedLift_cesaroLift
           (uniformCoalescingSource n) (uniformCoalescingLaw n) t A⟩⟩⟩

/-! ## Part 2: Parameter-Eliminated 3-State Swap Source Master Endpoint (`swapSource3_parameterEliminated_master_endpoint`) -/

/-- Parameter-eliminated canonical master endpoint for `swapSource3` (`swapGrandRep`,
`(swapWeightedSlots3 (2 ^ 0)).lookup`, `swapNumericalFields3`, `swapLaw3`) at the fixed
canonical tuple `(m = 2, B = 2, R = 2, J = 0, p = 1)`:
requires **zero** dimensional inequalities from the caller, and combines:
1. Five-level canonical envelope chain `prim ≤ univ ≤ poly ≤ asymp ≤ bivar` and host-scale
   dominance `canonicalSwapRefresh3LogHostScale 2 N_ε K ≤ canonicalSwapRefresh3BivariateScale 2 N_ε K`,
2. Six-level actual-to-bivariate execution ledger hierarchy
   `actual ≤ prim ≤ univ ≤ poly ≤ asymp ≤ bivar`,
3. Two-copy amplitude reversibility `swapSource3.AmplitudeReversible swapLaw3.prob` and
   iterated Hilbert–Schmidt self-adjointness `trace_conjTranspose_weightedLift_iter_mul_eq`,
4. Idempotent rank-1 stationary projection and von Neumann Cesàro ergodic telescoping
   `cesaroLift_sub_weightedLift_cesaroLift` on `swapSource3`. -/
theorem swapSource3_parameterEliminated_master_endpoint
    (C_init C_loop N_ε K : ℕ) :
    let G := swapGrandRep
    let lookup := (swapWeightedSlots3 (2 ^ 0)).lookup
    let D := swapNumericalFields3
    let π := swapLaw3
    let hB : 0 < 2 := Nat.zero_lt_two
    let hcap : 2 + 0 = 1 + 1 := rfl
    let k := canonicalSwapRefresh3CountPrecision N_ε K
    let b := canonicalSwapRefresh3AngleBits N_ε K
    let hb := pos_canonicalSwapRefresh3AngleBits N_ε K
    let j := canonicalSwapRefresh3MixingSteps N_ε K
    let imageT := synthImageTable G 2 2
    let image := synthImageBlock G 2 2
    let preT := synthPreimageTable 2 2 0 lookup
    let pre := synthPreimageBlock 2 2 0 lookup
    let probT := synthProbTable D 2 2
    let prob := synthProbBlock D 2 2
    let ratioT := synthRatioTable D 2 2
    let ratio := synthRatioBlock D 2 2
    let himage := matches_synthImageTable G 2 2
    let hpre := matches_synthPreimageTable 2 2 0 lookup
    let hprob := matches_synthProbTable D 2 2
    let hratio := matches_synthRatioTable D 2 2
    let g := RegisteredScanSourceBank.leafArray 3 pre prob ratio k hB hcap
    let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes
      (GrandDAGScan.block image pre).nodes
    let W' := partialCleanupWordFromTables 3 imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
    let ws := GrandObserved.seedWires e
    let V := GrandReturned.swapWord e
    let prog := repeatedProgramFromTables 3 imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio j
    let prim := canonicalSwapRefresh3PrimitiveEnvelope G lookup D C_init C_loop 2 N_ε K
    let univ := canonicalSwapRefresh3UniversalEnvelope C_init C_loop 2 N_ε K
    let poly := canonicalSwapRefresh3PolyEnvelope C_init C_loop 2 N_ε K
    let asymp := canonicalSwapRefresh3AsymptoticEnvelope C_init C_loop 2 N_ε K
    let bivar := canonicalSwapRefresh3BivariateEnvelope C_init C_loop 2 N_ε K
    (canonicalSwapRefresh3LogHostScale 2 N_ε K ≤
        canonicalSwapRefresh3BivariateScale 2 N_ε K ∧
      prim.Le univ ∧
      univ.Le poly ∧
      poly.Le asymp ∧
      asymp.Le bivar ∧
      prim.Le bivar) ∧
    (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr,
      FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
      ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
      tr ∈ observedTraces 1 prog ψ →
      let actual := actualExecutionLedger 3 imageT image preT pre probT prob ratioT ratio
        k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr
      actual.Le prim ∧
      prim.Le univ ∧
      univ.Le poly ∧
      poly.Le asymp ∧
      asymp.Le bivar ∧
      actual.Le poly ∧
      actual.Le asymp ∧
      actual.Le bivar) ∧
    (swapSource3.DetailedBalanced π.prob ∧
      swapSource3.AmplitudeReversible π.prob ∧
      (∀ (t : ℕ) (A B : Operator 3),
        Matrix.trace (A.conjTranspose * ((weightedLift swapSource3 π)^[t]) B) =
          Matrix.trace ((((weightedLift swapSource3 π)^[t]) A).conjTranspose * B)) ∧
      (∀ (t : ℕ) (A : Operator 3),
        stationaryProjector π (stationaryProjector π A) = stationaryProjector π A ∧
        stationaryProjector π (cesaroLift swapSource3 π t A) = stationaryProjector π A ∧
        cesaroLift swapSource3 π t A - weightedLift swapSource3 π (cesaroLift swapSource3 π t A) =
          (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A - ((weightedLift swapSource3 π)^[t + 1] A)))) := by
  dsimp only
  have hchain := canonicalSwapRefresh3_envelope_five_level_chain
    swapGrandRep (swapWeightedSlots3 (2 ^ 0)).lookup swapNumericalFields3
    C_init C_loop 2 N_ε K
  exact ⟨⟨canonicalSwapRefresh3LogHostScale_le_bivariateScale 2 N_ε K,
      hchain.1, hchain.2.1, hchain.2.2.1, hchain.2.2.2.1, hchain.2.2.2.2.2.2⟩,
    fun _ _ _ _ _ _ _ _ _ h₀ htr htrace =>
      canonicalSwapRefresh3_six_level_parameter_eliminated_hierarchy
        swapGrandRep (swapWeightedSlots3 (2 ^ 0)).lookup swapNumericalFields3
        Nat.zero_lt_two C_init C_loop N_ε K h₀ htr htrace,
    ⟨detailedBalanced_swapSource3,
      amplitudeReversible_swapSource3,
      fun t A B =>
        trace_conjTranspose_weightedLift_iter_mul_eq
          swapSource3 swapLaw3 amplitudeReversible_swapSource3 t A B,
      fun t A =>
        ⟨stationaryProjector_idempotent swapLaw3 A,
         stationaryProjector_cesaroLift swapSource3 swapLaw3 t A,
         cesaroLift_sub_weightedLift_cesaroLift swapSource3 swapLaw3 t A⟩⟩⟩

/-! ## Part 3: Parameter-Eliminated 3-State Swap-Refresh Cesàro & Poincaré Master Endpoint (`swapRefreshSource3_parameterEliminated_cesaro_master_endpoint`) -/

/-- Parameter-eliminated six-level G2 execution, Poincaré, Markov variance-contraction,
pure-phase Frobenius decay, and Cesàro master endpoint for `swapRefreshSource3 num den hnum hle`:
requires **only** `0 < num`, `num ≤ den`, and `3 * den < 2 ^ B` (fixing `m = 2`, `R = 3`,
`J = 2`, `p = 4`, `r_step = 1`, `N_ε = den`, `B_c = 2`, `B_M = 4` and automatically discharging
`0 < B`, `3 ≤ 2 ^ m`, `6 ≤ 2 ^ R`, `3 ≤ 2 ^ J`, and `R + J = p + 1`), combining
`swapRefreshSource3_parameter_eliminated_six_level_endpoint` with
`poincare_inequality_refreshSource`, `(1 - (num : ℝ) / (den : ℝ)) ^ (2 * t)` variance contraction,
`2 * (1 - (num : ℝ) / (den : ℝ)) ^ (2 * t)` zero-sum pure-phase Frobenius decay,
`cesaroLift_refreshSource_phaseDeviation`, and `cesaroLift_sub_weightedLift_cesaroLift`. -/
theorem swapRefreshSource3_parameterEliminated_cesaro_master_endpoint :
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
        let U_log := logarithmicHostScalePoly m B R J p 1 den 2 4 K
        let U_bivar := bivariateLogHostScaleBound m B R J p 1 den 2 4 K
        let c_roll := fullSourceRollingCost imageT preT probT ratioT k b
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
              (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A - ((weightedLift S_ref π)^[t + 1] A)))) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, hElim⟩ :=
    swapRefreshSource3_parameter_eliminated_six_level_endpoint
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, ?_⟩
  intro m B R J p num den hm hR hJ2 hp hnum hle hB_lt K ρ hρ
  dsimp only
  have hInst := hElim hm hR hJ2 hp hnum hle hB_lt K ρ hρ
  dsimp only at hInst
  obtain ⟨h1, hTrans, ⟨hwf, htraces, hY_dens, hY_err⟩⟩ := hInst
  exact ⟨h1, hTrans,
    ⟨hwf, htraces, hY_dens, hY_err,
      fun f =>
        poincare_inequality_refreshSource swapSource3 swapLaw3
          ((num : ℝ) / (den : ℝ)) (rat_div_nonneg num den) (rat_div_le_one num den hle) f,
      fun t f =>
        stationaryVariance_iterKernelAct_refreshSource_le swapSource3 swapLaw3
          ((num : ℝ) / (den : ℝ)) (rat_div_nonneg num den) (rat_div_le_one num den hle) t f,
      fun z hz hmean hphase t =>
        refreshSource_phase_iterate_frobenius_sq_re_of_sum_zero swapSource3 swapLaw3
          ((num : ℝ) / (den : ℝ)) (rat_div_nonneg num den) (rat_div_le_one num den hle)
          hz hmean hphase t,
      fun _ hz hphase t =>
        cesaroLift_refreshSource_phaseDeviation swapSource3 swapLaw3
          ((num : ℝ) / (den : ℝ)) (rat_div_nonneg num den) (rat_div_le_one num den hle)
          hz hphase t,
      fun t A =>
        cesaroLift_sub_weightedLift_cesaroLift
          (swapRefreshSource3 num den hnum hle) (swapRefreshLaw3 num den hnum hle) t A⟩⟩

/-! ## Part 4: Flagship Five-Pillar Parameter-Eliminated Master Synthesis (`registered_scan_parameter_eliminated_five_pillar_synthesis`) -/

/-- Flagship five-pillar parameter-eliminated G1 + G2 master synthesis theorem uniting:
- **Pillar 1 (G1 Algebraic & Phase-Lattice Criterion)**: `GeneralChannelEndpoint` and
  `general_cp_unique_pure_iff` (CP iff `(reshuffled S).PosSemidef`; unique pure qsample iff
  `phaseLattice S o = ⊤`),
- **Pillar 2 (Parameter-Eliminated Canonical G2 + Cesàro Endpoints across `H = 0` and `H > 0`)**:
  `identitySource_cardinality_polynomial_endpoint`,
  `uniformCoalescingSource_parameterEliminated_master_endpoint`,
  `swapSource3_parameterEliminated_master_endpoint`, and
  `swapRefreshSource3_parameterEliminated_cesaro_master_endpoint`,
- **Pillar 3 (Parameter-Eliminated Six-Level Complexity Hierarchies)**:
  `grandDAG_canonical_parameter_elimination_master_synthesis`,
- **Pillar 4 (Shared-Register Compiled Cesàro Channel & Stationary Projector Synthesis)**:
  `sharedRationalCesaroAndProjector_master_synthesis` and
  `sharedRationalRefreshSwap3_cesaro_and_projector_synthesis`,
- **Pillar 5 (Two-Parameter Lazy-Refresh Spectral & Sharpened Poincaré Synthesis)**:
  `general_reversible_lazyRefresh_master_synthesis`. -/
theorem registered_scan_parameter_eliminated_five_pillar_synthesis :
    -- Pillar 1: G1 Algebraic & Phase-Lattice Criterion
    (GeneralChannelEndpoint ∧
      ∀ (n : ℕ) (S : CouplingSource (Fin n)) (π : StationaryLaw S)
        (_hi : Irreducible S) (o : Fin n),
        (CompletelyPositive (weightedMap S π) ∧
          ∀ A, IsPureDensityOperator A → weightedLift S π A = A → A = sourceTarget π) ↔
          (reshuffled S).PosSemidef ∧ phaseLattice S o = ⊤) ∧
    -- Pillar 2: Parameter-Eliminated Canonical G2 + Cesàro Endpoints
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
          (∀ (t : ℕ) (A : Operator (n + 1)),
            cesaroLift S_coal π t A =
              (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A + (t : ℂ) • stationaryProjector π A) ∧
            cesaroLift S_coal π t A - weightedLift S_coal π (cesaroLift S_coal π t A) =
              (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A - ((weightedLift S_coal π)^[t + 1] A)))) ∧
      (∀ (C_init C_loop N_ε K : ℕ),
        let G := swapGrandRep
        let lookup := (swapWeightedSlots3 (2 ^ 0)).lookup
        let D := swapNumericalFields3
        let π := swapLaw3
        let prim := canonicalSwapRefresh3PrimitiveEnvelope G lookup D C_init C_loop 2 N_ε K
        let bivar := canonicalSwapRefresh3BivariateEnvelope C_init C_loop 2 N_ε K
        prim.Le bivar ∧
        swapSource3.AmplitudeReversible π.prob ∧
        (∀ (t : ℕ) (A B : Operator 3),
          Matrix.trace (A.conjTranspose * ((weightedLift swapSource3 π)^[t]) B) =
            Matrix.trace ((((weightedLift swapSource3 π)^[t]) A).conjTranspose * B)) ∧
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
          (∀ f : Fin 3 → ℝ,
            α * stationaryVariance swapLaw3.prob f ≤ dirichletForm S_ref swapLaw3.prob f) ∧
          (∀ (t : ℕ) (A : Operator 3),
            cesaroLift S_ref π t A - weightedLift S_ref π (cesaroLift S_ref π t A) =
              (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A - ((weightedLift S_ref π)^[t + 1] A))))) ∧
    -- Pillar 3: Parameter-Eliminated Six-Level Complexity Hierarchies
    (((∀ (n m L : ℕ)
        (e : GrandDAGWord.Wires m 0 0
          (synthPreimageBlock m 0 0 (identityWeightedSlots n 1).lookup).nodes
          (GrandDAGScan.block (synthImageBlock (identityGrandRep n) m 0)
            (synthPreimageBlock m 0 0 (identityWeightedSlots n 1).lookup)).nodes ↪ Fin L),
        (universalSingletonWord (identityGrandRep n) (identityWeightedSlots n 1) e).length ≤
          cardinalitySingletonGatePoly m) ∧
      (∀ (C_init C_loop B N_ε K : ℕ),
        let prim := canonicalSwapRefresh3PrimitiveEnvelope
          swapGrandRep (swapWeightedSlots3 (2 ^ 0)).lookup swapNumericalFields3
          C_init C_loop B N_ε K
        let univ := canonicalSwapRefresh3UniversalEnvelope C_init C_loop B N_ε K
        let poly := canonicalSwapRefresh3PolyEnvelope C_init C_loop B N_ε K
        let asymp := canonicalSwapRefresh3AsymptoticEnvelope C_init C_loop B N_ε K
        let bivar := canonicalSwapRefresh3BivariateEnvelope C_init C_loop B N_ε K
        prim.Le univ ∧ univ.Le poly ∧ poly.Le asymp ∧ asymp.Le bivar ∧ prim.Le bivar)) ∧
      ((∀ {n κ m : ℕ} {S : CouplingSource (Fin n)}
          (G : GrandRepresentation S κ)
          (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
          (D : GrandNumericalFields n κ)
          (_hm : 0 < m) (C_init C_loop K : ℕ),
          canonicalCoalescingLogHostScale m K ≤ canonicalCoalescingBivariateScale m K ∧
          (canonicalCoalescingPrimitiveEnvelope G lookup D C_init C_loop m K).Le
            (canonicalCoalescingUniversalEnvelope C_init C_loop m K) ∧
          (canonicalCoalescingUniversalEnvelope C_init C_loop m K).Le
            (canonicalCoalescingPolyEnvelope C_init C_loop m K) ∧
          (canonicalCoalescingPolyEnvelope C_init C_loop m K).Le
            (canonicalCoalescingAsymptoticEnvelope C_init C_loop m K) ∧
          (canonicalCoalescingAsymptoticEnvelope C_init C_loop m K).Le
            (canonicalCoalescingBivariateEnvelope C_init C_loop m K) ∧
          (canonicalCoalescingPrimitiveEnvelope G lookup D C_init C_loop m K).Le
            (canonicalCoalescingBivariateEnvelope C_init C_loop m K)) ∧
        (∀ {n κ : ℕ} {S : CouplingSource (Fin n)}
          (G : GrandRepresentation S κ)
          (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
          (D : GrandNumericalFields n κ)
          (C_init C_loop B N_ε K : ℕ),
          canonicalSwapRefresh3LogHostScale B N_ε K ≤ canonicalSwapRefresh3BivariateScale B N_ε K ∧
          (canonicalSwapRefresh3PrimitiveEnvelope G lookup D C_init C_loop B N_ε K).Le
            (canonicalSwapRefresh3UniversalEnvelope C_init C_loop B N_ε K) ∧
          (canonicalSwapRefresh3UniversalEnvelope C_init C_loop B N_ε K).Le
            (canonicalSwapRefresh3PolyEnvelope C_init C_loop B N_ε K) ∧
          (canonicalSwapRefresh3PolyEnvelope C_init C_loop B N_ε K).Le
            (canonicalSwapRefresh3AsymptoticEnvelope C_init C_loop B N_ε K) ∧
          (canonicalSwapRefresh3AsymptoticEnvelope C_init C_loop B N_ε K).Le
            (canonicalSwapRefresh3BivariateEnvelope C_init C_loop B N_ε K) ∧
          (canonicalSwapRefresh3PrimitiveEnvelope G lookup D C_init C_loop B N_ε K).Le
            (canonicalSwapRefresh3BivariateEnvelope C_init C_loop B N_ε K)))) ∧
    -- Pillar 4: Shared-Register Compiled Cesàro Channel & Stationary Projector Synthesis
    ((∀ {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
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
        (hT : compileTargets n (refreshRationalCoupling C π_q α_q)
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
        (Enc : Operator n →ₗ[ℂ] Operator D)
        (_hEnc : ∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
        (Φ_step : Operator D →ₗ[ℂ] Operator D)
        (_hcontract : ∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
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
        let hn_r : n ≤ 2 ^ r :=
          (compileTargets_endpoint n (refreshRationalCoupling C π_q α_q)
            (refreshRationalKernel P π_q α_q) k T hT).2.2.2.2.1
        let t := quantitativeMixingSteps N_ε B_c (K + 1)
        let K_comp := compiledStepKraus S_ref π_ref hn_r checked
        let K_ideal := idealStepKraus S_ref π_ref (refreshRationalKernel P π_q α_q) T
        Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
          (1 / 2 : ℝ) ^ K ∧
        compiledCesaroChannel K_ideal t A = cesaroLift S_ref π_ref t A ∧
        (∀ B : Operator n,
          compiledCesaroChannel K_comp t B -
              stepKrausChannel K_comp (compiledCesaroChannel K_comp t B) =
            (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (B - ((stepKrausChannel K_comp)^[t + 1]) B) ∧
          cesaroLift S_ref π_ref t B - weightedLift S_ref π_ref (cesaroLift S_ref π_ref t B) =
            (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (B - ((weightedLift S_ref π_ref)^[t + 1]) B))) ∧
      (∀ {D : ℕ} (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
        {N_ε B_M K k : ℕ}
        (_hk : trajectoryCompilationPrecision (quantitativeMixingSteps N_ε 2 (K + 1)) B_M K ≤ k)
        (T : RoundedTargets 3)
        (_hT : compileTargets 3 (refreshSwapRationalCoupling3 α_q)
          (refreshSwapRationalKernel3 α_q) k = some T)
        (s q : ℕ) (_hq : sharedFullBankSelectorBits 3 T.registerBits k ≤ q)
        (_hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
        (_hn_s : 3 ≤ 2 ^ s)
        (checked : Fin 3 → CheckedCompletion (2 ^ T.registerBits))
        (_hchk : ∀ x : Fin 3, compileCheckedBlock T k x = some (checked x))
        (_hN : (1 : ℝ) ≤ (N_ε : ℝ) * (α_q : ℝ))
        (A : Operator 3) (_hA : A.PosSemidef) (_htr : Matrix.trace A = 1)
        (Enc : Operator 3 →ₗ[ℂ] Operator D)
        (_hEnc : ∀ B : Operator 3, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
        (Φ_step : Operator D →ₗ[ℂ] Operator D)
        (_hcontract : ∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
        (δ_step : ℝ)
        (_hlocal : ∀ m : ℕ,
          Matrix.traceNorm
              (Φ_step
                  (Enc (((weightedLift (refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1)
                    (refreshLaw swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1))^[m]) A)) -
                Enc (((weightedLift (refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1)
                  (refreshLaw swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1))^[m + 1]) A)) / 2 ≤
            δ_step)
        (_hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))),
        let S_ref := refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1
        let π_ref := refreshLaw swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1
        let t := quantitativeMixingSteps N_ε 2 (K + 1)
        let K_ideal := idealStepKraus S_ref π_ref (refreshSwapRationalKernel3 α_q) T
        (∀ (m : ℕ) (x y : Fin 3),
          SourcePair.survival S_ref m x y = if x = y then 0 else (1 - (α_q : ℝ)) ^ m) ∧
        Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget swapLaw3)) / 2 ≤
          (1 / 2 : ℝ) ^ K ∧
        compiledCesaroChannel K_ideal t A = cesaroLift S_ref π_ref t A)) ∧
    -- Pillar 5: Two-Parameter Lazy-Refresh Spectral & Sharpened Poincaré Synthesis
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
             (1 / 2 : ℝ) ^ K)) := by
  refine ⟨⟨general_channel_endpoint,
      fun n S π hi o => general_cp_unique_pure_iff n S π hi o⟩,
    ⟨?_, ?_, ?_⟩,
    grandDAG_canonical_parameter_elimination_master_synthesis,
    ⟨?_, ?_⟩,
    fun S π α_lazy α_ref hl0 hl1 hr0 hr1 =>
      general_reversible_lazyRefresh_master_synthesis S π α_lazy α_ref hl0 hl1 hr0 hr1⟩
  · obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
      hC_init, hC_loop, hCoal⟩ :=
      uniformCoalescingSource_parameterEliminated_master_endpoint
    refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
      hC_init, hC_loop, ?_⟩
    intro n m hm hN K ρ hρ
    have h := hCoal hm hN K ρ hρ
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
  · intro C_init C_loop N_ε K
    have h := swapSource3_parameterEliminated_master_endpoint C_init C_loop N_ε K
    exact ⟨h.1.2.2.2.2.2, h.2.2.2.1, h.2.2.2.2.1, fun t A => (h.2.2.2.2.2 t A).2.2⟩
  · obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
      hC_init, hC_loop, hRef⟩ :=
      swapRefreshSource3_parameterEliminated_cesaro_master_endpoint
    refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
      hC_init, hC_loop, ?_⟩
    intro m B R J p num den hm hR hJ2 hp hnum hle hB_lt K ρ hρ
    have h := hRef hm hR hJ2 hp hnum hle hB_lt K ρ hρ
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩
  · intro n D S π hCP C P π_q hC hP hπ hDB_q α_q hα0 hα1 N_ε B_c B_M K k hk
      T hT s q hq hs hn_s checked hchk hN C_dom hC0 hCB hmass
      A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
    have h := sharedRationalCesaroAndProjector_master_synthesis (R := Unit)
      S π hCP C P π_q hC hP hπ hDB_q α_q hα0 hα1 hk T hT s q hq hs hn_s checked hchk
      hN hC0 hCB hmass A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
    exact ⟨h.2.2.1.2.2.2.2, h.2.2.2.1.1,
      fun B => ⟨(h.2.2.2.1.2 B).2.2, (h.2.2.2.2.1 B).2.2.2⟩⟩
  · intro D α_q hα0 hα1 N_ε B_M K k hk T hT s q hq hs hn_s checked hchk hN
      A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
    have h := sharedRationalRefreshSwap3_cesaro_and_projector_synthesis (R := Unit)
      α_q hα0 hα1 hk T hT s q hq hs hn_s checked hchk hN
      A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
    exact ⟨h.1, h.2.2.2.1.2.2.2.2, h.2.2.2.2.1.1⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
  (uniformCoalescingSource_parameterEliminated_master_endpoint
   swapSource3_parameterEliminated_master_endpoint
   swapRefreshSource3_parameterEliminated_cesaro_master_endpoint
   registered_scan_parameter_eliminated_five_pillar_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
  (uniformCoalescingSource_parameterEliminated_master_endpoint
   swapSource3_parameterEliminated_master_endpoint
   swapRefreshSource3_parameterEliminated_cesaro_master_endpoint
   registered_scan_parameter_eliminated_five_pillar_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
