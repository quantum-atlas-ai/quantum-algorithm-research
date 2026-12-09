import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanCompleteTenWaveSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGPrecisionToGateAndBitCostBridge
import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalDiagonalOffDiagonalDecoupling
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralConvexMixturePoincareAndErgodicSynthesis
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# Precision-Substituted and Two-Way Convex Mixture Seven-Pillar Grand Synthesis

This module provides the Wave 18 Track 18C synthesis uniting all eleven waves (Waves 8–18) of
the coupling complete-positivity characterization, target-precision (`K`) to gate and bit-cost
scaling bridges, multi-regime parameter-eliminated complexity hierarchies, shared-register
compiled diagonal/off-diagonal coherence decoupling, and general two-way convex mixture Poincaré
and coherence synthesis:

1. **Part 1 — Precision-Substituted Multi-Regime Cross-Precision Endpoint**
   (`precisionSubstituted_multiRegime_cross_precision_endpoint`):
   Unites the closed-form target-precision `K` horizon identities and marginal per-bit step
   increments (`canonicalCoalescingMixingSteps_eq`, `canonicalCoalescingMixingSteps_succ_K`,
   `canonicalSwapRefresh3MixingSteps_eq`, `canonicalSwapRefresh3MixingSteps_succ_K`,
   `canonicalLazyRefresh3MixingSteps_eq`, `canonicalLazyRefresh3MixingSteps_succ_K`,
   `rationalRefreshHorizonMixingSteps_eq`, `rationalRefreshHorizonMixingSteps_succ_K`,
   `registeredScanLogCountPrecision_add_three_le_succ_K`,
   `registeredScanLogAngleBits_add_one_le_succ_K`), the cross-precision five-level domination
   chain (`logarithmic_five_level_cross_precision_chain`), and the joint `(B, N_ε, K)` cross-regime
   dominance (`canonicalSwapRefresh3_le_lazyRefresh3_of_le`) with the parameter-eliminated and
   coherence-decoupled G2 execution endpoints
   (`uniformCoalescingSource_coherence_and_parameterEliminated_endpoint`,
   `swapRefreshSource3_coherence_and_parameterEliminated_endpoint`,
   `lazyRefreshSwap3_parameterEliminated_master_endpoint`).
2. **Part 2 — Two-Way Convex Mixture Poincaré and Compiled Coherence Decoupling Endpoint**
   (`twoWayMixture_poincare_and_compiled_coherence_endpoint`):
   Unites `general_twoWay_convex_poincare_and_coherence_synthesis` (the exact 1-step convex
   variance reduction identity `stationaryVariance_kernelAct_twoWaySource_diff_eq`, unconditional
   1-step variance convexity, additive and one-sided Poincaré inequalities, `diagPart`/`offDiagPart`
   convex linearity, and squared Frobenius off-diagonal coherence convexity
   `frobeniusNormSq_offDiagPart_weightedLift_twoWaySource_le`) with
   `sharedRationalDiagonalCoherenceDecoupling_master_synthesis` and
   `sharedRationalRefreshSwap3_coherence_decoupling_synthesis`.
3. **Part 3 — Grand Seven-Pillar Precision-Substituted Synthesis**
   (`registered_scan_precision_substituted_seven_pillar_grand_synthesis`):
   Unites Pillar 1 (G1 algebraic & integer phase-lattice criterion), Pillar 2 (all four canonical
   parameter-eliminated & coherence-decoupled G2 endpoints), Pillar 3 (target-precision `K`
   closed-form horizon scaling, marginal bit-width growth, and joint cross-regime dominance),
   Pillar 4 (multi-regime lazy-refresh and inverse-refresh-rate horizon ledgers), Pillar 5
   (shared rational compiled diagonal/off-diagonal coherence decoupling and `2^{-(K+1)}` Cesàro
   budgets), Pillar 6 (general two-way convex mixture variance reduction identity, additive
   Poincaré spectral gap, and Frobenius coherence convexity), and Pillar 7 (general reversible
   spectral & quantum coherence projector decoupling).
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
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralConvexMixturePoincareAndErgodicSynthesis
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
open GrandDAGCanonicalParameterElimination GrandDAGLazyRefreshAndMultiRegimeLedger
open GrandDAGPrecisionToGateAndBitCostBridge
open RegisteredScanGrandUnifiedEndpoint
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Precision-Substituted Multi-Regime Cross-Precision Endpoint (`precisionSubstituted_multiRegime_cross_precision_endpoint`) -/

/-- Precision-substituted multi-regime cross-precision endpoint uniting:
1. Closed-form target-precision `K` horizon identities and marginal per-bit step/bit-width
   increments (`canonicalCoalescingMixingSteps_eq`, `canonicalCoalescingMixingSteps_succ_K`,
   `canonicalSwapRefresh3MixingSteps_eq`, `canonicalSwapRefresh3MixingSteps_succ_K`,
   `canonicalLazyRefresh3MixingSteps_eq`, `canonicalLazyRefresh3MixingSteps_succ_K`,
   `rationalRefreshHorizonMixingSteps_eq`, `rationalRefreshHorizonMixingSteps_succ_K`,
   `registeredScanLogCountPrecision_add_three_le_succ_K`,
   `registeredScanLogAngleBits_add_one_le_succ_K`),
2. The five-level cross-precision envelope domination chain
   (`logarithmic_five_level_cross_precision_chain`),
3. Joint `(C_init₁ ≤ C_init₂, C_loop₁ ≤ C_loop₂, B₁ ≤ B₂, N₁ ≤ N₂, K₁ ≤ K₂)` cross-regime
   dominance (`canonicalSwapRefresh3_le_lazyRefresh3_of_le`), and
4. The parameter-eliminated and coherence-decoupled G2 execution endpoints across the canonical
   coalescing, 3-state refresh-swap, and 3-state lazy-refresh regimes. -/
theorem precisionSubstituted_multiRegime_cross_precision_endpoint :
    -- (1) Closed-form K-horizon identities & marginal per-bit step/bit-width increments
    ((∀ (m N_ε r_step den B_c K : ℕ),
        canonicalCoalescingMixingSteps m K = m + 2 * (K + 1) ∧
        canonicalCoalescingMixingSteps m (K + 1) = canonicalCoalescingMixingSteps m K + 2 ∧
        canonicalSwapRefresh3MixingSteps N_ε K = 2 * N_ε * (K + 2) ∧
        canonicalSwapRefresh3MixingSteps N_ε (K + 1) =
          canonicalSwapRefresh3MixingSteps N_ε K + 2 * N_ε ∧
        canonicalLazyRefresh3MixingSteps N_ε K = 2 * N_ε * (K + 2) ∧
        canonicalLazyRefresh3MixingSteps N_ε (K + 1) =
          canonicalLazyRefresh3MixingSteps N_ε K + 2 * N_ε ∧
        rationalRefreshHorizonMixingSteps r_step den B_c K =
          r_step * den * (B_c + 2 * (K + 1)) ∧
        rationalRefreshHorizonMixingSteps r_step den B_c (K + 1) =
          rationalRefreshHorizonMixingSteps r_step den B_c K + 2 * r_step * den) ∧
      (∀ (p r_step N_ε B_c B_M K : ℕ),
        registeredScanLogCountPrecision p r_step N_ε B_c B_M K + 3 ≤
          registeredScanLogCountPrecision p r_step N_ε B_c B_M (K + 1) ∧
        registeredScanLogAngleBits p r_step N_ε B_c K + 1 ≤
          registeredScanLogAngleBits p r_step N_ε B_c (K + 1))) ∧
    -- (2) Five-level cross-precision (K₁ ≤ K₂) envelope domination chain
    (∀ {n κ : ℕ} {S : CouplingSource (Fin n)}
      (m B R J : ℕ)
      (G : GrandRepresentation S κ)
      (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
      (D : GrandNumericalFields n κ)
      (C_init C_loop p r_step N_ε B_c B_M : ℕ)
      {K₁ K₂ : ℕ},
      K₁ ≤ K₂ →
      R + J = p + 1 →
      let prim₁ := logarithmicPrimitiveEnvelope m B R J G lookup D C_init C_loop p r_step N_ε B_c B_M K₁
      let univ₁ := logarithmicUniversalEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K₁
      let poly₁ := logarithmicExecutionPolyEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K₁
      let asymp₁ := asymptoticLogHostScaleEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K₁
      let bivar₁ := bivariateLogDegreeEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K₁
      let prim₂ := logarithmicPrimitiveEnvelope m B R J G lookup D C_init C_loop p r_step N_ε B_c B_M K₂
      let univ₂ := logarithmicUniversalEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K₂
      let poly₂ := logarithmicExecutionPolyEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K₂
      let asymp₂ := asymptoticLogHostScaleEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K₂
      let bivar₂ := bivariateLogDegreeEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K₂
      prim₁.Le prim₂ ∧
      univ₁.Le univ₂ ∧
      poly₁.Le poly₂ ∧
      asymp₁.Le asymp₂ ∧
      bivar₁.Le bivar₂ ∧
      prim₁.Le bivar₁ ∧
      prim₂.Le bivar₂ ∧
      prim₁.Le bivar₂) ∧
    -- (3) Joint (C_init₁ ≤ C_init₂, C_loop₁ ≤ C_loop₂, B₁ ≤ B₂, N₁ ≤ N₂, K₁ ≤ K₂) cross-regime dominance
    (∀ {n κ : ℕ} {S : CouplingSource (Fin n)}
      (G_swap : GrandRepresentation S κ)
      (lookup_swap : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
      (D_swap : GrandNumericalFields n κ)
      {C_init₁ C_init₂ C_loop₁ C_loop₂ B₁ B₂ N₁ N₂ K₁ K₂ : ℕ},
      C_init₁ ≤ C_init₂ →
      C_loop₁ ≤ C_loop₂ →
      B₁ ≤ B₂ →
      N₁ ≤ N₂ →
      K₁ ≤ K₂ →
      canonicalSwapRefresh3MixingSteps N₁ K₁ ≤ canonicalLazyRefresh3MixingSteps N₂ K₂ ∧
      canonicalSwapRefresh3CountPrecision N₁ K₁ ≤ canonicalLazyRefresh3CountPrecision N₂ K₂ ∧
      canonicalSwapRefresh3AngleBits N₁ K₁ ≤ canonicalLazyRefresh3AngleBits N₂ K₂ ∧
      canonicalSwapRefresh3LogHostScale B₁ N₁ K₁ ≤ canonicalLazyRefresh3LogHostScale B₂ N₂ K₂ ∧
      canonicalSwapRefresh3BivariateScale B₁ N₁ K₁ ≤ canonicalLazyRefresh3BivariateScale B₂ N₂ K₂ ∧
      (canonicalSwapRefresh3UniversalEnvelope C_init₁ C_loop₁ B₁ N₁ K₁).Le
        (canonicalLazyRefresh3UniversalEnvelope C_init₂ C_loop₂ B₂ N₂ K₂) ∧
      (canonicalSwapRefresh3PrimitiveEnvelope G_swap lookup_swap D_swap C_init₁ C_loop₁ B₁ N₁ K₁).Le
        (canonicalLazyRefresh3UniversalEnvelope C_init₂ C_loop₂ B₂ N₂ K₂) ∧
      (canonicalSwapRefresh3PolyEnvelope C_init₁ C_loop₁ B₁ N₁ K₁).Le
        (canonicalLazyRefresh3PolyEnvelope C_init₂ C_loop₂ B₂ N₂ K₂) ∧
      (canonicalSwapRefresh3AsymptoticEnvelope C_init₁ C_loop₁ B₁ N₁ K₁).Le
        (canonicalLazyRefresh3AsymptoticEnvelope C_init₂ C_loop₂ B₂ N₂ K₂) ∧
      (canonicalSwapRefresh3BivariateEnvelope C_init₁ C_loop₁ B₁ N₁ K₁).Le
        (canonicalLazyRefresh3BivariateEnvelope C_init₂ C_loop₂ B₂ N₂ K₂)) ∧
    -- (4) Parameter-eliminated & coherence-decoupled G2 execution endpoints across canonical regimes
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
          j = m + 2 * (K + 1) ∧
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ (1 / 2 : ℝ) ^ K ∧
          (∀ A : Operator (n + 1),
            weightedLift S_coal π (offDiagPart A) = 0 ∧
            stationaryProjector π (offDiagPart A) = 0)) ∧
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
          j = den * (2 + 2 * (K + 1)) ∧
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
              ((weightedLift S_lazy π_lazy)^[t]) (offDiagPart A)))) := by
  have hPrec := grandDAG_precision_to_gate_and_bit_cost_master_synthesis
  refine ⟨⟨hPrec.1, hPrec.2.1⟩, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro n κ S m B R J G lookup D C_init C_loop p r_step N_ε B_c B_M K₁ K₂ hK hcap
    exact logarithmic_five_level_cross_precision_chain
      m B R J G lookup D C_init C_loop p r_step N_ε B_c B_M hK hcap
  · intro n κ S G_swap lookup_swap D_swap C_init₁ C_init₂ C_loop₁ C_loop₂ B₁ B₂ N₁ N₂ K₁ K₂
      hCi hCl hB hN hK
    exact canonicalSwapRefresh3_le_lazyRefresh3_of_le
      G_swap lookup_swap D_swap hCi hCl hB hN hK
  · obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
      hC_init, hC_loop, hCoal⟩ :=
      uniformCoalescingSource_coherence_and_parameterEliminated_endpoint
    refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
      hC_init, hC_loop, ?_⟩
    intro n m hm hN K ρ hρ
    have h := hCoal hm hN K ρ hρ
    exact ⟨h.1.1, h.2.2.1.2.2.1, h.2.2.1.2.2.2.1,
      fun A => ⟨(h.2.2.2.1 A).2.1, (h.2.2.2.1 A).2.2.1⟩⟩
  · obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
      hC_init, hC_loop, hRef⟩ :=
      swapRefreshSource3_coherence_and_parameterEliminated_endpoint
    refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
      hC_init, hC_loop, ?_⟩
    intro m B R J p num den hm hR hJ2 hp hnum hle hB_lt K ρ hρ
    have h := hRef hm hR hJ2 hp hnum hle hB_lt K ρ hρ
    exact ⟨h.1.1, h.2.2.1.2.2.1, h.2.2.1.2.2.2.1,
      fun t A => (h.2.2.2.1 t A).1,
      h.2.2.2.2.2.2.2.2.2⟩
  · intro α_lazy_q α_ref_q hl0 hl1 hr0 hr1 num_ref den_ref B hnum_ref hle_ref hB_lt C_init C_loop K
    have h := lazyRefreshSwap3_parameterEliminated_master_endpoint
      α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hnum_ref hle_ref hB_lt C_init C_loop K
    exact ⟨⟨h.2.1.1, h.2.1.2.2.2⟩, fun t A => (h.2.2.2 t A).2.1⟩
/-! ## Part 2: Two-Way Convex Mixture Poincaré and Compiled Coherence Decoupling Endpoint (`twoWayMixture_poincare_and_compiled_coherence_endpoint`) -/

/-- Two-way convex mixture Poincaré and compiled coherence decoupling endpoint uniting:
1. `general_twoWay_convex_poincare_and_coherence_synthesis`: the exact 1-step convex variance
   reduction identity `stationaryVariance_kernelAct_twoWaySource_diff_eq`, 1-step variance
   convexity `stationaryVariance_kernelAct_twoWaySource_le`, two-sided and one-sided Poincaré
   inequalities (`poincare_inequality_twoWaySource`, `poincare_inequality_twoWaySource_left`,
   `poincare_inequality_twoWaySource_right`), `diagPart`/`offDiagPart` convex linearity, and
   squared Frobenius off-diagonal coherence convexity
   `frobeniusNormSq_offDiagPart_weightedLift_twoWaySource_le`,
2. `sharedRationalDiagonalCoherenceDecoupling_master_synthesis`: shared-register rational
   lazy-refresh trajectory compilation, exact ideal step-Kraus and compiled-Cesàro
   diagonal/off-diagonal decoupling, and `2 ^ (-(K + 1))` compiled Cesàro coherence-leakage and
   diagonal-decoupling precision budgets, and
3. `sharedRationalRefreshSwap3_coherence_decoupling_synthesis`: canonical `Fin 3` instantiation
   for `lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q`. -/
theorem twoWayMixture_poincare_and_compiled_coherence_endpoint :
    -- (1) General two-way convex mixture variance reduction identity, Poincaré & coherence convexity
    (∀ {n : ℕ} (S₀ S₁ : CouplingSource (Fin n)) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
      (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
      (f : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℂ),
      let S_α := twoWaySource S₀ S₁ α hα0 hα1
      let π_α := twoWayLaw S₀ S₁ α hα0 hα1 π₀ π₁ hprob
      (stationaryExpectation π₀.prob (kernelAct S_α f) = stationaryExpectation π₀.prob f ∧
       (1 - α) * stationaryVariance π₀.prob (kernelAct S₀ f) +
           α * stationaryVariance π₀.prob (kernelAct S₁ f) -
           stationaryVariance π₀.prob (kernelAct S_α f) =
         α * (1 - α) * ∑ x : Fin n, π₀.prob x * (kernelAct S₀ f x - kernelAct S₁ f x) ^ 2 ∧
       stationaryVariance π₀.prob (kernelAct S_α f) ≤
         (1 - α) * stationaryVariance π₀.prob (kernelAct S₀ f) +
           α * stationaryVariance π₀.prob (kernelAct S₁ f)) ∧
      ((∀ {γ₀ γ₁ : ℝ},
          γ₀ * stationaryVariance π₀.prob f ≤ dirichletForm S₀ π₀.prob f →
          γ₁ * stationaryVariance π₀.prob f ≤ dirichletForm S₁ π₀.prob f →
          ((1 - α) * γ₀ + α * γ₁) * stationaryVariance π₀.prob f ≤
            dirichletForm S_α π₀.prob f) ∧
       (∀ {γ₀ : ℝ},
          γ₀ * stationaryVariance π₀.prob f ≤ dirichletForm S₀ π₀.prob f →
          ((1 - α) * γ₀) * stationaryVariance π₀.prob f ≤ dirichletForm S_α π₀.prob f) ∧
       (∀ {γ₁ : ℝ},
          γ₁ * stationaryVariance π₀.prob f ≤ dirichletForm S₁ π₀.prob f →
          (α * γ₁) * stationaryVariance π₀.prob f ≤ dirichletForm S_α π₀.prob f)) ∧
      (diagPart (weightedLift S_α π_α A) =
         ((1 - α : ℝ) : ℂ) • diagPart (weightedLift S₀ π₀ A) +
           (α : ℂ) • diagPart (weightedLift S₁ π₁ A) ∧
       offDiagPart (weightedLift S_α π_α A) =
         ((1 - α : ℝ) : ℂ) • offDiagPart (weightedLift S₀ π₀ A) +
           (α : ℂ) • offDiagPart (weightedLift S₁ π₁ A) ∧
       frobeniusNormSq (offDiagPart (weightedLift S_α π_α A)) ≤
         (1 - α) * frobeniusNormSq (offDiagPart (weightedLift S₀ π₀ A)) +
           α * frobeniusNormSq (offDiagPart (weightedLift S₁ π₁ A)))) ∧
    -- (2) Shared-register rational lazy-refresh compiled diagonal/off-diagonal coherence decoupling
    (∀ {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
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
      (hT : compileTargets n (lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q)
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
      let r := T.registerBits
      let hn_r : n ≤ 2 ^ r :=
        (compileTargets_endpoint n (lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q)
          (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q) k T hT).2.2.2.2.1
      let t := quantitativeMixingSteps N_ε B_c (K + 1)
      let K_comp := compiledStepKraus S_lr π_lr hn_r checked
      let K_ideal := idealStepKraus S_lr π_lr
        (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q) T
      Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
        (1 / 2 : ℝ) ^ K ∧
      (∀ B : Operator n,
        diagPart (((stepKrausChannel K_ideal)^[t]) (offDiagPart B)) = 0 ∧
        diagPart (compiledCesaroChannel K_ideal t (offDiagPart B)) = 0 ∧
        diagPart (compiledCesaroChannel K_ideal t B) =
          diagPart (compiledCesaroChannel K_ideal t (diagPart B))) ∧
      (∀ (δ_t : ℝ),
        δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
        (∀ (B : Operator n) (x y : Fin n),
          (∀ m ∈ Finset.range (t + 1),
            ‖(((stepKrausChannel K_comp)^[m]) (offDiagPart B) -
              ((weightedLift S_lr π_lr)^[m]) (offDiagPart B)) x y‖ ≤ δ_t) →
          ‖(diagPart (compiledCesaroChannel K_comp t (offDiagPart B))) x y‖ ≤
            (1 / 2 : ℝ) ^ (K + 1)) ∧
        (∀ (B : Operator n) (x y : Fin n),
          (∀ m ∈ Finset.range (t + 1),
            ‖(((stepKrausChannel K_comp)^[m]) B -
              ((weightedLift S_lr π_lr)^[m]) B) x y‖ ≤ δ_t) →
          ‖(diagPart (compiledCesaroChannel K_comp t B)) x y -
              (diagPart (cesaroLift S_lr π_lr t (diagPart B))) x y‖ ≤
            (1 / 2 : ℝ) ^ (K + 1)))) ∧
    -- (3) Canonical Fin 3 instantiation for lazyRefreshSwapRationalCoupling3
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
      (∀ B : Operator 3,
        diagPart (compiledCesaroChannel K_ideal t (offDiagPart B)) = 0 ∧
        diagPart (compiledCesaroChannel K_ideal t B) =
          diagPart (compiledCesaroChannel K_ideal t (diagPart B)))) := by
  refine ⟨fun S₀ S₁ α hα0 hα1 π₀ π₁ hprob f A =>
      general_twoWay_convex_poincare_and_coherence_synthesis S₀ S₁ α hα0 hα1 π₀ π₁ hprob f A,
    ?_, ?_⟩
  · intro n D S π hCP C P π_q hC hP hπ hDB_q α_lazy_q α_ref_q hl0 hl1 hr0 hr1
      N_ε B_c B_M K k hk T hT s q hq hs hn_s checked hchk hN C_dom hC0 hCB hmass
      A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
    have h := sharedRationalDiagonalCoherenceDecoupling_master_synthesis (R := Unit)
      S π hCP C P π_q hC hP hπ hDB_q α_lazy_q α_ref_q hl0 hl1 hr0 hr1
      hk T hT s q hq hs hn_s checked hchk hN hC0 hCB hmass
      A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
    exact ⟨h.2.2.1.2.2.2.2,
      fun B => ⟨(h.2.2.2.1 B).1, (h.2.2.2.1 B).2.2.1, (h.2.2.2.1 B).2.2.2.1⟩,
      h.2.2.2.2.2.1⟩
  · intro D α_lazy_q α_ref_q hl0 hl1 hr0 hr1 N_ε B_M K k hk T hT s q hq hs hn_s
      checked hchk hN A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
    have h := sharedRationalRefreshSwap3_coherence_decoupling_synthesis (R := Unit)
      α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hk T hT s q hq hs hn_s checked hchk hN
      A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
    exact ⟨h.1, h.2.2.2.1.2.2.2.2,
      fun B => ⟨(h.2.2.2.2.1 B).2.2.1, (h.2.2.2.2.1 B).2.2.2.1⟩⟩
/-! ## Part 3: Grand Seven-Pillar Precision-Substituted Synthesis (`registered_scan_precision_substituted_seven_pillar_grand_synthesis`) -/

/-- Flagship seven-pillar synthesis theorem uniting:
- **Pillar 1 (G1 Algebraic & Integer Phase-Lattice Characterization)**:
  `GeneralChannelEndpoint` and `general_cp_unique_pure_iff`,
- **Pillar 2 (Complete Parameter-Eliminated & Coherence-Decoupled G2 Endpoints across All Four Canonical Regimes)**:
  `uniformCoalescingSource_coherence_and_parameterEliminated_endpoint`,
  `swapSource3_parameterEliminated_master_endpoint`,
  `swapRefreshSource3_coherence_and_parameterEliminated_endpoint`, and
  `lazyRefreshSwap3_parameterEliminated_master_endpoint`,
- **Pillar 3 (Target-Precision `K` Closed-Form Horizon Scaling, Marginal Bit-Width Growth & Joint Cross-Regime Dominance)**:
  `grandDAG_precision_to_gate_and_bit_cost_master_synthesis`,
- **Pillar 4 (Multi-Regime Lazy-Refresh and Inverse-Refresh-Rate Horizon Ledgers)**:
  `grandDAG_lazyRefresh_and_multiRegime_master_synthesis`,
- **Pillar 5 (Shared Rational Compiled Diagonal/Off-Diagonal Coherence Decoupling & `2^{-(K+1)}` Cesàro Budgets)**:
  `sharedRationalDiagonalCoherenceDecoupling_master_synthesis` and
  `sharedRationalRefreshSwap3_coherence_decoupling_synthesis`,
- **Pillar 6 (General Two-Way Convex Mixture Variance Reduction Identity, Additive Poincaré Spectral Gap & Frobenius Coherence Convexity)**:
  `general_twoWay_convex_poincare_and_coherence_synthesis`,
- **Pillar 7 (General Reversible Spectral & Quantum Coherence Projector Decoupling)**:
  `general_reversible_lazyRefresh_master_synthesis` and
  `general_quantum_coherence_and_diagonal_decoupling_synthesis`. -/
theorem registered_scan_precision_substituted_seven_pillar_grand_synthesis :
    -- Pillar 1: G1 Algebraic & Integer Phase-Lattice Characterization
    (GeneralChannelEndpoint ∧
      ∀ (n : ℕ) (S : CouplingSource (Fin n)) (π : StationaryLaw S)
        (_hi : Irreducible S) (o : Fin n),
        (CompletelyPositive (weightedMap S π) ∧
          ∀ A, IsPureDensityOperator A → weightedLift S π A = A → A = sourceTarget π) ↔
          (reshuffled S).PosSemidef ∧ phaseLattice S o = ⊤) ∧
    -- Pillar 2: Complete Parameter-Eliminated & Coherence-Decoupled G2 Endpoints across All Canonical Regimes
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
    -- Pillar 3: Target-Precision K Closed-Form Horizon Scaling, Marginal Bit-Width Growth & Joint Cross-Regime Dominance
    ((∀ (m N_ε r_step den B_c K : ℕ),
        canonicalCoalescingMixingSteps m K = m + 2 * (K + 1) ∧
        canonicalCoalescingMixingSteps m (K + 1) = canonicalCoalescingMixingSteps m K + 2 ∧
        canonicalSwapRefresh3MixingSteps N_ε K = 2 * N_ε * (K + 2) ∧
        canonicalSwapRefresh3MixingSteps N_ε (K + 1) =
          canonicalSwapRefresh3MixingSteps N_ε K + 2 * N_ε ∧
        canonicalLazyRefresh3MixingSteps N_ε K = 2 * N_ε * (K + 2) ∧
        canonicalLazyRefresh3MixingSteps N_ε (K + 1) =
          canonicalLazyRefresh3MixingSteps N_ε K + 2 * N_ε ∧
        rationalRefreshHorizonMixingSteps r_step den B_c K =
          r_step * den * (B_c + 2 * (K + 1)) ∧
        rationalRefreshHorizonMixingSteps r_step den B_c (K + 1) =
          rationalRefreshHorizonMixingSteps r_step den B_c K + 2 * r_step * den) ∧
      (∀ (p r_step N_ε B_c B_M K : ℕ),
        registeredScanLogCountPrecision p r_step N_ε B_c B_M K + 3 ≤
          registeredScanLogCountPrecision p r_step N_ε B_c B_M (K + 1) ∧
        registeredScanLogAngleBits p r_step N_ε B_c K + 1 ≤
          registeredScanLogAngleBits p r_step N_ε B_c (K + 1)) ∧
      (∀ {n κ : ℕ} {S : CouplingSource (Fin n)}
        (m B R J : ℕ)
        (G : GrandRepresentation S κ)
        (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
        (D : GrandNumericalFields n κ)
        (C_init C_loop p r_step N_ε B_c B_M K₁ K₂ : ℕ),
        K₁ ≤ K₂ →
        R + J = p + 1 →
        (logarithmicPrimitiveEnvelope m B R J G lookup D C_init C_loop p r_step N_ε B_c B_M K₁).Le
          (logarithmicPrimitiveEnvelope m B R J G lookup D C_init C_loop p r_step N_ε B_c B_M K₂) ∧
        (bivariateLogDegreeEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K₁).Le
          (bivariateLogDegreeEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K₂) ∧
        (logarithmicPrimitiveEnvelope m B R J G lookup D C_init C_loop p r_step N_ε B_c B_M K₁).Le
          (bivariateLogDegreeEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K₂)) ∧
      (∀ {n κ : ℕ} {S : CouplingSource (Fin n)}
        (G_swap : GrandRepresentation S κ)
        (lookup_swap : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
        (D_swap : GrandNumericalFields n κ)
        (C_init₁ C_init₂ C_loop₁ C_loop₂ B₁ B₂ N₁ N₂ K₁ K₂ : ℕ),
        C_init₁ ≤ C_init₂ →
        C_loop₁ ≤ C_loop₂ →
        B₁ ≤ B₂ →
        N₁ ≤ N₂ →
        K₁ ≤ K₂ →
        (canonicalSwapRefresh3PrimitiveEnvelope G_swap lookup_swap D_swap
            C_init₁ C_loop₁ B₁ N₁ K₁).Le
          (canonicalLazyRefresh3UniversalEnvelope C_init₂ C_loop₂ B₂ N₂ K₂) ∧
        (canonicalSwapRefresh3BivariateEnvelope C_init₁ C_loop₁ B₁ N₁ K₁).Le
          (canonicalLazyRefresh3BivariateEnvelope C_init₂ C_loop₂ B₂ N₂ K₂))) ∧
    -- Pillar 4: Multi-Regime Lazy-Refresh and Inverse-Refresh-Rate Horizon Ledgers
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
    -- Pillar 5: Shared Rational Compiled Diagonal/Off-Diagonal Coherence Decoupling & 2^{-(K+1)} Cesàro Budgets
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
        (hT : compileTargets n (lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q)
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
        let r := T.registerBits
        let hn_r : n ≤ 2 ^ r :=
          (compileTargets_endpoint n (lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q)
            (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q) k T hT).2.2.2.2.1
        let t := quantitativeMixingSteps N_ε B_c (K + 1)
        let K_comp := compiledStepKraus S_lr π_lr hn_r checked
        let K_ideal := idealStepKraus S_lr π_lr
          (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q) T
        Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
          (1 / 2 : ℝ) ^ K ∧
        (∀ B : Operator n,
          diagPart (((stepKrausChannel K_ideal)^[t]) (offDiagPart B)) = 0 ∧
          diagPart (compiledCesaroChannel K_ideal t (offDiagPart B)) = 0 ∧
          diagPart (compiledCesaroChannel K_ideal t B) =
            diagPart (compiledCesaroChannel K_ideal t (diagPart B))) ∧
        (∀ (δ_t : ℝ),
          δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
          (∀ (B : Operator n) (x y : Fin n),
            (∀ m ∈ Finset.range (t + 1),
              ‖(((stepKrausChannel K_comp)^[m]) (offDiagPart B) -
                ((weightedLift S_lr π_lr)^[m]) (offDiagPart B)) x y‖ ≤ δ_t) →
            ‖(diagPart (compiledCesaroChannel K_comp t (offDiagPart B))) x y‖ ≤
              (1 / 2 : ℝ) ^ (K + 1)) ∧
          (∀ (B : Operator n) (x y : Fin n),
            (∀ m ∈ Finset.range (t + 1),
              ‖(((stepKrausChannel K_comp)^[m]) B -
                ((weightedLift S_lr π_lr)^[m]) B) x y‖ ≤ δ_t) →
            ‖(diagPart (compiledCesaroChannel K_comp t B)) x y -
                (diagPart (cesaroLift S_lr π_lr t (diagPart B))) x y‖ ≤
              (1 / 2 : ℝ) ^ (K + 1)))) ∧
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
        (∀ B : Operator 3,
          diagPart (compiledCesaroChannel K_ideal t (offDiagPart B)) = 0 ∧
          diagPart (compiledCesaroChannel K_ideal t B) =
            diagPart (compiledCesaroChannel K_ideal t (diagPart B))))) ∧
    -- Pillar 6: General Two-Way Convex Mixture Variance Reduction Identity, Additive Poincaré Spectral Gap & Frobenius Coherence Convexity
    (∀ {n : ℕ} (S₀ S₁ : CouplingSource (Fin n)) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
      (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
      (f : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℂ),
      let S_α := twoWaySource S₀ S₁ α hα0 hα1
      let π_α := twoWayLaw S₀ S₁ α hα0 hα1 π₀ π₁ hprob
      (stationaryExpectation π₀.prob (kernelAct S_α f) = stationaryExpectation π₀.prob f ∧
       (1 - α) * stationaryVariance π₀.prob (kernelAct S₀ f) +
           α * stationaryVariance π₀.prob (kernelAct S₁ f) -
           stationaryVariance π₀.prob (kernelAct S_α f) =
         α * (1 - α) * ∑ x : Fin n, π₀.prob x * (kernelAct S₀ f x - kernelAct S₁ f x) ^ 2 ∧
       stationaryVariance π₀.prob (kernelAct S_α f) ≤
         (1 - α) * stationaryVariance π₀.prob (kernelAct S₀ f) +
           α * stationaryVariance π₀.prob (kernelAct S₁ f)) ∧
      ((∀ {γ₀ γ₁ : ℝ},
          γ₀ * stationaryVariance π₀.prob f ≤ dirichletForm S₀ π₀.prob f →
          γ₁ * stationaryVariance π₀.prob f ≤ dirichletForm S₁ π₀.prob f →
          ((1 - α) * γ₀ + α * γ₁) * stationaryVariance π₀.prob f ≤
            dirichletForm S_α π₀.prob f) ∧
       (∀ {γ₀ : ℝ},
          γ₀ * stationaryVariance π₀.prob f ≤ dirichletForm S₀ π₀.prob f →
          ((1 - α) * γ₀) * stationaryVariance π₀.prob f ≤ dirichletForm S_α π₀.prob f) ∧
       (∀ {γ₁ : ℝ},
          γ₁ * stationaryVariance π₀.prob f ≤ dirichletForm S₁ π₀.prob f →
          (α * γ₁) * stationaryVariance π₀.prob f ≤ dirichletForm S_α π₀.prob f)) ∧
      (diagPart (weightedLift S_α π_α A) =
         ((1 - α : ℝ) : ℂ) • diagPart (weightedLift S₀ π₀ A) +
           (α : ℂ) • diagPart (weightedLift S₁ π₁ A) ∧
       offDiagPart (weightedLift S_α π_α A) =
         ((1 - α : ℝ) : ℂ) • offDiagPart (weightedLift S₀ π₀ A) +
           (α : ℂ) • offDiagPart (weightedLift S₁ π₁ A) ∧
       frobeniusNormSq (offDiagPart (weightedLift S_α π_α A)) ≤
         (1 - α) * frobeniusNormSq (offDiagPart (weightedLift S₀ π₀ A)) +
           α * frobeniusNormSq (offDiagPart (weightedLift S₁ π₁ A)))) ∧
    -- Pillar 7: General Reversible Spectral & Quantum Coherence Projector Decoupling
    ((∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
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
           (((1 - α) ^ t : ℝ) : ℂ) • ((weightedLift S π)^[t]) (offDiagPart A)))) := by
  exact ⟨registered_scan_complete_multi_regime_and_coherence_master_synthesis.1,
    registered_scan_complete_multi_regime_and_coherence_master_synthesis.2.1,
    grandDAG_precision_to_gate_and_bit_cost_master_synthesis,
    grandDAG_lazyRefresh_and_multiRegime_master_synthesis,
    twoWayMixture_poincare_and_compiled_coherence_endpoint.2,
    twoWayMixture_poincare_and_compiled_coherence_endpoint.1,
    ⟨registered_scan_complete_multi_regime_and_coherence_master_synthesis.2.2.2.2.1,
     registered_scan_complete_multi_regime_and_coherence_master_synthesis.2.2.2.2.2⟩⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
  (precisionSubstituted_multiRegime_cross_precision_endpoint
   twoWayMixture_poincare_and_compiled_coherence_endpoint
   registered_scan_precision_substituted_seven_pillar_grand_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
  (precisionSubstituted_multiRegime_cross_precision_endpoint
   twoWayMixture_poincare_and_compiled_coherence_endpoint
   registered_scan_precision_substituted_seven_pillar_grand_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
