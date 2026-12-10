import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanCompleteTwentyWaveGrandSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGMultiSampleCesaroBitAndGateSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalEvenPowerAndIteratedDirichletBridge
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumKMSInnerProductAndDetailedBalance
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# Registered-Scan Eleven-Pillar Twenty-One-Wave Grand Synthesis: Multi-Sample Cesàro Semiring Laws, Shared-Register Even-Power Dirichlet Relaxation, and Quantum KMS Diagonal Inner Products

This module is the Wave 22 Track 22C synthesis layer of the Coupling-CP Characterization program.
It upgrades the Wave 21 ten-pillar grand synthesis
(`RegisteredScanCompleteTwentyWaveGrandSynthesis`) to an **eleven-pillar twenty-one-wave flagship
synthesis** uniting all ten existing pillars with the three Wave 21 foundations:

1. **Multi-Sample Cesàro Ledger Semiring Algebra & Four-Regime Cumulative Dominance
   (`GrandDAGMultiSampleCesaroBitAndGateSynthesis`)**:
   - Componentwise execution-ledger addition (`addExecutionLedger`, `zeroExecutionLedger`),
     scalar distributivity (`scaleExecutionLedger_add`), range-sum recursion
     (`finsetSumExecutionLedger_range_succ`), and marginal $K \mapsto K + 1$ sample-increment
     decomposition (`scaleExecutionLedger_iteratedConvexMixtureCesaroSampleCount_succ_K`),
   - Canonical $(m, K)$ coalescing and rational refresh-horizon $(\mathrm{den}, K)$ 5-level
     cumulative Cesàro execution envelopes,
   - Four-regime cumulative Cesàro comparison chain
     (`grandDAG_four_canonical_regimes_cesaroCumulative_chain`).

2. **Shared-Register Rational Even-Power Positivity & Compiled Cesàro Dirichlet Energy Tracking
   (`SharedRationalEvenPowerAndIteratedDirichletBridge`)**:
   - Rational-cast even-power positivity $0 \le (\mathbb{E}_\pi[f])^2 \le \langle f, P_{lr}^{2t} f\rangle_\pi \le \langle f, f\rangle_\pi$
     and $2t$-step variance decomposition from `IsRationalDetailedBalanced`,
   - Rational-cast $2t$-step iterated Dirichlet energy variance-relaxation identity
     $\mathcal{E}^{(2t)}_{S_{lr}}(f) = \operatorname{Var}_\pi(f) - \operatorname{Var}_\pi(P_{lr}^t f)$,
     monotonicity, geometric lower bound $(1 - (1 - \alpha_{\mathrm{ref}})^{2t})\operatorname{Var}_\pi(f)$,
     and Cesàro Dirichlet energy time-average decomposition,
   - Exact ideal compiled-Cesàro Dirichlet energy identity and precision-budgeted
     $(\sum_x |g(x)|) 2^{-(K+1)}$ compiled Cesàro Dirichlet energy tracking.

3. **Stationary Quantum KMS Diagonal Inner Product & Quantum Diagonal Dirichlet Energy
   (`GeneralQuantumKMSInnerProductAndDetailedBalance`)**:
   - Stationary-weighted diagonal observable embedding `diagObservable`, $\pi$-relative real
     diagonal extraction `realDiag`, and stationary KMS diagonal inner product `kmsDiagInner`,
   - Exact quantum–classical diagonal intertwining of `weightedLift`, iterates, and `cesaroLift`,
   - Reversible KMS diagonal self-adjointness of `weightedLift`, `(weightedLift)^[t]`, and
     `cesaroLift`, even-power KMS positivity $0 \le \langle A, \Phi^{2t}(A)\rangle_{\mathrm{KMS},\pi}$,
     and $2t$-step quantum diagonal Dirichlet energy variance-drop identity
     `quantumDiagDirichletEnergy_two_mul_eq_variance_diff`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

set_option autoImplicit false
set_option maxHeartbeats 3000000

open Turing


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGUniversalRegisteredScan
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLazyRefreshAndMultiRegimeLedger
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGPrecisionToGateAndBitCostBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGTwoWayMixtureAndConvexScheduleLedger
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCesaroHorizonAndTotalBitBudget
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCesaroCumulativeGateAndHostEnvelope
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGMultiSampleCesaroBitAndGateSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSpectralContractionAndVarianceBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralCesaroMixingAndProjectorSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleSpectralAndLazyRefreshBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumCoherenceDecayAndSpectralProjector
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralConvexMixturePoincareAndErgodicSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralMultiStepDirichletAndCesaroVarianceBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleRayleighQuotientAndSpectralGap
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleEvenPowerPositivityAndDirichlet
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumKMSInnerProductAndDetailedBalance
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingCost
open Matrix GrandDAGScan FixedAngle GrandObserved
open RegisteredScanMass RegisteredScanCleanupLayout
open RegisteredScanController RegisteredScanFiniteSourcePlan
open RegisteredScanExternalEventStep RegisteredScanExternalTranscript
open RegisteredScanDriverLoopTrace RegisteredScanPrimitiveTableBudget GrandDAGTableHostBill
open GrandDAGLookupTableSynthesis GrandDAGTotalHostComplexity
open GrandDAGUniversalHostAndTableSynthesis GrandDAGCardinalityPolynomialSynthesis
open RegisteredScanQuantitativeSchedule RegisteredScanPrecisionToComplexity
open GrandDAGMasterComplexityDominance RegisteredScanCompleteG2
open GrandDAGLogarithmicComplexitySynthesis RegisteredScanCanonicalSourceSynthesis
open RegisteredScanLogarithmicMasterSynthesis GrandDAGAsymptoticDegreeSynthesis
open GrandDAGLogarithmicDegreeDominance GrandDAGCanonicalParameterElimination
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Multi-Sample Cesàro Ledger Semiring, Four-Regime Cumulative Chain & Shared-Register Even-Power Endpoint (`fourRegime_cesaroSemiring_and_sharedRational_evenPower_endpoint`) -/

/-- Endpoint combining:
1. `grandDAG_multiSample_cesaro_bit_and_gate_master_synthesis`: additive execution-ledger
   distributivity (`scaleExecutionLedger_add`), `Finset.range` step recursion
   (`finsetSumExecutionLedger_range_succ`), marginal $K \mapsto K + 1$ sample-increment
   decomposition (`scaleExecutionLedger_iteratedConvexMixtureCesaroSampleCount_succ_K`), and
   5-level cumulative Cesàro hierarchy for the canonical `(m, K)` coalescing regime,
2. `grandDAG_four_canonical_regimes_cesaroCumulative_chain`: four-regime cumulative Cesàro
   comparison chain uniting Regime I (`H = 0` singleton gate polynomial bound), Regime II
   (`canonicalCoalescing` at `N_ε = 1` dominated by `rationalRefreshHorizon` at `1 ≤ den`), and
   Regimes III–IV (`SwapRefresh3` at `d = 1` dominated by `LazyRefresh3` at `d = 2`), and
3. `sharedRationalEvenPowerAndIteratedDirichlet_master_synthesis`: shared-register rational
   compilation, rational-cast even-power positivity $0 \le \langle f, P_{lr}^{2t} f\rangle_\pi$,
   $2t$-step iterated Dirichlet energy variance-relaxation identity, geometric lower bound,
   exact ideal compiled-Cesàro Dirichlet energy identity, and $(\sum_x |g(x)|) 2^{-(K+1)}$
   compiled Cesàro Dirichlet energy precision budget. -/
theorem fourRegime_cesaroSemiring_and_sharedRational_evenPower_endpoint :
    -- (1) Multi-sample Cesàro execution-ledger semiring laws & canonical coalescing cumulative hierarchy
    ((∀ (S₁ S₂ j r_step N_ε B_c K : ℕ) (L : TotalExecutionLedger) (f : ℕ → TotalExecutionLedger),
        scaleExecutionLedger (S₁ + S₂) L =
          addExecutionLedger (scaleExecutionLedger S₁ L) (scaleExecutionLedger S₂ L) ∧
        finsetSumExecutionLedger (Finset.range (j + 1)) f =
          addExecutionLedger (finsetSumExecutionLedger (Finset.range j) f) (f j) ∧
        scaleExecutionLedger (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c (K + 1)) L =
          addExecutionLedger
            (scaleExecutionLedger (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K) L)
            (scaleExecutionLedger (2 * r_step * N_ε) L)) ∧
      (∀ {n κ m : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S κ)
        (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
        (D : GrandNumericalFields n κ)
        (C_init C_loop K : ℕ),
        0 < m →
        (canonicalCoalescingPrimitiveEnvelope G lookup D C_init C_loop m K).Le
          (canonicalCoalescingCesaroCumulativePrimitiveEnvelope G lookup D C_init C_loop m K) ∧
        (canonicalCoalescingCesaroCumulativePrimitiveEnvelope G lookup D C_init C_loop m K).Le
          (canonicalCoalescingCesaroCumulativeBivariateEnvelope C_init C_loop m K)) ∧
      (∀ {n κ m den : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S κ)
        (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
        (D : GrandNumericalFields n κ)
        (C_init C_loop B N₁ N₂ K : ℕ),
        1 ≤ den →
        N₁ ≤ N₂ →
        (canonicalCoalescingCesaroCumulativePrimitiveEnvelope G lookup D C_init C_loop m K).Le
          (rationalRefreshHorizonCesaroCumulativePrimitiveEnvelope m m m 0 G lookup D
            C_init C_loop (m - 1) 1 den m (2 * m) K) ∧
        (canonicalCoalescingCesaroCumulativeBivariateEnvelope C_init C_loop m K).Le
          (rationalRefreshHorizonCesaroCumulativeBivariateEnvelope m m m 0
            C_init C_loop (m - 1) 1 den m (2 * m) K) ∧
        (canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope C_init C_loop B N₁ K).Le
          (canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope C_init C_loop B N₂ K))) ∧
    -- (2) Four-regime cumulative Cesàro comparison chain (H = 0 singleton, Coalescing ≤ RationalRefresh & SwapRefresh3 ≤ LazyRefresh3)
    ((∀ (n m L : ℕ)
        (e : GrandDAGWord.Wires m 0 0
          (synthPreimageBlock m 0 0 (identityWeightedSlots n 1).lookup).nodes
          (GrandDAGScan.block (synthImageBlock (identityGrandRep n) m 0)
            (synthPreimageBlock m 0 0 (identityWeightedSlots n 1).lookup)).nodes ↪ Fin L),
        (universalSingletonWord (identityGrandRep n) (identityWeightedSlots n 1) e).length ≤
          cardinalitySingletonGatePoly m) ∧
      (∀ {n κ m den : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S κ)
        (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
        (D : GrandNumericalFields n κ),
        1 ≤ den →
        ∀ (C_init C_loop K : ℕ),
          canonicalCoalescingCesaroSampleCount m K ≤
            rationalRefreshHorizonCesaroSampleCount 1 den m K ∧
          (canonicalCoalescingCesaroCumulativePrimitiveEnvelope G lookup D C_init C_loop m K).Le
            (rationalRefreshHorizonCesaroCumulativePrimitiveEnvelope m m m 0 G lookup D
              C_init C_loop (m - 1) 1 den m (2 * m) K) ∧
          (canonicalCoalescingCesaroCumulativeBivariateEnvelope C_init C_loop m K).Le
            (rationalRefreshHorizonCesaroCumulativeBivariateEnvelope m m m 0
              C_init C_loop (m - 1) 1 den m (2 * m) K)) ∧
      (∀ {C_init₁ C_init₂ C_loop₁ C_loop₂ B₁ B₂ N₁ N₂ K₁ K₂ : ℕ},
        C_init₁ ≤ C_init₂ →
        C_loop₁ ≤ C_loop₂ →
        B₁ ≤ B₂ →
        N₁ ≤ N₂ →
        K₁ ≤ K₂ →
        (canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope C_init₁ C_loop₁ B₁ N₁ K₁).Le
          (canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope C_init₂ C_loop₂ B₂ N₂ K₂))) ∧
    -- (3) Shared-register rational even-power positivity & compiled Cesàro Dirichlet energy master synthesis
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
      let P_lr := lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q
      let r := T.registerBits
      let hn_r : n ≤ 2 ^ r :=
        (compileTargets_endpoint n (lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q)
          P_lr k T hT).2.2.2.2.1
      let t := quantitativeMixingSteps N_ε B_c (K + 1)
      let K_comp := compiledStepKraus S_lr π_lr hn_r checked
      let K_ideal := idealStepKraus S_lr π_lr P_lr T
      Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤ (1 / 2 : ℝ) ^ K ∧
      (∀ f : Fin n → ℝ,
        0 ≤ stationaryInner π.prob f (iterKernelAct S_lr (2 * t) f) ∧
        stationaryVariance π.prob (iterKernelAct S_lr t f) =
          stationaryInner π.prob f (iterKernelAct S_lr (2 * t) f) -
            (stationaryExpectation π.prob f) ^ 2 ∧
        (stationaryExpectation π.prob f) ^ 2 ≤
          stationaryInner π.prob f (iterKernelAct S_lr (2 * t) f) ∧
        stationaryInner π.prob f (iterKernelAct S_lr (2 * t) f) ≤
          stationaryInner π.prob f f ∧
        iterDirichletEnergy S_lr π.prob (2 * t) f =
          stationaryVariance π.prob f - stationaryVariance π.prob (iterKernelAct S_lr t f) ∧
        0 ≤ iterDirichletEnergy S_lr π.prob (2 * t) f ∧
        iterDirichletEnergy S_lr π.prob (2 * t) f ≤ stationaryVariance π.prob f ∧
        (∀ {m : ℕ}, m ≤ t →
          iterDirichletEnergy S_lr π.prob (2 * m) f ≤
            iterDirichletEnergy S_lr π.prob (2 * t) f) ∧
        (1 - (1 - (α_ref_q : ℝ)) ^ (2 * t)) * stationaryVariance π.prob f ≤
          iterDirichletEnergy S_lr π.prob (2 * t) f ∧
        cesaroDirichletEnergy S_lr (fun x => (π_q x : ℝ)) t f =
          (t + 1 : ℝ)⁻¹ *
            ∑ m ∈ Finset.range (t + 1), iterDirichletEnergy S_lr (fun x => (π_q x : ℝ)) m f) ∧
      (∀ g : Fin n → ℝ,
        diagPart
            (compiledCesaroChannel K_ideal t
              (Matrix.diagonal (fun y => (π.prob y : ℂ) * (g y : ℂ)))) =
          Matrix.diagonal (fun a => ((π.prob a * cesaroKernelAct S_lr t g a : ℝ) : ℂ)) ∧
        ((stationaryInner π.prob g g : ℝ) : ℂ) -
            (∑ x : Fin n,
              (g x : ℂ) *
                (compiledCesaroChannel K_ideal t
                  (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x) =
          ((cesaroDirichletEnergy S_lr π.prob t g : ℝ) : ℂ)) ∧
      (∀ (δ_t : ℝ),
        δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
        ∀ g : Fin n → ℝ,
          (∀ x : Fin n, ∀ m ∈ Finset.range (t + 1),
            ‖(((stepKrausChannel K_comp)^[m])
                (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ))) -
              ((weightedLift S_lr π_lr)^[m])
                (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x‖ ≤ δ_t) →
          ‖(((stationaryInner π.prob g g : ℝ) : ℂ) -
              (∑ x : Fin n,
                (g x : ℂ) *
                  (compiledCesaroChannel K_comp t
                    (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x)) -
            ((cesaroDirichletEnergy S_lr π.prob t g : ℝ) : ℂ)‖ ≤
            (∑ x : Fin n, |g x|) * (1 / 2 : ℝ) ^ (K + 1))) := by
  refine ⟨grandDAG_multiSample_cesaro_bit_and_gate_master_synthesis,
    grandDAG_four_canonical_regimes_cesaroCumulative_chain, ?_⟩
  intro n D S π hCP C P π_q hC hP hπ hDB_q α_lazy_q α_ref_q hl0 hl1 hr0 hr1
    N_ε B_c B_M K k hk T hT s q hq hs hn_s checked hchk hN C_dom hC0 hCB hmass
    A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  have h := sharedRationalEvenPowerAndIteratedDirichlet_master_synthesis (R := Unit)
    S π hCP C P π_q hC hP hπ hDB_q α_lazy_q α_ref_q hl0 hl1 hr0 hr1
    hk T hT s q hq hs hn_s checked hchk hN hC0 hCB hmass
    A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  exact ⟨h.2.2.1.2.2.2.2, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-! ## Part 2: Stationary Quantum KMS Diagonal Inner Product, Quantum Diagonal Dirichlet Energy & `Fin 3` Lazy-Refresh Endpoint (`quantumKMS_diagDirichlet_and_swapLazyRefresh3_endpoint`) -/

/-- Endpoint combining:
1. `general_quantum_kms_inner_product_and_detailed_balance_synthesis`: quantum–classical diagonal
   intertwining of `weightedLift` iterates and `cesaroLift`, reversible KMS diagonal
   self-adjointness, even-power KMS positivity $0 \le \langle A, \Phi^{2t}(A)\rangle_{\mathrm{KMS},\pi}$,
   $2t$-step quantum diagonal Dirichlet energy variance-drop identity, non-negativity,
   monotonicity, `refreshSource` geometric lower bound
   (`quantumDiagDirichletEnergy_two_mul_refreshSource_ge`), and off-diagonal vanishing
   (`kmsDiagInner_offDiagPart_left`, `quantumDiagDirichletEnergy_offDiagPart`),
2. Unconditional specialization to `swapSource3` and `swapLaw3` (discharging
   `swapSource3.DetailedBalanced swapLaw3.prob` and `∀ x, 0 < swapLaw3.prob x`), including isometric
   intertwining on `diagObservable swapLaw3.prob`, and
3. `sharedRationalRefreshSwap3_evenPowerDirichlet_synthesis`: concrete `Fin 3` shared-register
   compilation and compiled Cesàro Dirichlet energy tracking for `lazyRefreshSwapRationalCoupling3`. -/
theorem quantumKMS_diagDirichlet_and_swapLazyRefresh3_endpoint :
    -- (1) General reversible quantum KMS diagonal inner product & quantum diagonal Dirichlet energy
    (∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
      (_hDB : S.DetailedBalanced π.prob)
      (α_ref : ℝ) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
      {s t : ℕ} (_hst : s ≤ t) (A B : Matrix (Fin n) (Fin n) ℂ),
      realDiag π.prob (((weightedLift S π)^[t]) A) =
        iterKernelAct S t (realDiag π.prob A) ∧
      realDiag π.prob (cesaroLift S π t A) =
        cesaroKernelAct S t (realDiag π.prob A) ∧
      kmsDiagInner π.prob A (weightedLift S π B) =
        kmsDiagInner π.prob (weightedLift S π A) B ∧
      kmsDiagInner π.prob A (((weightedLift S π)^[t]) B) =
        kmsDiagInner π.prob (((weightedLift S π)^[t]) A) B ∧
      kmsDiagInner π.prob A (cesaroLift S π t B) =
        kmsDiagInner π.prob (cesaroLift S π t A) B ∧
      0 ≤ kmsDiagInner π.prob A (((weightedLift S π)^[2 * t]) A) ∧
      quantumDiagDirichletEnergy S π.prob (2 * t) A =
        stationaryVariance π.prob (realDiag π.prob A) -
          stationaryVariance π.prob (realDiag π.prob (((weightedLift S π)^[t]) A)) ∧
      0 ≤ quantumDiagDirichletEnergy S π.prob (2 * t) A ∧
      quantumDiagDirichletEnergy S π.prob (2 * s) A ≤
        quantumDiagDirichletEnergy S π.prob (2 * t) A ∧
      (1 - (1 - α_ref) ^ (2 * t)) * stationaryVariance π.prob (realDiag π.prob A) ≤
        quantumDiagDirichletEnergy (refreshSource S π α_ref hr0 hr1) π.prob (2 * t) A ∧
      kmsDiagInner π.prob (offDiagPart A) B = 0 ∧
      quantumDiagDirichletEnergy S π.prob t (offDiagPart A) = 0) ∧
    -- (2) Unconditional specialization to swapSource3 & swapLaw3 on Fin 3
    (∀ (α_ref : ℝ) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
      {s t : ℕ} (_hst : s ≤ t) (f g : Fin 3 → ℝ) (A B : Matrix (Fin 3) (Fin 3) ℂ),
      kmsDiagInner swapLaw3.prob
          (diagObservable swapLaw3.prob f) (diagObservable swapLaw3.prob g) =
        stationaryInner swapLaw3.prob f g ∧
      quantumDiagDirichletEnergy swapSource3 swapLaw3.prob t
          (diagObservable swapLaw3.prob f) =
        iterDirichletEnergy swapSource3 swapLaw3.prob t f ∧
      kmsDiagInner swapLaw3.prob A (weightedLift swapSource3 swapLaw3 B) =
        kmsDiagInner swapLaw3.prob (weightedLift swapSource3 swapLaw3 A) B ∧
      kmsDiagInner swapLaw3.prob A (((weightedLift swapSource3 swapLaw3)^[t]) B) =
        kmsDiagInner swapLaw3.prob (((weightedLift swapSource3 swapLaw3)^[t]) A) B ∧
      kmsDiagInner swapLaw3.prob A (cesaroLift swapSource3 swapLaw3 t B) =
        kmsDiagInner swapLaw3.prob (cesaroLift swapSource3 swapLaw3 t A) B ∧
      0 ≤ kmsDiagInner swapLaw3.prob A (((weightedLift swapSource3 swapLaw3)^[2 * t]) A) ∧
      quantumDiagDirichletEnergy swapSource3 swapLaw3.prob (2 * t) A =
        stationaryVariance swapLaw3.prob (realDiag swapLaw3.prob A) -
          stationaryVariance swapLaw3.prob
            (realDiag swapLaw3.prob (((weightedLift swapSource3 swapLaw3)^[t]) A)) ∧
      0 ≤ quantumDiagDirichletEnergy swapSource3 swapLaw3.prob (2 * t) A ∧
      quantumDiagDirichletEnergy swapSource3 swapLaw3.prob (2 * s) A ≤
        quantumDiagDirichletEnergy swapSource3 swapLaw3.prob (2 * t) A ∧
      (1 - (1 - α_ref) ^ (2 * t)) * stationaryVariance swapLaw3.prob (realDiag swapLaw3.prob A) ≤
        quantumDiagDirichletEnergy
          (refreshSource swapSource3 swapLaw3 α_ref hr0 hr1) swapLaw3.prob (2 * t) A) ∧
    -- (3) Concrete Fin 3 shared-register compilation & compiled Cesàro Dirichlet energy tracking
    (∀ {D : ℕ} (α_lazy_q α_ref_q : ℚ)
      (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
      (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
      {N_ε B_M K k : ℕ}
      (_hk : trajectoryCompilationPrecision (quantitativeMixingSteps N_ε 2 (K + 1)) B_M K ≤ k)
      (T : RoundedTargets 3)
      (hT : compileTargets 3 (lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q)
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
      let P_lr := lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q
      let r := T.registerBits
      let hn_r : 3 ≤ 2 ^ r :=
        (compileTargets_endpoint 3 (lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q)
          P_lr k T hT).2.2.2.2.1
      let t := quantitativeMixingSteps N_ε 2 (K + 1)
      let K_comp := compiledStepKraus S_lr π_lr hn_r checked
      let K_ideal := idealStepKraus S_lr π_lr P_lr T
      (∀ (m : ℕ) (x y : Fin 3),
        SourcePair.survival S_lr m x y ≤ if x = y then 0 else (1 - (α_ref_q : ℝ)) ^ m) ∧
      Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget swapLaw3)) / 2 ≤ (1 / 2 : ℝ) ^ K ∧
      (∀ g : Fin 3 → ℝ,
        diagPart
            (compiledCesaroChannel K_ideal t
              (Matrix.diagonal (fun y => (swapLaw3.prob y : ℂ) * (g y : ℂ)))) =
          Matrix.diagonal (fun a => ((swapLaw3.prob a * cesaroKernelAct S_lr t g a : ℝ) : ℂ)) ∧
        ((stationaryInner swapLaw3.prob g g : ℝ) : ℂ) -
            (∑ x : Fin 3,
              (g x : ℂ) *
                (compiledCesaroChannel K_ideal t
                  (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ)))) x x) =
          ((cesaroDirichletEnergy S_lr swapLaw3.prob t g : ℝ) : ℂ)) ∧
      (∀ (δ_t : ℝ),
        δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
        ∀ g : Fin 3 → ℝ,
          (∀ x : Fin 3, ∀ m ∈ Finset.range (t + 1),
            ‖(((stepKrausChannel K_comp)^[m])
                (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ))) -
              ((weightedLift S_lr π_lr)^[m])
                (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ)))) x x‖ ≤ δ_t) →
          ‖(((stationaryInner swapLaw3.prob g g : ℝ) : ℂ) -
              (∑ x : Fin 3,
                (g x : ℂ) *
                  (compiledCesaroChannel K_comp t
                    (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ)))) x x)) -
            ((cesaroDirichletEnergy S_lr swapLaw3.prob t g : ℝ) : ℂ)‖ ≤
            (∑ x : Fin 3, |g x|) * (1 / 2 : ℝ) ^ (K + 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n S π hDB α_ref hr0 hr1 s t hst A B
    have hKMS := general_quantum_kms_inner_product_and_detailed_balance_synthesis S π hDB hst A B
    exact ⟨hKMS.1, hKMS.2.1, hKMS.2.2.1, hKMS.2.2.2.1, hKMS.2.2.2.2.1, hKMS.2.2.2.2.2.1,
      hKMS.2.2.2.2.2.2.1, hKMS.2.2.2.2.2.2.2.1, hKMS.2.2.2.2.2.2.2.2,
      quantumDiagDirichletEnergy_two_mul_refreshSource_ge S π α_ref hr0 hr1 hDB t A,
      kmsDiagInner_offDiagPart_left π.prob A B,
      quantumDiagDirichletEnergy_offDiagPart S π.prob t A⟩
  · intro α_ref hr0 hr1 s t hst f g A B
    have hDB := detailedBalanced_of_isRationalDetailedBalanced
      swapSource3 swapLaw3.prob swapRationalKernel3 uniformRationalProb3
      swapRationalKernel3_cast uniformRationalProb3_cast
      isRationalDetailedBalanced_swapRationalKernel3
    have hKMS := general_quantum_kms_inner_product_and_detailed_balance_synthesis
      swapSource3 swapLaw3 hDB hst A B
    exact ⟨kmsDiagInner_diagObservable swapLaw3.positive f g,
      quantumDiagDirichletEnergy_diagObservable swapSource3 swapLaw3.positive t f,
      hKMS.2.2.1, hKMS.2.2.2.1, hKMS.2.2.2.2.1, hKMS.2.2.2.2.2.1,
      hKMS.2.2.2.2.2.2.1, hKMS.2.2.2.2.2.2.2.1, hKMS.2.2.2.2.2.2.2.2,
      quantumDiagDirichletEnergy_two_mul_refreshSource_ge
        swapSource3 swapLaw3 α_ref hr0 hr1 hDB t A⟩
  · intro D α_lazy_q α_ref_q hl0 hl1 hr0 hr1 N_ε B_M K k hk T hT s q hq hs hn_s
      checked hchk hN A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
    have hSwap := sharedRationalRefreshSwap3_evenPowerDirichlet_synthesis (R := Unit)
      α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hk T hT s q hq hs hn_s checked hchk hN
      A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
    exact ⟨hSwap.1, hSwap.2.2.2.1.2.2.2.2, hSwap.2.2.2.2.2.1, hSwap.2.2.2.2.2.2.2⟩

/-! ## Part 3: Flagship Eleven-Pillar Twenty-One-Wave Grand Synthesis (`registered_scan_eleven_pillar_quantum_kms_grand_synthesis`) -/

/-- Flagship eleven-pillar twenty-one-wave grand synthesis uniting:
- **Pillar I (G1 Algebraic & Integer Phase-Lattice Characterization)**:
  `GeneralChannelEndpoint` and `general_cp_unique_pure_iff`,
- **Pillar II (Closed-Form `K`-Scaling & Four-Regime Parameter-Eliminated G2 Endpoints)**:
  `grandDAG_precision_to_gate_and_bit_cost_master_synthesis` and all four canonical regime
  parameter-eliminated G2 endpoints (`uniformCoalescingSource`, `swapSource3`,
  `swapRefreshSource3`, `lazyRefreshSource swapSource3`),
- **Pillar III (`d`-Fold Convex-Mixture Seed-Extension Complexity Ledger & `d = 1 / d = 2` Unification)**:
  `grandDAG_twoWay_mixture_and_convex_schedule_master_synthesis`,
- **Pillar IV (Shared-Register Rational Lazy-Refresh Compilation & Sharpened Reversible Poincaré Spectral Bridge)**:
  `sharedRationalLazyRefresh_master_synthesis` and `sharedRationalLazyRefreshSwap3_master_synthesis`,
- **Pillar V (Shared-Register Rational Two-Way Convex Mixture Variance Reduction, Additive Poincaré & Compiled Step-Kraus Coherence Approximation)**:
  `sharedRationalTwoWayMixtureAndCesaro_master_synthesis` and
  `sharedRationalTwoWaySwapCoalescing3_synthesis`,
- **Pillar VI (Compiled Diagonal/Off-Diagonal Coherence Decoupling & Logarithmic Precision Budget)**:
  `sharedRationalDiagonalCoherenceDecoupling_master_synthesis` and
  `sharedRationalRefreshSwap3_coherence_decoupling_synthesis`,
- **Pillar VII (General Two-Way Convex Mixture Variance Reduction, Additive Poincaré & Frobenius Coherence Convexity)**:
  `general_twoWay_convex_poincare_and_coherence_synthesis`,
- **Pillar VIII (General Multi-Step Classical Cesàro Observable Time-Average, Ergodic Telescoping, Quantum Diagonal Intertwining & Cesàro Variance Contraction)**:
  `general_multiStep_cesaro_variance_and_intertwining_synthesis`,
- **Pillar IX (Cesàro Horizon Sample Count, Two-Sided Per-Slot Bit-Width Sandwich, Compiled Cesàro Observable Tracking & Reversible Rayleigh Quotient Calculus)**:
  `grandDAG_cesaro_horizon_and_total_bit_budget_master_synthesis`,
  `sharedRationalCesaroObservableAndVariance_master_synthesis`,
  `sharedRationalRefreshSwap3_cesaroObservable_synthesis`, and
  `general_reversible_rayleigh_quotient_and_spectral_gap_synthesis`,
- **Pillar X (Cumulative Cesàro Ensemble Execution Envelopes, Subtrajectory `Finset.range` Sum Bounds, Shared-Register Rayleigh Quotients, Compiled Cesàro Inner-Product Tracking & Reversible Even-Power Positivity)**:
  `grandDAG_cesaro_cumulative_gate_and_host_envelope_master_synthesis`,
  `sharedRationalRayleighQuotientAndSpectral_master_synthesis`,
  `sharedRationalRefreshSwap3_rayleigh_synthesis`, and
  `general_reversible_even_power_positivity_and_dirichlet_synthesis`,
- **Pillar XI (Multi-Sample Cesàro Ledger Semiring Algebra, Four-Regime Cumulative Cesàro Chain, Shared-Register Rational Even-Power Positivity, Compiled Cesàro Dirichlet Energy Tracking & Stationary Quantum KMS Diagonal Inner Products)**:
  `grandDAG_multiSample_cesaro_bit_and_gate_master_synthesis`,
  `grandDAG_four_canonical_regimes_cesaroCumulative_chain`,
  `sharedRationalEvenPowerAndIteratedDirichlet_master_synthesis`,
  `sharedRationalRefreshSwap3_evenPowerDirichlet_synthesis`, and
  `general_quantum_kms_inner_product_and_detailed_balance_synthesis`. -/
theorem registered_scan_eleven_pillar_quantum_kms_grand_synthesis :
    -- Pillar I: G1 Algebraic & Integer Phase-Lattice Characterization
    (GeneralChannelEndpoint ∧
      ∀ (n : ℕ) (S : CouplingSource (Fin n)) (π : StationaryLaw S)
        (_hi : Irreducible S) (o : Fin n),
        (CompletelyPositive (weightedMap S π) ∧
          ∀ A, IsPureDensityOperator A → weightedLift S π A = A → A = sourceTarget π) ↔
          (reshuffled S).PosSemidef ∧ phaseLattice S o = ⊤) ∧
    -- Pillar II: Closed-form K-scaling and 4-regime parameter-eliminated endpoints
    (((∀ (m N_ε r_step den B_c K : ℕ),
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
               ((weightedLift S_lazy π_lazy)^[t]) (offDiagPart A))))) ∧
    -- Pillar III: d-fold convex-mixture seed-extension complexity ledger & d = 1 / d = 2 definitional unification
    ((∀ (p d r_step N_ε B_c B_M K : ℕ),
        iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K =
          registeredScanLogCountPrecision p r_step N_ε B_c B_M K + d ∧
        iteratedConvexMixtureCountPrecision p (d + 1) r_step N_ε B_c B_M K =
          iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K + 1 ∧
        iteratedConvexMixtureAngleBits p d r_step N_ε B_c K ≤
          iteratedConvexMixtureAngleBits p (d + 1) r_step N_ε B_c K ∧
        iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K + 3 ≤
          iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M (K + 1) ∧
        iteratedConvexMixtureAngleBits p d r_step N_ε B_c K + 1 ≤
          iteratedConvexMixtureAngleBits p d r_step N_ε B_c (K + 1)) ∧
      (∀ {n κ : ℕ} {S : CouplingSource (Fin n)}
        (m B R J p d₁ d₂ : ℕ)
        (G₁ : GrandRepresentation S κ)
        (lookup₁ : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
        (D₁ : GrandNumericalFields n κ)
        (C_init C_loop r_step N_ε B_c B_M K₁ K₂ : ℕ),
        d₁ ≤ d₂ →
        K₁ ≤ K₂ →
        R + J = p + 1 →
        (iteratedConvexMixturePrimitiveEnvelope m B R J p d₁ G₁ lookup₁ D₁
            C_init C_loop r_step N_ε B_c B_M K₁).Le
          (iteratedConvexMixtureUniversalEnvelope m B R J p d₂
            C_init C_loop r_step N_ε B_c B_M K₂) ∧
        (iteratedConvexMixturePrimitiveEnvelope m B R J p d₁ G₁ lookup₁ D₁
            C_init C_loop r_step N_ε B_c B_M K₁).Le
          (iteratedConvexMixtureBivariateEnvelope m B R J p d₂
            C_init C_loop r_step N_ε B_c B_M K₂)) ∧
      (∀ (C_init C_loop B N_ε K : ℕ),
        iteratedConvexMixturePolyEnvelope 2 B 1 0 0 1 C_init C_loop 1 N_ε 2 4 K =
          canonicalSwapRefresh3PolyEnvelope C_init C_loop B N_ε K ∧
        iteratedConvexMixtureBivariateEnvelope 2 B 1 0 0 1 C_init C_loop 1 N_ε 2 4 K =
          canonicalSwapRefresh3BivariateEnvelope C_init C_loop B N_ε K ∧
        iteratedConvexMixturePolyEnvelope 2 B 1 0 0 2 C_init C_loop 1 N_ε 2 4 K =
          canonicalLazyRefresh3PolyEnvelope C_init C_loop B N_ε K ∧
        iteratedConvexMixtureBivariateEnvelope 2 B 1 0 0 2 C_init C_loop 1 N_ε 2 4 K =
          canonicalLazyRefresh3BivariateEnvelope C_init C_loop B N_ε K ∧
        canonicalLazyRefresh3CountPrecision N_ε K =
          canonicalSwapRefresh3CountPrecision N_ε K + 1)) ∧
    -- Pillar IV: Shared-register rational lazy-refresh compilation & sharpened reversible Poincaré spectral bridge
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
    -- Pillar V: Shared-register rational two-way convex mixture variance reduction, additive Poincaré & compiled step-Kraus coherence approximation
    (∀ {n D : ℕ} (S₀ S₁ : CouplingSource (Fin n))
      (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
      (_hCP₀ : CompletelyPositive (weightedMap S₀ π₀))
      (_hCP₁ : CompletelyPositive (weightedMap S₁ π₁))
      (C₀ C₁ : Fin n → Fin n → Fin n → Fin n → ℚ)
      (P₀ P₁ : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
      (_hC₀ : ∀ a b x y, (C₀ a b x y : ℝ) = S₀.coupling a b x y)
      (_hC₁ : ∀ a b x y, (C₁ a b x y : ℝ) = S₁.coupling a b x y)
      (_hP₀ : ∀ a x, (P₀ a x : ℝ) = S₀.kernel a x)
      (_hP₁ : ∀ a x, (P₁ a x : ℝ) = S₁.kernel a x)
      (_hπ : ∀ x, (π_q x : ℝ) = π₀.prob x)
      (_hDB₀_q : IsRationalDetailedBalanced P₀ π_q)
      (_hDB₁_q : IsRationalDetailedBalanced P₁ π_q)
      (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
      {N_ε B_c B_M K k : ℕ}
      (_hk : trajectoryCompilationPrecision (quantitativeMixingSteps N_ε B_c (K + 1)) B_M K ≤ k)
      (T : RoundedTargets n)
      (hT : compileTargets n (twoWayRationalCoupling C₀ C₁ α_q)
        (twoWayRationalKernel P₀ P₁ α_q) k = some T)
      (s q : ℕ) (_hq : sharedFullBankSelectorBits n T.registerBits k ≤ q)
      (_hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
      (_hn_s : n ≤ 2 ^ s)
      (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
      (_hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
      {γ C_dom : ℝ} (_hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1)
      (_hstep₁ : ∀ x y : Fin n, x ≠ y → SourcePair.survival S₁ 1 x y ≤ 1 - γ)
      (_hN : (1 : ℝ) ≤ (N_ε : ℝ) * ((α_q : ℝ) * γ))
      (_hC0 : 0 ≤ C_dom) (_hCB : C_dom ≤ (2 : ℝ) ^ B_c)
      (_hmass : ∀ x : Fin n, 1 ≤ C_dom * π₀.prob x)
      (A : Operator n) (_hA : A.PosSemidef) (_htr : Matrix.trace A = 1)
      (Enc : Operator n →ₗ[ℂ] Operator D)
      (_hEnc : ∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
      (Φ_step : Operator D →ₗ[ℂ] Operator D)
      (_hcontract : ∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
      (δ_step : ℝ)
      (_hlocal : ∀ m : ℕ,
        Matrix.traceNorm
            (Φ_step
                (Enc (((weightedLift (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1)
                  (twoWayLaw S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob))^[m]) A)) -
              Enc (((weightedLift (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1)
                (twoWayLaw S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob))^[m + 1]) A)) / 2 ≤
          δ_step)
      (_hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))),
      let S_α := twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1
      let π_α := twoWayLaw S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob
      let r := T.registerBits
      let hn_r : n ≤ 2 ^ r :=
        (compileTargets_endpoint n (twoWayRationalCoupling C₀ C₁ α_q)
          (twoWayRationalKernel P₀ P₁ α_q) k T hT).2.2.2.2.1
      let t := quantitativeMixingSteps N_ε B_c (K + 1)
      let K_comp := compiledStepKraus S_α π_α hn_r checked
      let K_ideal := idealStepKraus S_α π_α (twoWayRationalKernel P₀ P₁ α_q) T
      S_α.DetailedBalanced π₀.prob ∧
      CompletelyPositive (weightedMap S_α π_α) ∧
      Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π₀)) / 2 ≤ (1 / 2 : ℝ) ^ K ∧
      (∀ f : Fin n → ℝ,
        (1 - (α_q : ℝ)) * stationaryVariance π₀.prob (kernelAct S₀ f) +
            (α_q : ℝ) * stationaryVariance π₀.prob (kernelAct S₁ f) -
            stationaryVariance π₀.prob (kernelAct S_α f) =
          (α_q : ℝ) * (1 - (α_q : ℝ)) *
            ∑ x : Fin n, π₀.prob x * (kernelAct S₀ f x - kernelAct S₁ f x) ^ 2) ∧
      (∀ (B : Operator n) (x y : Fin n),
        ‖diagPart (stepKrausChannel K_comp B) x y -
            ((((1 - (α_q : ℝ)) : ℝ) : ℂ) * (diagPart (weightedLift S₀ π₀ B) x y) +
              ((α_q : ℝ) : ℂ) * (diagPart (weightedLift S₁ π₁ B) x y))‖ ≤
          ‖(stepKrausChannel K_comp B) x y - (weightedLift S_α π_α B) x y‖ ∧
        ‖offDiagPart (stepKrausChannel K_comp B) x y -
            ((((1 - (α_q : ℝ)) : ℝ) : ℂ) * (offDiagPart (weightedLift S₀ π₀ B) x y) +
              ((α_q : ℝ) : ℂ) * (offDiagPart (weightedLift S₁ π₁ B) x y))‖ ≤
          ‖(stepKrausChannel K_comp B) x y - (weightedLift S_α π_α B) x y‖) ∧
      (∀ B : Operator n,
        diagPart (compiledCesaroChannel K_ideal t (offDiagPart B)) = 0 ∧
        diagPart (compiledCesaroChannel K_ideal t B) =
          diagPart (compiledCesaroChannel K_ideal t (diagPart B)))) ∧
    -- Pillar VI: Compiled diagonal/off-diagonal coherence decoupling & logarithmic precision budget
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
    -- Pillar VII: General two-way convex mixture variance reduction, additive Poincaré & Frobenius coherence convexity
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
    -- Pillar VIII: General multi-step classical Cesàro observable time-average, ergodic telescoping, quantum diagonal intertwining & Cesàro variance contraction
    (∀ {n : ℕ} (S : CouplingSource (Fin n)) (π₀ : StationaryLaw S)
      (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
      (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) (t : ℕ) (f : Fin n → ℝ),
      (stationaryExpectation π₀.prob (cesaroKernelAct S t f) =
         stationaryExpectation π₀.prob f ∧
       ∀ x : Fin n,
         cesaroKernelAct S t f x - kernelAct S (cesaroKernelAct S t f) x =
           (t + 1 : ℝ)⁻¹ * (f x - iterKernelAct S (t + 1) f x)) ∧
      ((∀ a : Fin n,
          cesaroLift S π₀ t (Matrix.diagonal (fun y => (π₀.prob y : ℂ) * (f y : ℂ))) a a =
            ((π₀.prob a * cesaroKernelAct S t f a : ℝ) : ℂ)) ∧
       diagPart (cesaroLift S π₀ t (Matrix.diagonal (fun y => (π₀.prob y : ℂ) * (f y : ℂ)))) =
         Matrix.diagonal (fun a => ((π₀.prob a * cesaroKernelAct S t f a : ℝ) : ℂ))) ∧
      ((∀ {s : ℕ}, s ≤ t →
          stationaryVariance π₀.prob (iterKernelAct S t f) ≤
            stationaryVariance π₀.prob (iterKernelAct S s f)) ∧
       stationaryVariance π₀.prob (cesaroKernelAct S t f) ≤
         (t + 1 : ℝ)⁻¹ *
           ∑ s ∈ Finset.range (t + 1), stationaryVariance π₀.prob (iterKernelAct S s f) ∧
       stationaryVariance π₀.prob (cesaroKernelAct S t f) ≤
         stationaryVariance π₀.prob f) ∧
      (stationaryVariance π₀.prob
          (cesaroKernelAct (refreshSource S π₀ α_ref hr0 hr1) t f) ≤
         ((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α_ref) ^ (2 * s)) *
           stationaryVariance π₀.prob f ∧
       stationaryVariance π₀.prob
          (cesaroKernelAct (lazyRefreshSource S π₀ α_lazy α_ref hl0 hl1 hr0 hr1) t f) ≤
         ((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α_ref) ^ (2 * s)) *
           stationaryVariance π₀.prob f)) ∧
    -- Pillar IX: Cesàro horizon sample count, two-sided per-slot bit-width sandwich, compiled Cesàro observable tracking & reversible Rayleigh quotient calculus
    (((∀ (r_step N_ε B_c K : ℕ),
        iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K =
          r_step * N_ε * (B_c + 2 * (K + 1)) + 1 ∧
        iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c (K + 1) =
          iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K + 2 * r_step * N_ε ∧
        0 < iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K) ∧
      (∀ (p d r_step N_ε B_c B_M K : ℕ),
        iteratedConvexMixtureTotalBitWidth p d r_step N_ε B_c B_M K + 1 ≤
          iteratedConvexMixtureTotalBitWidth p (d + 1) r_step N_ε B_c B_M K ∧
        iteratedConvexMixtureTotalBitWidth p (d + 1) r_step N_ε B_c B_M K ≤
          iteratedConvexMixtureTotalBitWidth p d r_step N_ε B_c B_M K + 2 ∧
        iteratedConvexMixtureTotalBitWidth p d r_step N_ε B_c B_M K + 4 ≤
          iteratedConvexMixtureTotalBitWidth p d r_step N_ε B_c B_M (K + 1)) ∧
      (∀ (N_ε K : ℕ),
        iteratedConvexMixtureTotalBitWidth 0 1 1 N_ε 2 4 K =
          canonicalSwapRefresh3TotalBitWidth N_ε K ∧
        iteratedConvexMixtureTotalBitWidth 0 2 1 N_ε 2 4 K =
          canonicalLazyRefresh3TotalBitWidth N_ε K ∧
        canonicalSwapRefresh3TotalBitWidth N_ε K + 1 ≤
          canonicalLazyRefresh3TotalBitWidth N_ε K ∧
        canonicalLazyRefresh3TotalBitWidth N_ε K ≤
          canonicalSwapRefresh3TotalBitWidth N_ε K + 2) ∧
      (∀ {n κ : ℕ} {S : CouplingSource (Fin n)}
        (m B R J p d : ℕ)
        (G : GrandRepresentation S κ)
        (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
        (D : GrandNumericalFields n κ)
        (C_init C_loop r_step N_ε B_c B_M K s : ℕ),
        R + J = p + 1 →
        s ≤ iteratedConvexMixtureMixingSteps r_step N_ε B_c K →
        (iteratedConvexMixtureSubtrajectoryPrimitiveEnvelope m B R J p d G lookup D
            C_init C_loop r_step N_ε B_c B_M K s).Le
          (iteratedConvexMixturePrimitiveEnvelope m B R J p d G lookup D
            C_init C_loop r_step N_ε B_c B_M K) ∧
        (iteratedConvexMixtureSubtrajectoryPrimitiveEnvelope m B R J p d G lookup D
            C_init C_loop r_step N_ε B_c B_M K s).Le
          (iteratedConvexMixtureBivariateEnvelope m B R J p d
            C_init C_loop r_step N_ε B_c B_M K))) ∧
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
       let P_lr := lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q
       let r := T.registerBits
       let hn_r : n ≤ 2 ^ r :=
         (compileTargets_endpoint n (lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q)
           P_lr k T hT).2.2.2.2.1
       let t := quantitativeMixingSteps N_ε B_c (K + 1)
       let K_comp := compiledStepKraus S_lr π_lr hn_r checked
       let K_ideal := idealStepKraus S_lr π_lr P_lr T
       Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤ (1 / 2 : ℝ) ^ K ∧
       (∀ f : Fin n → ℝ,
         stationaryExpectation π.prob (cesaroKernelAct S_lr t f) =
           ∑ x : Fin n, (π_q x : ℝ) * f x ∧
         stationaryVariance π.prob (cesaroKernelAct S_lr t f) ≤
           ((t + 1 : ℝ)⁻¹ * ∑ m ∈ Finset.range (t + 1), (1 - (α_ref_q : ℝ)) ^ (2 * m)) *
             stationaryVariance π.prob f ∧
         diagPart
             (compiledCesaroChannel K_ideal t
               (Matrix.diagonal (fun y => (π.prob y : ℂ) * (f y : ℂ)))) =
           Matrix.diagonal (fun a => ((π.prob a * cesaroKernelAct S_lr t f a : ℝ) : ℂ))) ∧
       (∀ (δ_t : ℝ),
         δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
         ∀ (f : Fin n → ℝ) (x y : Fin n),
           (∀ m ∈ Finset.range (t + 1),
             ‖(((stepKrausChannel K_comp)^[m])
                 (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ))) -
               ((weightedLift S_lr π_lr)^[m])
                 (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x y‖ ≤ δ_t) →
           ‖(diagPart
               (compiledCesaroChannel K_comp t
                 (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ))))) x y -
             (Matrix.diagonal
               (fun a => ((π.prob a * cesaroKernelAct S_lr t f a : ℝ) : ℂ))) x y‖ ≤
             (1 / 2 : ℝ) ^ (K + 1))) ∧
     (∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
       (γ : ℝ) (t : ℕ) (f g : Fin n → ℝ),
       (stationaryVariance π.prob f =
          stationaryInner π.prob
            (fun x => f x - stationaryExpectation π.prob f)
            (fun x => f x - stationaryExpectation π.prob f) ∧
        stationaryVariance π.prob f =
          stationaryInner π.prob f f - (stationaryExpectation π.prob f) ^ 2) ∧
       (S.DetailedBalanced π.prob →
         stationaryInner π.prob f (kernelAct S g) = stationaryInner π.prob (kernelAct S f) g ∧
         stationaryInner π.prob f (iterKernelAct S t g) =
           stationaryInner π.prob (iterKernelAct S t f) g ∧
         stationaryInner π.prob (iterKernelAct S t f) (iterKernelAct S t f) =
           stationaryInner π.prob f (iterKernelAct S (2 * t) f) ∧
         stationaryInner π.prob f (cesaroKernelAct S t g) =
           stationaryInner π.prob (cesaroKernelAct S t f) g ∧
         dirichletBilinear S π.prob f g =
           stationaryInner π.prob f g - stationaryInner π.prob f (kernelAct S g)) ∧
       (dirichletBilinear S π.prob f f = dirichletForm S π.prob f ∧
        dirichletForm S π.prob f =
          stationaryInner π.prob f f - stationaryInner π.prob f (kernelAct S f) ∧
        dirichletForm S π.prob f =
          stationaryInner π.prob f (fun x => f x - kernelAct S f x) ∧
        (γ * stationaryVariance π.prob f ≤ dirichletForm S π.prob f ↔
          stationaryInner π.prob f (kernelAct S f) - (stationaryExpectation π.prob f) ^ 2 ≤
            (1 - γ) * stationaryVariance π.prob f))) ∧
     (∀ (γ : ℝ) (t : ℕ) (f g : Fin 3 → ℝ),
       swapSource3.DetailedBalanced swapLaw3.prob ∧
       stationaryInner swapLaw3.prob f (kernelAct swapSource3 g) =
         stationaryInner swapLaw3.prob (kernelAct swapSource3 f) g ∧
       stationaryInner swapLaw3.prob f (iterKernelAct swapSource3 t g) =
         stationaryInner swapLaw3.prob (iterKernelAct swapSource3 t f) g ∧
       stationaryInner swapLaw3.prob (iterKernelAct swapSource3 t f) (iterKernelAct swapSource3 t f) =
         stationaryInner swapLaw3.prob f (iterKernelAct swapSource3 (2 * t) f) ∧
       stationaryInner swapLaw3.prob f (cesaroKernelAct swapSource3 t g) =
         stationaryInner swapLaw3.prob (cesaroKernelAct swapSource3 t f) g ∧
       dirichletBilinear swapSource3 swapLaw3.prob f g =
         stationaryInner swapLaw3.prob f g -
           stationaryInner swapLaw3.prob f (kernelAct swapSource3 g) ∧
       (γ * stationaryVariance swapLaw3.prob f ≤ dirichletForm swapSource3 swapLaw3.prob f ↔
         stationaryInner swapLaw3.prob f (kernelAct swapSource3 f) -
             (stationaryExpectation swapLaw3.prob f) ^ 2 ≤
           (1 - γ) * stationaryVariance swapLaw3.prob f)) ∧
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
       let P_lr := lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q
       let t := quantitativeMixingSteps N_ε 2 (K + 1)
       let K_ideal := idealStepKraus S_lr π_lr P_lr T
       (∀ (m : ℕ) (x y : Fin 3),
         SourcePair.survival S_lr m x y ≤ if x = y then 0 else (1 - (α_ref_q : ℝ)) ^ m) ∧
       Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget swapLaw3)) / 2 ≤ (1 / 2 : ℝ) ^ K ∧
       (∀ f : Fin 3 → ℝ,
         stationaryVariance swapLaw3.prob (cesaroKernelAct S_lr t f) ≤
           ((t + 1 : ℝ)⁻¹ * ∑ m ∈ Finset.range (t + 1), (1 - (α_ref_q : ℝ)) ^ (2 * m)) *
             stationaryVariance swapLaw3.prob f ∧
         diagPart
             (compiledCesaroChannel K_ideal t
               (Matrix.diagonal (fun y => (swapLaw3.prob y : ℂ) * (f y : ℂ)))) =
           Matrix.diagonal (fun a => ((swapLaw3.prob a * cesaroKernelAct S_lr t f a : ℝ) : ℂ))))) ∧
    -- Pillar X: Cumulative Cesàro ensemble execution envelopes, subtrajectory Finset.range sum bounds, shared-register Rayleigh quotients, compiled Cesàro inner-product tracking & reversible even-power positivity
    (((∀ {n κ : ℕ} {S : CouplingSource (Fin n)}
        (m B R J p d : ℕ)
        (G : GrandRepresentation S κ)
        (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
        (D : GrandNumericalFields n κ)
        (C_init C_loop r_step N_ε B_c B_M K : ℕ),
        R + J = p + 1 →
        (iteratedConvexMixturePrimitiveEnvelope m B R J p d G lookup D
            C_init C_loop r_step N_ε B_c B_M K).Le
          (iteratedConvexMixtureCesaroCumulativePrimitiveEnvelope m B R J p d G lookup D
            C_init C_loop r_step N_ε B_c B_M K) ∧
        (iteratedConvexMixtureCesaroCumulativePrimitiveEnvelope m B R J p d G lookup D
            C_init C_loop r_step N_ε B_c B_M K).Le
          (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope m B R J p d
            C_init C_loop r_step N_ε B_c B_M K)) ∧
      (∀ {n κ : ℕ} {S : CouplingSource (Fin n)}
        (m B R J p d : ℕ)
        (G : GrandRepresentation S κ)
        (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
        (D : GrandNumericalFields n κ)
        (C_init C_loop r_step N_ε B_c B_M K : ℕ),
        R + J = p + 1 →
        (finsetSumExecutionLedger
          (Finset.range (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K))
          (fun s => iteratedConvexMixtureSubtrajectoryPrimitiveEnvelope m B R J p d G lookup D
            C_init C_loop r_step N_ε B_c B_M K s)).Le
          (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope m B R J p d
            C_init C_loop r_step N_ε B_c B_M K)) ∧
      (∀ (C_init₁ C_init₂ C_loop₁ C_loop₂ B₁ B₂ N₁ N₂ K₁ K₂ : ℕ),
        C_init₁ ≤ C_init₂ →
        C_loop₁ ≤ C_loop₂ →
        B₁ ≤ B₂ →
        N₁ ≤ N₂ →
        K₁ ≤ K₂ →
        iteratedConvexMixtureCesaroCumulativeBivariateEnvelope 2 B₁ 1 0 0 1 C_init₁ C_loop₁ 1 N₁ 2 4 K₁ =
          canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope C_init₁ C_loop₁ B₁ N₁ K₁ ∧
        iteratedConvexMixtureCesaroCumulativeBivariateEnvelope 2 B₂ 1 0 0 2 C_init₂ C_loop₂ 1 N₂ 2 4 K₂ =
          canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope C_init₂ C_loop₂ B₂ N₂ K₂ ∧
        (canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope C_init₁ C_loop₁ B₁ N₁ K₁).Le
          (canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope C_init₂ C_loop₂ B₂ N₂ K₂))) ∧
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
       let P_lr := lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q
       let r := T.registerBits
       let hn_r : n ≤ 2 ^ r :=
         (compileTargets_endpoint n (lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q)
           P_lr k T hT).2.2.2.2.1
       let t := quantitativeMixingSteps N_ε B_c (K + 1)
       let K_comp := compiledStepKraus S_lr π_lr hn_r checked
       let K_ideal := idealStepKraus S_lr π_lr P_lr T
       Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤ (1 / 2 : ℝ) ^ K ∧
       (∀ f g : Fin n → ℝ,
         stationaryInner π.prob f (kernelAct S_lr g) =
           stationaryInner π.prob (kernelAct S_lr f) g ∧
         stationaryInner π.prob f (iterKernelAct S_lr t g) =
           stationaryInner π.prob (iterKernelAct S_lr t f) g ∧
         stationaryInner π.prob (iterKernelAct S_lr t f) (iterKernelAct S_lr t f) =
           stationaryInner π.prob f (iterKernelAct S_lr (2 * t) f) ∧
         stationaryInner π.prob f (cesaroKernelAct S_lr t g) =
           stationaryInner π.prob (cesaroKernelAct S_lr t f) g ∧
         dirichletBilinear S_lr π.prob f g =
           stationaryInner π.prob f g - stationaryInner π.prob f (kernelAct S_lr g) ∧
         stationaryInner π.prob f (kernelAct S_lr f) - (stationaryExpectation π.prob f) ^ 2 ≤
           (1 - (α_ref_q : ℝ)) * stationaryVariance π.prob f ∧
         (∑ x : Fin n,
             (f x : ℂ) *
               (compiledCesaroChannel K_ideal t
                 (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x) =
           ((stationaryInner π.prob f (cesaroKernelAct S_lr t g) : ℝ) : ℂ)) ∧
       (∀ (δ_t : ℝ),
         δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
         ∀ f g : Fin n → ℝ,
           (∀ x : Fin n, ∀ m ∈ Finset.range (t + 1),
             ‖(((stepKrausChannel K_comp)^[m])
                 (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ))) -
               ((weightedLift S_lr π_lr)^[m])
                 (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x‖ ≤ δ_t) →
           ‖(∑ x : Fin n,
               (f x : ℂ) *
                 (compiledCesaroChannel K_comp t
                   (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x) -
             ((stationaryInner π.prob f (cesaroKernelAct S_lr t g) : ℝ) : ℂ)‖ ≤
             (∑ x : Fin n, |f x|) * (1 / 2 : ℝ) ^ (K + 1))) ∧
     (∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
       (_hDB : S.DetailedBalanced π.prob)
       (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
       (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
       {s t : ℕ} (_hst : s ≤ t) (f : Fin n → ℝ),
       0 ≤ stationaryInner π.prob f (iterKernelAct S (2 * t) f) ∧
       (stationaryExpectation π.prob f) ^ 2 ≤
         stationaryInner π.prob f (iterKernelAct S (2 * t) f) ∧
       stationaryInner π.prob f (iterKernelAct S (2 * t) f) ≤ stationaryInner π.prob f f ∧
       stationaryInner π.prob f (iterKernelAct S (2 * t) f) ≤
         stationaryInner π.prob f (iterKernelAct S (2 * s) f) ∧
       stationaryVariance π.prob (iterKernelAct S t f) =
         stationaryInner π.prob f (iterKernelAct S (2 * t) f) -
           (stationaryExpectation π.prob f) ^ 2 ∧
       iterDirichletEnergy S π.prob (2 * t) f =
         stationaryVariance π.prob f - stationaryVariance π.prob (iterKernelAct S t f) ∧
       0 ≤ iterDirichletEnergy S π.prob (2 * t) f ∧
       iterDirichletEnergy S π.prob (2 * t) f ≤ stationaryVariance π.prob f ∧
       iterDirichletEnergy S π.prob (2 * s) f ≤ iterDirichletEnergy S π.prob (2 * t) f ∧
       (1 - (1 - α_ref) ^ (2 * t)) * stationaryVariance π.prob f ≤
         iterDirichletEnergy
           (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1) π.prob (2 * t) f ∧
       cesaroDirichletEnergy S π.prob t f =
         (t + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (t + 1), iterDirichletEnergy S π.prob k f) ∧
     (∀ (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
       (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
       {s t : ℕ} (_hst : s ≤ t) (f : Fin 3 → ℝ),
       0 ≤ stationaryInner swapLaw3.prob f (iterKernelAct swapSource3 (2 * t) f) ∧
       (stationaryExpectation swapLaw3.prob f) ^ 2 ≤
         stationaryInner swapLaw3.prob f (iterKernelAct swapSource3 (2 * t) f) ∧
       stationaryInner swapLaw3.prob f (iterKernelAct swapSource3 (2 * t) f) ≤
         stationaryInner swapLaw3.prob f f ∧
       stationaryInner swapLaw3.prob f (iterKernelAct swapSource3 (2 * t) f) ≤
         stationaryInner swapLaw3.prob f (iterKernelAct swapSource3 (2 * s) f) ∧
       iterDirichletEnergy swapSource3 swapLaw3.prob (2 * t) f =
         stationaryVariance swapLaw3.prob f -
           stationaryVariance swapLaw3.prob (iterKernelAct swapSource3 t f) ∧
       0 ≤ iterDirichletEnergy swapSource3 swapLaw3.prob (2 * t) f ∧
       iterDirichletEnergy swapSource3 swapLaw3.prob (2 * s) f ≤
         iterDirichletEnergy swapSource3 swapLaw3.prob (2 * t) f ∧
       (1 - (1 - α_ref) ^ (2 * t)) * stationaryVariance swapLaw3.prob f ≤
         iterDirichletEnergy
           (lazyRefreshSource swapSource3 swapLaw3 α_lazy α_ref hl0 hl1 hr0 hr1)
           swapLaw3.prob (2 * t) f ∧
       cesaroDirichletEnergy swapSource3 swapLaw3.prob t f =
         (t + 1 : ℝ)⁻¹ *
           ∑ k ∈ Finset.range (t + 1), iterDirichletEnergy swapSource3 swapLaw3.prob k f) ∧
     (∀ (m B R J p d C_init₁ C_init₂ C_loop₁ C_loop₂ B₁ B₂ N₁ N₂ K₁ K₂ r_step N_ε B_c B_M K : ℕ),
       C_init₁ ≤ C_init₂ →
       C_loop₁ ≤ C_loop₂ →
       B₁ ≤ B₂ →
       N₁ ≤ N₂ →
       K₁ ≤ K₂ →
       let S_Ces := iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K
       let sub := fun s => iteratedConvexMixtureSubtrajectoryBivariateEnvelope m B R J p d
         C_init₁ C_loop₁ r_step N_ε B_c B_M K s
       let cum := iteratedConvexMixtureCesaroCumulativeBivariateEnvelope m B R J p d
         C_init₁ C_loop₁ r_step N_ε B_c B_M K
       iteratedConvexMixtureCesaroCumulativeBivariateEnvelope 2 B₁ 1 0 0 1 C_init₁ C_loop₁ 1 N₁ 2 4 K₁ =
         canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope C_init₁ C_loop₁ B₁ N₁ K₁ ∧
       iteratedConvexMixtureCesaroCumulativeBivariateEnvelope 2 B₂ 1 0 0 2 C_init₂ C_loop₂ 1 N₂ 2 4 K₂ =
         canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope C_init₂ C_loop₂ B₂ N₂ K₂ ∧
       (canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope C_init₁ C_loop₁ B₁ N₁ K₁).Le
         (canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope C_init₂ C_loop₂ B₂ N₂ K₂) ∧
       ((∑ s ∈ Finset.range S_Ces, (sub s).wordGates) ≤ cum.wordGates ∧
        (∑ s ∈ Finset.range S_Ces, (sub s).transcriptControllerSteps) ≤ cum.transcriptControllerSteps ∧
        (∑ s ∈ Finset.range S_Ces, (sub s).transcriptTM0Steps) ≤ cum.transcriptTM0Steps ∧
        (∑ s ∈ Finset.range S_Ces, (sub s).quantumGates) ≤ cum.quantumGates ∧
        (∑ s ∈ Finset.range S_Ces, (sub s).quantumMeasurements) ≤ cum.quantumMeasurements)) ∧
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
       let P_lr := lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q
       let t := quantitativeMixingSteps N_ε 2 (K + 1)
       let K_ideal := idealStepKraus S_lr π_lr P_lr T
       (∀ (m : ℕ) (x y : Fin 3),
         SourcePair.survival S_lr m x y ≤ if x = y then 0 else (1 - (α_ref_q : ℝ)) ^ m) ∧
       Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget swapLaw3)) / 2 ≤ (1 / 2 : ℝ) ^ K ∧
       (∀ f g : Fin 3 → ℝ,
         stationaryInner swapLaw3.prob f (kernelAct S_lr f) -
             (stationaryExpectation swapLaw3.prob f) ^ 2 ≤
           (1 - (α_ref_q : ℝ)) * stationaryVariance swapLaw3.prob f ∧
         (∑ x : Fin 3,
             (f x : ℂ) *
               (compiledCesaroChannel K_ideal t
                 (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ)))) x x) =
           ((stationaryInner swapLaw3.prob f (cesaroKernelAct S_lr t g) : ℝ) : ℂ)))) ∧
    -- Pillar XI: Multi-sample Cesàro ledger semiring laws, four-regime cumulative Cesàro chain, shared-register even-power positivity, compiled Cesàro Dirichlet energy tracking & stationary quantum KMS diagonal inner products
    (((∀ (S₁ S₂ j r_step N_ε B_c K : ℕ) (L : TotalExecutionLedger) (f : ℕ → TotalExecutionLedger),
        scaleExecutionLedger (S₁ + S₂) L =
          addExecutionLedger (scaleExecutionLedger S₁ L) (scaleExecutionLedger S₂ L) ∧
        finsetSumExecutionLedger (Finset.range (j + 1)) f =
          addExecutionLedger (finsetSumExecutionLedger (Finset.range j) f) (f j) ∧
        scaleExecutionLedger (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c (K + 1)) L =
          addExecutionLedger
            (scaleExecutionLedger (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K) L)
            (scaleExecutionLedger (2 * r_step * N_ε) L)) ∧
      (∀ {n κ m : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S κ)
        (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
        (D : GrandNumericalFields n κ)
        (C_init C_loop K : ℕ),
        0 < m →
        (canonicalCoalescingPrimitiveEnvelope G lookup D C_init C_loop m K).Le
          (canonicalCoalescingCesaroCumulativePrimitiveEnvelope G lookup D C_init C_loop m K) ∧
        (canonicalCoalescingCesaroCumulativePrimitiveEnvelope G lookup D C_init C_loop m K).Le
          (canonicalCoalescingCesaroCumulativeBivariateEnvelope C_init C_loop m K)) ∧
      (∀ {n κ m den : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S κ)
        (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
        (D : GrandNumericalFields n κ)
        (C_init C_loop B N₁ N₂ K : ℕ),
        1 ≤ den →
        N₁ ≤ N₂ →
        (canonicalCoalescingCesaroCumulativePrimitiveEnvelope G lookup D C_init C_loop m K).Le
          (rationalRefreshHorizonCesaroCumulativePrimitiveEnvelope m m m 0 G lookup D
            C_init C_loop (m - 1) 1 den m (2 * m) K) ∧
        (canonicalCoalescingCesaroCumulativeBivariateEnvelope C_init C_loop m K).Le
          (rationalRefreshHorizonCesaroCumulativeBivariateEnvelope m m m 0
            C_init C_loop (m - 1) 1 den m (2 * m) K) ∧
        (canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope C_init C_loop B N₁ K).Le
          (canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope C_init C_loop B N₂ K))) ∧
     ((∀ (n m L : ℕ)
        (e : GrandDAGWord.Wires m 0 0
          (synthPreimageBlock m 0 0 (identityWeightedSlots n 1).lookup).nodes
          (GrandDAGScan.block (synthImageBlock (identityGrandRep n) m 0)
            (synthPreimageBlock m 0 0 (identityWeightedSlots n 1).lookup)).nodes ↪ Fin L),
        (universalSingletonWord (identityGrandRep n) (identityWeightedSlots n 1) e).length ≤
          cardinalitySingletonGatePoly m) ∧
      (∀ {n κ m den : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S κ)
        (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
        (D : GrandNumericalFields n κ),
        1 ≤ den →
        ∀ (C_init C_loop K : ℕ),
          canonicalCoalescingCesaroSampleCount m K ≤
            rationalRefreshHorizonCesaroSampleCount 1 den m K ∧
          (canonicalCoalescingCesaroCumulativePrimitiveEnvelope G lookup D C_init C_loop m K).Le
            (rationalRefreshHorizonCesaroCumulativePrimitiveEnvelope m m m 0 G lookup D
              C_init C_loop (m - 1) 1 den m (2 * m) K) ∧
          (canonicalCoalescingCesaroCumulativeBivariateEnvelope C_init C_loop m K).Le
            (rationalRefreshHorizonCesaroCumulativeBivariateEnvelope m m m 0
              C_init C_loop (m - 1) 1 den m (2 * m) K)) ∧
      (∀ {C_init₁ C_init₂ C_loop₁ C_loop₂ B₁ B₂ N₁ N₂ K₁ K₂ : ℕ},
        C_init₁ ≤ C_init₂ →
        C_loop₁ ≤ C_loop₂ →
        B₁ ≤ B₂ →
        N₁ ≤ N₂ →
        K₁ ≤ K₂ →
        (canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope C_init₁ C_loop₁ B₁ N₁ K₁).Le
          (canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope C_init₂ C_loop₂ B₂ N₂ K₂))) ∧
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
       let P_lr := lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q
       let r := T.registerBits
       let hn_r : n ≤ 2 ^ r :=
         (compileTargets_endpoint n (lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q)
           P_lr k T hT).2.2.2.2.1
       let t := quantitativeMixingSteps N_ε B_c (K + 1)
       let K_comp := compiledStepKraus S_lr π_lr hn_r checked
       let K_ideal := idealStepKraus S_lr π_lr P_lr T
       Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤ (1 / 2 : ℝ) ^ K ∧
       (∀ f : Fin n → ℝ,
         0 ≤ stationaryInner π.prob f (iterKernelAct S_lr (2 * t) f) ∧
         stationaryVariance π.prob (iterKernelAct S_lr t f) =
           stationaryInner π.prob f (iterKernelAct S_lr (2 * t) f) -
             (stationaryExpectation π.prob f) ^ 2 ∧
         (stationaryExpectation π.prob f) ^ 2 ≤
           stationaryInner π.prob f (iterKernelAct S_lr (2 * t) f) ∧
         stationaryInner π.prob f (iterKernelAct S_lr (2 * t) f) ≤
           stationaryInner π.prob f f ∧
         iterDirichletEnergy S_lr π.prob (2 * t) f =
           stationaryVariance π.prob f - stationaryVariance π.prob (iterKernelAct S_lr t f) ∧
         0 ≤ iterDirichletEnergy S_lr π.prob (2 * t) f ∧
         iterDirichletEnergy S_lr π.prob (2 * t) f ≤ stationaryVariance π.prob f ∧
         (∀ {m : ℕ}, m ≤ t →
           iterDirichletEnergy S_lr π.prob (2 * m) f ≤
             iterDirichletEnergy S_lr π.prob (2 * t) f) ∧
         (1 - (1 - (α_ref_q : ℝ)) ^ (2 * t)) * stationaryVariance π.prob f ≤
           iterDirichletEnergy S_lr π.prob (2 * t) f ∧
         cesaroDirichletEnergy S_lr (fun x => (π_q x : ℝ)) t f =
           (t + 1 : ℝ)⁻¹ *
             ∑ m ∈ Finset.range (t + 1), iterDirichletEnergy S_lr (fun x => (π_q x : ℝ)) m f) ∧
       (∀ g : Fin n → ℝ,
         diagPart
             (compiledCesaroChannel K_ideal t
               (Matrix.diagonal (fun y => (π.prob y : ℂ) * (g y : ℂ)))) =
           Matrix.diagonal (fun a => ((π.prob a * cesaroKernelAct S_lr t g a : ℝ) : ℂ)) ∧
         ((stationaryInner π.prob g g : ℝ) : ℂ) -
             (∑ x : Fin n,
               (g x : ℂ) *
                 (compiledCesaroChannel K_ideal t
                   (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x) =
           ((cesaroDirichletEnergy S_lr π.prob t g : ℝ) : ℂ)) ∧
       (∀ (δ_t : ℝ),
         δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
         ∀ g : Fin n → ℝ,
           (∀ x : Fin n, ∀ m ∈ Finset.range (t + 1),
             ‖(((stepKrausChannel K_comp)^[m])
                 (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ))) -
               ((weightedLift S_lr π_lr)^[m])
                 (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x‖ ≤ δ_t) →
           ‖(((stationaryInner π.prob g g : ℝ) : ℂ) -
               (∑ x : Fin n,
                 (g x : ℂ) *
                   (compiledCesaroChannel K_comp t
                     (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x)) -
             ((cesaroDirichletEnergy S_lr π.prob t g : ℝ) : ℂ)‖ ≤
             (∑ x : Fin n, |g x|) * (1 / 2 : ℝ) ^ (K + 1))) ∧
     (∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
       (_hDB : S.DetailedBalanced π.prob)
       (α_ref : ℝ) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
       {s t : ℕ} (_hst : s ≤ t) (A B : Matrix (Fin n) (Fin n) ℂ),
       realDiag π.prob (((weightedLift S π)^[t]) A) =
         iterKernelAct S t (realDiag π.prob A) ∧
       realDiag π.prob (cesaroLift S π t A) =
         cesaroKernelAct S t (realDiag π.prob A) ∧
       kmsDiagInner π.prob A (weightedLift S π B) =
         kmsDiagInner π.prob (weightedLift S π A) B ∧
       kmsDiagInner π.prob A (((weightedLift S π)^[t]) B) =
         kmsDiagInner π.prob (((weightedLift S π)^[t]) A) B ∧
       kmsDiagInner π.prob A (cesaroLift S π t B) =
         kmsDiagInner π.prob (cesaroLift S π t A) B ∧
       0 ≤ kmsDiagInner π.prob A (((weightedLift S π)^[2 * t]) A) ∧
       quantumDiagDirichletEnergy S π.prob (2 * t) A =
         stationaryVariance π.prob (realDiag π.prob A) -
           stationaryVariance π.prob (realDiag π.prob (((weightedLift S π)^[t]) A)) ∧
       0 ≤ quantumDiagDirichletEnergy S π.prob (2 * t) A ∧
       quantumDiagDirichletEnergy S π.prob (2 * s) A ≤
         quantumDiagDirichletEnergy S π.prob (2 * t) A ∧
       (1 - (1 - α_ref) ^ (2 * t)) * stationaryVariance π.prob (realDiag π.prob A) ≤
         quantumDiagDirichletEnergy (refreshSource S π α_ref hr0 hr1) π.prob (2 * t) A ∧
       kmsDiagInner π.prob (offDiagPart A) B = 0 ∧
       quantumDiagDirichletEnergy S π.prob t (offDiagPart A) = 0) ∧
     (∀ (α_ref : ℝ) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
       {s t : ℕ} (_hst : s ≤ t) (f g : Fin 3 → ℝ) (A B : Matrix (Fin 3) (Fin 3) ℂ),
       kmsDiagInner swapLaw3.prob
           (diagObservable swapLaw3.prob f) (diagObservable swapLaw3.prob g) =
         stationaryInner swapLaw3.prob f g ∧
       quantumDiagDirichletEnergy swapSource3 swapLaw3.prob t
           (diagObservable swapLaw3.prob f) =
         iterDirichletEnergy swapSource3 swapLaw3.prob t f ∧
       kmsDiagInner swapLaw3.prob A (weightedLift swapSource3 swapLaw3 B) =
         kmsDiagInner swapLaw3.prob (weightedLift swapSource3 swapLaw3 A) B ∧
       kmsDiagInner swapLaw3.prob A (((weightedLift swapSource3 swapLaw3)^[t]) B) =
         kmsDiagInner swapLaw3.prob (((weightedLift swapSource3 swapLaw3)^[t]) A) B ∧
       kmsDiagInner swapLaw3.prob A (cesaroLift swapSource3 swapLaw3 t B) =
         kmsDiagInner swapLaw3.prob (cesaroLift swapSource3 swapLaw3 t A) B ∧
       0 ≤ kmsDiagInner swapLaw3.prob A (((weightedLift swapSource3 swapLaw3)^[2 * t]) A) ∧
       quantumDiagDirichletEnergy swapSource3 swapLaw3.prob (2 * t) A =
         stationaryVariance swapLaw3.prob (realDiag swapLaw3.prob A) -
           stationaryVariance swapLaw3.prob
             (realDiag swapLaw3.prob (((weightedLift swapSource3 swapLaw3)^[t]) A)) ∧
       0 ≤ quantumDiagDirichletEnergy swapSource3 swapLaw3.prob (2 * t) A ∧
       quantumDiagDirichletEnergy swapSource3 swapLaw3.prob (2 * s) A ≤
         quantumDiagDirichletEnergy swapSource3 swapLaw3.prob (2 * t) A ∧
       (1 - (1 - α_ref) ^ (2 * t)) * stationaryVariance swapLaw3.prob (realDiag swapLaw3.prob A) ≤
         quantumDiagDirichletEnergy
           (refreshSource swapSource3 swapLaw3 α_ref hr0 hr1) swapLaw3.prob (2 * t) A) ∧
     (∀ {D : ℕ} (α_lazy_q α_ref_q : ℚ)
       (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
       (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
       {N_ε B_M K k : ℕ}
       (_hk : trajectoryCompilationPrecision (quantitativeMixingSteps N_ε 2 (K + 1)) B_M K ≤ k)
       (T : RoundedTargets 3)
       (hT : compileTargets 3 (lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q)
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
       let P_lr := lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q
       let r := T.registerBits
       let hn_r : 3 ≤ 2 ^ r :=
         (compileTargets_endpoint 3 (lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q)
           P_lr k T hT).2.2.2.2.1
       let t := quantitativeMixingSteps N_ε 2 (K + 1)
       let K_comp := compiledStepKraus S_lr π_lr hn_r checked
       let K_ideal := idealStepKraus S_lr π_lr P_lr T
       (∀ (m : ℕ) (x y : Fin 3),
         SourcePair.survival S_lr m x y ≤ if x = y then 0 else (1 - (α_ref_q : ℝ)) ^ m) ∧
       Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget swapLaw3)) / 2 ≤ (1 / 2 : ℝ) ^ K ∧
       (∀ g : Fin 3 → ℝ,
         diagPart
             (compiledCesaroChannel K_ideal t
               (Matrix.diagonal (fun y => (swapLaw3.prob y : ℂ) * (g y : ℂ)))) =
           Matrix.diagonal (fun a => ((swapLaw3.prob a * cesaroKernelAct S_lr t g a : ℝ) : ℂ)) ∧
         ((stationaryInner swapLaw3.prob g g : ℝ) : ℂ) -
             (∑ x : Fin 3,
               (g x : ℂ) *
                 (compiledCesaroChannel K_ideal t
                   (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ)))) x x) =
           ((cesaroDirichletEnergy S_lr swapLaw3.prob t g : ℝ) : ℂ)) ∧
       (∀ (δ_t : ℝ),
         δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
         ∀ g : Fin 3 → ℝ,
           (∀ x : Fin 3, ∀ m ∈ Finset.range (t + 1),
             ‖(((stepKrausChannel K_comp)^[m])
                 (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ))) -
               ((weightedLift S_lr π_lr)^[m])
                 (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ)))) x x‖ ≤ δ_t) →
           ‖(((stationaryInner swapLaw3.prob g g : ℝ) : ℂ) -
               (∑ x : Fin 3,
                 (g x : ℂ) *
                   (compiledCesaroChannel K_comp t
                     (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ)))) x x)) -
             ((cesaroDirichletEnergy S_lr swapLaw3.prob t g : ℝ) : ℂ)‖ ≤
             (∑ x : Fin 3, |g x|) * (1 / 2 : ℝ) ^ (K + 1)))) := by
  exact
    ⟨registered_scan_complete_twenty_wave_ten_pillar_grand_synthesis.1,
     registered_scan_complete_twenty_wave_ten_pillar_grand_synthesis.2.1,
     registered_scan_complete_twenty_wave_ten_pillar_grand_synthesis.2.2.1,
     registered_scan_complete_twenty_wave_ten_pillar_grand_synthesis.2.2.2.1,
     registered_scan_complete_twenty_wave_ten_pillar_grand_synthesis.2.2.2.2.1,
     registered_scan_complete_twenty_wave_ten_pillar_grand_synthesis.2.2.2.2.2.1,
     registered_scan_complete_twenty_wave_ten_pillar_grand_synthesis.2.2.2.2.2.2.1,
     registered_scan_complete_twenty_wave_ten_pillar_grand_synthesis.2.2.2.2.2.2.2.1,
     registered_scan_complete_twenty_wave_ten_pillar_grand_synthesis.2.2.2.2.2.2.2.2.1,
     registered_scan_complete_twenty_wave_ten_pillar_grand_synthesis.2.2.2.2.2.2.2.2.2,
     ⟨fourRegime_cesaroSemiring_and_sharedRational_evenPower_endpoint.1,
      fourRegime_cesaroSemiring_and_sharedRational_evenPower_endpoint.2.1,
      fourRegime_cesaroSemiring_and_sharedRational_evenPower_endpoint.2.2,
      quantumKMS_diagDirichlet_and_swapLazyRefresh3_endpoint.1,
      quantumKMS_diagDirichlet_and_swapLazyRefresh3_endpoint.2.1,
      quantumKMS_diagDirichlet_and_swapLazyRefresh3_endpoint.2.2⟩⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
  (fourRegime_cesaroSemiring_and_sharedRational_evenPower_endpoint
   quantumKMS_diagDirichlet_and_swapLazyRefresh3_endpoint
   registered_scan_eleven_pillar_quantum_kms_grand_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
  (fourRegime_cesaroSemiring_and_sharedRational_evenPower_endpoint
   quantumKMS_diagDirichlet_and_swapLazyRefresh3_endpoint
   registered_scan_eleven_pillar_quantum_kms_grand_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
