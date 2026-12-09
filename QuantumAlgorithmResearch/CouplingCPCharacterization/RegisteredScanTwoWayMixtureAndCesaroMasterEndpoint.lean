import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPrecisionSubstitutedGrandSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralMultiStepDirichletAndCesaroVarianceBridge
import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalTwoWayMixtureAndCesaroBridge
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGTwoWayMixtureAndConvexScheduleLedger
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# Registered-Scan Two-Way Convex Mixture and Cesàro Variance Master Endpoint

This module unifies the `d`-fold binary convex-mixture seed-extension complexity ledger
(`GrandDAGTwoWayMixtureAndConvexScheduleLedger`), the classical/quantum multi-step Cesàro
observable time-average and variance contraction theory
(`GeneralMultiStepDirichletAndCesaroVarianceBridge`), the shared-register rational two-way
convex mixture compilation and coherence approximation bridge
(`SharedRationalTwoWayMixtureAndCesaroBridge`), and the seven-pillar precision-substituted
registered-scan synthesis (`RegisteredScanPrecisionSubstitutedGrandSynthesis`):

1. **Part 1 — `d`-Fold Convex-Mixture Seed-Extension & Multi-Step Cesàro Variance Endpoint
   (`dFoldConvexMixture_and_cesaro_variance_endpoint`)**:
   Combines `grandDAG_twoWay_mixture_and_convex_schedule_master_synthesis` (`k(d) = k(0) + d`,
   `k(d + 1) = k(d) + 1`, `(d, K)`-monotonicity, and exact `d = 1` / `d = 2` definitional
   unification with `canonicalSwapRefresh3*` and `canonicalLazyRefresh3*`), the 6-level actual-to-
   bivariate execution ledger hierarchy `iteratedConvexMixture_six_level_ledger_hierarchy`, and
   `general_multiStep_cesaro_variance_and_intertwining_synthesis` (classical `cesaroKernelAct`
   expectation preservation, von Neumann ergodic telescoping, quantum–classical diagonal
   observable intertwining `cesaroLift_diagonal_classical_observable`, and unconditional /
   geometric Cesàro variance contraction).
2. **Part 2 — Unified Canonical 3-State Swap-Refresh (`d = 1`) and Lazy-Refresh (`d = 2`)
   Cesàro Master Endpoint (`swapAndLazyRefresh3_unified_cesaro_master_endpoint`)**:
   For `Fin 3` with rational parameters and host bit-width `B`, unifies the `d = 1`
   (`swapRefreshSource3_coherence_and_parameterEliminated_endpoint`) and `d = 2`
   (`lazyRefreshSwap3_parameterEliminated_master_endpoint`) execution regimes, the `+ 1`
   count-precision shift `canonicalLazyRefresh3CountPrecision_eq_swapRefresh3_add_one` and all
   10 `iteratedConvexMixture_d1_eq_canonicalSwapRefresh3*` /
   `iteratedConvexMixture_d2_eq_canonicalLazyRefresh3*` definitional identities, and the
   specialized Cesàro variance contraction and diagonal observable intertwining laws on `swapSource3`
   and `swapLaw3`.
3. **Part 3 — Flagship Eight-Pillar Two-Way Convex Mixture & Cesàro Master Synthesis
   (`registered_scan_twoWay_mixture_and_cesaro_eight_pillar_master_endpoint`)**:
   Packages G1 algebraic/phase-lattice characterization, closed-form `K`-scaling and 4-regime
   parameter-eliminated G2 endpoints, `d`-fold convex-mixture seed-extension ledgers, shared
   rational lazy-refresh compilation, shared rational two-way convex mixture compilation,
   compiled diagonal/off-diagonal coherence decoupling, general two-way convex mixture Poincaré &
   coherence convexity, and general multi-step Cesàro observable intertwining & variance
   contraction into a single theorem.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

set_option autoImplicit false
set_option maxHeartbeats 2000000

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
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSpectralContractionAndVarianceBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralCesaroMixingAndProjectorSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleSpectralAndLazyRefreshBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumCoherenceDecayAndSpectralProjector
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralConvexMixturePoincareAndErgodicSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralMultiStepDirichletAndCesaroVarianceBridge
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

/-! ## Part 1: `d`-Fold Convex-Mixture Seed-Extension & Multi-Step Cesàro Variance Endpoint (`dFoldConvexMixture_and_cesaro_variance_endpoint`) -/

/-- Endpoint combining:
1. `grandDAG_twoWay_mixture_and_convex_schedule_master_synthesis`: exact additive count-precision
   shift `k(d) = k(0) + d` and `k(d + 1) = k(d) + 1`, cross-depth (`d₁ ≤ d₂`) and cross-precision
   (`K₁ ≤ K₂`) 5-level envelope domination, and exact `d = 1` (`SwapRefresh3`) / `d = 2`
   (`LazyRefresh3`) definitional unification,
2. `iteratedConvexMixture_six_level_ledger_hierarchy`: the 6-level actual-to-bivariate execution
   ledger hierarchy for `d`-fold seed extensions (`R ↦ R + d`, `p ↦ p + d`), and
3. `general_multiStep_cesaro_variance_and_intertwining_synthesis`: classical `cesaroKernelAct`
   expectation preservation, von Neumann ergodic telescoping, quantum–classical diagonal observable
   intertwining `cesaroLift_diagonal_classical_observable`, and unconditional / geometric Cesàro
   variance contraction. -/
theorem dFoldConvexMixture_and_cesaro_variance_endpoint :
    -- (1) d-fold convex-mixture marginal bit-width shift, cross-(d, K) domination & d = 1 / d = 2 unification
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
    -- (2) d-fold convex-mixture 5-level envelope chain
    (∀ {n κ : ℕ} {S : CouplingSource (Fin n)}
      (m B R J p d : ℕ)
      (G : GrandRepresentation S κ)
      (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
      (D : GrandNumericalFields n κ)
      (C_init C_loop r_step N_ε B_c B_M K : ℕ),
      R + J = p + 1 →
      let prim := iteratedConvexMixturePrimitiveEnvelope m B R J p d G lookup D
        C_init C_loop r_step N_ε B_c B_M K
      let univ := iteratedConvexMixtureUniversalEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K
      let poly := iteratedConvexMixturePolyEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K
      let asymp := iteratedConvexMixtureAsymptoticEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K
      let bivar := iteratedConvexMixtureBivariateEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K
      prim.Le univ ∧ univ.Le poly ∧ poly.Le asymp ∧ asymp.Le bivar ∧ prim.Le bivar) ∧
    -- (3) Multi-step classical Cesàro time-average, ergodic telescoping, quantum diagonal intertwining & Cesàro variance contraction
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
           stationaryVariance π₀.prob f)) := by
  refine ⟨grandDAG_twoWay_mixture_and_convex_schedule_master_synthesis, ?_, ?_⟩
  · intro n κ S m B R J p d G lookup D C_init C_loop r_step N_ε B_c B_M K hcap
    have h := iteratedConvexMixture_envelope_five_level_chain
      m B R J p d G lookup D C_init C_loop r_step N_ε B_c B_M K hcap
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩
  · intro n S π₀ α_lazy α_ref hl0 hl1 hr0 hr1 t f
    exact general_multiStep_cesaro_variance_and_intertwining_synthesis
      S π₀ α_lazy α_ref hl0 hl1 hr0 hr1 t f

/-! ## Part 2: Unified Canonical 3-State Swap-Refresh (`d = 1`) and Lazy-Refresh (`d = 2`) Cesàro Master Endpoint (`swapAndLazyRefresh3_unified_cesaro_master_endpoint`) -/

/-- Unified canonical `Fin 3` master endpoint combining:
1. The `d = 1` (`swapRefreshSource3_coherence_and_parameterEliminated_endpoint`) and `d = 2`
   (`lazyRefreshSwap3_parameterEliminated_master_endpoint`) parameter-eliminated execution regimes,
2. The exact `+ 1` count-precision shift `canonicalLazyRefresh3CountPrecision_eq_swapRefresh3_add_one`
   and all 10 `iteratedConvexMixture_d1_eq_canonicalSwapRefresh3*` /
   `iteratedConvexMixture_d2_eq_canonicalLazyRefresh3*` definitional identities on the base 1-seed
   swap tuple `(m = 2, R = 1, J = 0, p = 0, r_step = 1, B_c = 2, B_M = 4)`, and
3. The specialized Cesàro variance contraction bounds
   (`stationaryVariance_cesaroKernelAct_refreshSource_le`,
   `stationaryVariance_cesaroKernelAct_lazyRefreshSource_le`) and quantum–classical diagonal
   observable intertwining (`cesaroLift_diagonal_classical_observable`,
   `diagPart_cesaroLift_diagonal_classical_observable`) for `swapSource3` and `swapLaw3`. -/
theorem swapAndLazyRefresh3_unified_cesaro_master_endpoint :
    -- (1) Exact d = 1 (SwapRefresh3) and d = 2 (LazyRefresh3) definitional unification across all 10 schedule/scale/envelope functions
    (∀ {n κ : ℕ} {S : CouplingSource (Fin n)}
      (G : GrandRepresentation S κ)
      (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
      (D : GrandNumericalFields n κ)
      (C_init C_loop B N_ε K : ℕ),
      (iteratedConvexMixtureMixingSteps 1 N_ε 2 K = canonicalSwapRefresh3MixingSteps N_ε K ∧
       iteratedConvexMixtureCountPrecision 0 1 1 N_ε 2 4 K = canonicalSwapRefresh3CountPrecision N_ε K ∧
       iteratedConvexMixtureAngleBits 0 1 1 N_ε 2 K = canonicalSwapRefresh3AngleBits N_ε K ∧
       iteratedConvexMixtureLogHostScale 2 B 1 0 0 1 1 N_ε 2 4 K = canonicalSwapRefresh3LogHostScale B N_ε K ∧
       iteratedConvexMixtureBivariateScale 2 B 1 0 0 1 1 N_ε 2 4 K = canonicalSwapRefresh3BivariateScale B N_ε K ∧
       iteratedConvexMixturePrimitiveEnvelope 2 B 1 0 0 1 G lookup D C_init C_loop 1 N_ε 2 4 K =
         canonicalSwapRefresh3PrimitiveEnvelope G lookup D C_init C_loop B N_ε K ∧
       iteratedConvexMixtureUniversalEnvelope 2 B 1 0 0 1 C_init C_loop 1 N_ε 2 4 K =
         canonicalSwapRefresh3UniversalEnvelope C_init C_loop B N_ε K ∧
       iteratedConvexMixturePolyEnvelope 2 B 1 0 0 1 C_init C_loop 1 N_ε 2 4 K =
         canonicalSwapRefresh3PolyEnvelope C_init C_loop B N_ε K ∧
       iteratedConvexMixtureAsymptoticEnvelope 2 B 1 0 0 1 C_init C_loop 1 N_ε 2 4 K =
         canonicalSwapRefresh3AsymptoticEnvelope C_init C_loop B N_ε K ∧
       iteratedConvexMixtureBivariateEnvelope 2 B 1 0 0 1 C_init C_loop 1 N_ε 2 4 K =
         canonicalSwapRefresh3BivariateEnvelope C_init C_loop B N_ε K) ∧
      (iteratedConvexMixtureMixingSteps 1 N_ε 2 K = canonicalLazyRefresh3MixingSteps N_ε K ∧
       iteratedConvexMixtureCountPrecision 0 2 1 N_ε 2 4 K = canonicalLazyRefresh3CountPrecision N_ε K ∧
       iteratedConvexMixtureAngleBits 0 2 1 N_ε 2 K = canonicalLazyRefresh3AngleBits N_ε K ∧
       iteratedConvexMixtureLogHostScale 2 B 1 0 0 2 1 N_ε 2 4 K = canonicalLazyRefresh3LogHostScale B N_ε K ∧
       iteratedConvexMixtureBivariateScale 2 B 1 0 0 2 1 N_ε 2 4 K = canonicalLazyRefresh3BivariateScale B N_ε K ∧
       iteratedConvexMixturePrimitiveEnvelope 2 B 1 0 0 2 G lookup D C_init C_loop 1 N_ε 2 4 K =
         canonicalLazyRefresh3PrimitiveEnvelope G lookup D C_init C_loop B N_ε K ∧
       iteratedConvexMixtureUniversalEnvelope 2 B 1 0 0 2 C_init C_loop 1 N_ε 2 4 K =
         canonicalLazyRefresh3UniversalEnvelope C_init C_loop B N_ε K ∧
       iteratedConvexMixturePolyEnvelope 2 B 1 0 0 2 C_init C_loop 1 N_ε 2 4 K =
         canonicalLazyRefresh3PolyEnvelope C_init C_loop B N_ε K ∧
       iteratedConvexMixtureAsymptoticEnvelope 2 B 1 0 0 2 C_init C_loop 1 N_ε 2 4 K =
         canonicalLazyRefresh3AsymptoticEnvelope C_init C_loop B N_ε K ∧
       iteratedConvexMixtureBivariateEnvelope 2 B 1 0 0 2 C_init C_loop 1 N_ε 2 4 K =
         canonicalLazyRefresh3BivariateEnvelope C_init C_loop B N_ε K) ∧
      canonicalLazyRefresh3CountPrecision N_ε K =
        canonicalSwapRefresh3CountPrecision N_ε K + 1) ∧
    -- (2) Parameter-eliminated d = 1 (SwapRefresh3) and d = 2 (LazyRefresh3) execution & Cesàro endpoints
    ((∃ (q_init : ℕ) (_M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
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
        (C_init C_loop K t : ℕ) (f : Fin 3 → ℝ) (A : Operator 3),
        let S_ref := refreshSource swapSource3 swapLaw3 (α_ref_q : ℝ) hr0 hr1
        let π_ref := refreshLaw swapSource3 swapLaw3 (α_ref_q : ℝ) hr0 hr1
        let S_lr := lazyRefreshSource swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
        let π_lr := lazyRefreshLaw swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
        let S_lazy := lazySource swapSource3 (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0)
        let π_lazy := lazyLaw swapSource3 (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) swapLaw3
        ((canonicalSwapRefresh3UniversalEnvelope C_init C_loop B den_ref K).Le
          (canonicalLazyRefresh3UniversalEnvelope C_init C_loop B den_ref K) ∧
         (canonicalSwapRefresh3BivariateEnvelope C_init C_loop B den_ref K).Le
          (canonicalLazyRefresh3BivariateEnvelope C_init C_loop B den_ref K)) ∧
        (((weightedLift S_lr π_lr)^[t]) (offDiagPart A) =
          (((1 - (α_ref_q : ℝ)) ^ t : ℝ) : ℂ) •
            ((weightedLift S_lazy π_lazy)^[t]) (offDiagPart A)) ∧
        (stationaryVariance swapLaw3.prob (cesaroKernelAct S_ref t f) ≤
          ((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - (α_ref_q : ℝ)) ^ (2 * s)) *
            stationaryVariance swapLaw3.prob f ∧
         stationaryVariance swapLaw3.prob (cesaroKernelAct S_lr t f) ≤
          ((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - (α_ref_q : ℝ)) ^ (2 * s)) *
            stationaryVariance swapLaw3.prob f) ∧
        ((∀ a : Fin 3,
            cesaroLift swapSource3 swapLaw3 t
                (Matrix.diagonal (fun y => (swapLaw3.prob y : ℂ) * (f y : ℂ))) a a =
              ((swapLaw3.prob a * cesaroKernelAct swapSource3 t f a : ℝ) : ℂ) ∧
            cesaroLift S_ref π_ref t
                (Matrix.diagonal (fun y => (swapLaw3.prob y : ℂ) * (f y : ℂ))) a a =
              ((swapLaw3.prob a * cesaroKernelAct S_ref t f a : ℝ) : ℂ) ∧
            cesaroLift S_lr π_lr t
                (Matrix.diagonal (fun y => (swapLaw3.prob y : ℂ) * (f y : ℂ))) a a =
              ((swapLaw3.prob a * cesaroKernelAct S_lr t f a : ℝ) : ℂ)) ∧
         diagPart (cesaroLift S_lr π_lr t
            (Matrix.diagonal (fun y => (swapLaw3.prob y : ℂ) * (f y : ℂ)))) =
           Matrix.diagonal (fun a => ((swapLaw3.prob a * cesaroKernelAct S_lr t f a : ℝ) : ℂ))))) := by
  refine ⟨fun G lookup D C_init C_loop B N_ε K =>
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
       ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
       canonicalLazyRefresh3CountPrecision_eq_swapRefresh3_add_one N_ε K⟩,
    ⟨precisionSubstituted_multiRegime_cross_precision_endpoint.2.2.2.2.1, ?_⟩⟩
  intro α_lazy_q α_ref_q hl0 hl1 hr0 hr1 num_ref den_ref B hnum_ref hle_ref hB_lt
    C_init C_loop K t f A
  have hLR := lazyRefreshSwap3_parameterEliminated_master_endpoint
    α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hnum_ref hle_ref hB_lt C_init C_loop K
  refine ⟨⟨hLR.2.1.1, hLR.2.1.2.2.2⟩,
    (hLR.2.2.2 t A).2.1,
    ⟨stationaryVariance_cesaroKernelAct_refreshSource_le swapSource3 swapLaw3
        (α_ref_q : ℝ) hr0 hr1 t f,
     stationaryVariance_cesaroKernelAct_lazyRefreshSource_le swapSource3 swapLaw3
        (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1 t f⟩,
    ⟨fun a =>
      ⟨cesaroLift_diagonal_classical_observable swapSource3 swapLaw3 t f a,
       cesaroLift_diagonal_classical_observable
         (refreshSource swapSource3 swapLaw3 (α_ref_q : ℝ) hr0 hr1)
         (refreshLaw swapSource3 swapLaw3 (α_ref_q : ℝ) hr0 hr1) t f a,
       cesaroLift_diagonal_classical_observable
         (lazyRefreshSource swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
         (lazyRefreshLaw swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1) t f a⟩,
     diagPart_cesaroLift_diagonal_classical_observable
       (lazyRefreshSource swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
       (lazyRefreshLaw swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1) t f⟩⟩

/-! ## Part 3: Flagship Eight-Pillar Two-Way Convex Mixture & Cesàro Master Synthesis (`registered_scan_twoWay_mixture_and_cesaro_eight_pillar_master_endpoint`) -/

/-- Flagship eight-pillar master synthesis uniting:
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
  `general_multiStep_cesaro_variance_and_intertwining_synthesis`. -/
theorem registered_scan_twoWay_mixture_and_cesaro_eight_pillar_master_endpoint :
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
           stationaryVariance π₀.prob f)) := by
  refine ⟨registered_scan_precision_substituted_seven_pillar_grand_synthesis.1,
    ⟨registered_scan_precision_substituted_seven_pillar_grand_synthesis.2.2.1,
     registered_scan_precision_substituted_seven_pillar_grand_synthesis.2.1⟩,
    grandDAG_twoWay_mixture_and_convex_schedule_master_synthesis,
    registered_scan_complete_multi_regime_and_coherence_master_synthesis.2.2.2.1,
    ?_,
    twoWayMixture_poincare_and_compiled_coherence_endpoint.2,
    twoWayMixture_poincare_and_compiled_coherence_endpoint.1,
    dFoldConvexMixture_and_cesaro_variance_endpoint.2.2⟩
  intro n D S₀ S₁ π₀ π₁ hprob hCP₀ hCP₁ C₀ C₁ P₀ P₁ π_q hC₀ hC₁ hP₀ hP₁ hπ hDB₀_q hDB₁_q
    α_q hα0 hα1 N_ε B_c B_M K k hk T hT s q hq hs hn_s checked hchk
    γ C_dom hγ0 hγ1 hstep₁ hN hC0 hCB hmass A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  have h := sharedRationalTwoWayMixtureAndCesaro_master_synthesis (R := Unit)
    S₀ S₁ π₀ π₁ hprob hCP₀ hCP₁ C₀ C₁ P₀ P₁ π_q hC₀ hC₁ hP₀ hP₁ hπ hDB₀_q hDB₁_q
    α_q hα0 hα1 hk T hT s q hq hs hn_s checked hchk hγ0 hγ1 hstep₁ hN hC0 hCB hmass
    A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  exact ⟨h.1.2.1, h.1.2.2.1, h.2.2.1.2.2.2.2,
    fun f => (h.2.2.2.1 f).2.1,
    h.2.2.2.2.2.1.2,
    fun B => ⟨(h.2.2.2.2.2.2.1 B).2.2.1, (h.2.2.2.2.2.2.1 B).2.2.2⟩⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
  (dFoldConvexMixture_and_cesaro_variance_endpoint
   swapAndLazyRefresh3_unified_cesaro_master_endpoint
   registered_scan_twoWay_mixture_and_cesaro_eight_pillar_master_endpoint)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
  (dFoldConvexMixture_and_cesaro_variance_endpoint
   swapAndLazyRefresh3_unified_cesaro_master_endpoint
   registered_scan_twoWay_mixture_and_cesaro_eight_pillar_master_endpoint)

end QuantumAlgorithmResearch.CouplingCPCharacterization
