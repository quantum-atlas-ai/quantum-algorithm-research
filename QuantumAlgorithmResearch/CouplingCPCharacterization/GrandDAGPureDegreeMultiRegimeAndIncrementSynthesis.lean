import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCesaroMarginalIncrementAndDegreeBridge
set_option backward.isDefEq.respectTransparency false
/-!
# Four-Regime Pure $(S_K, U_{\mathrm{bivar}})$ Monomial Degree Envelopes, Cross-Regime Pure-Degree Dominance, and Additive Marginal Degree Splitting

This module extends the Cesàro marginal increment and pure degree bridge of
`GrandDAGCesaroMarginalIncrementAndDegreeBridge` along five axes:

1. **Part 1 — General Additive & Multiplicative Laws of `cesaroCumulativePureDegreeEnvelope`**:
   - Proves the unit-scale factorization
     `cesaroCumulativePureDegreeEnvelope_eq_scale_one :
       cesaroCumulativePureDegreeEnvelope S U C_init C_loop =
         scaleExecutionLedger S (cesaroCumulativePureDegreeEnvelope 1 U C_init C_loop)`.
   - Proves exact sample-count additivity at fixed bivariate scale `U`:
     `cesaroCumulativePureDegreeEnvelope_add_S` and `cesaroCumulativePureDegreeEnvelope_succ_S`.
   - Proves positive-sample dominance `le_cesaroCumulativePureDegreeEnvelope_of_pos_S` and strict
     gate positivity `pos_cesaroCumulativePureDegreeEnvelope_wordGates`.

2. **Part 2 — Canonical Four-Regime Pure Degree Envelopes, Bivariate-to-Pure-Degree Dominance,
   and Six-Level Cumulative Chains**:
   - Defines `iteratedConvexMixturePureDegreeEnvelope`, `canonicalCoalescingPureDegreeEnvelope`,
     `rationalRefreshHorizonPureDegreeEnvelope`, `canonicalSwapRefresh3PureDegreeEnvelope`, and
     `canonicalLazyRefresh3PureDegreeEnvelope`.
   - Proves that across all five regimes, the cumulative Cesàro bivariate envelope is
     unconditionally dominated componentwise by its pure-degree envelope
     (`*CesaroCumulativeBivariate_le_pureDegreeEnvelope`).
   - Proves the six-level cumulative Cesàro hierarchies (`Primitive ≤ Universal ≤ Poly ≤
     Asymptotic ≤ Bivariate ≤ PureDegree`) for `iteratedConvexMixture`, `canonicalCoalescing`,
     and `rationalRefreshHorizon`.

3. **Part 3 — Cross-Regime Pure-Degree Dominance & Specializations (`d = 0, 1, 2`)**:
   - Proves definitional `rfl` identities identifying `d = 0` with `rationalRefreshHorizon`,
     `d = 1` with `canonicalSwapRefresh3`, and `d = 2` with `canonicalLazyRefresh3`.
   - Proves `(d, K)`-monotonicity of `iteratedConvexMixturePureDegreeEnvelope`, cross-regime
     pure-degree dominance (`canonicalCoalescingPureDegree_le_rationalRefreshHorizon` and
     `canonicalSwapRefresh3PureDegree_le_lazyRefresh3`), and the four-regime pure-degree
     comparison theorem `grandDAG_four_canonical_regimes_pureDegree_chain`.

4. **Part 4 — Marginal Pure-Degree Block Envelopes & $K \mapsto K + 1$ Two-Stage Dominance**:
   - Defines `iteratedConvexMixtureMarginalPureDegreeBlock`,
     `canonicalCoalescingMarginalPureDegreeBlock`,
     `rationalRefreshHorizonMarginalPureDegreeBlock`,
     `canonicalSwapRefresh3MarginalPureDegreeBlock`, and
     `canonicalLazyRefresh3MarginalPureDegreeBlock`.
   - Proves exact $K \mapsto K + 1$ additive decompositions (`*PureDegreeEnvelope_succ_K_eq`),
     reweighted intermediate dominances (`*PureDegreeEnvelope_le_reweighted_succ_K`), and
     marginal block inclusions (`*MarginalPureDegreeBlock_le_succ_K`).

5. **Part 5 — Master Synthesis Theorem
   (`grandDAG_pure_degree_multi_regime_and_increment_master_synthesis`)**:
   - Packages Parts 1–4 into a single self-contained synthesis theorem.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGPureDegreeMultiRegimeAndIncrementSynthesis

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Turing


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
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
open RegisteredScanCanonicalSourceSynthesis RegisteredScanLogarithmicMasterSynthesis
open GrandDAGAsymptoticDegreeSynthesis GrandDAGLogarithmicDegreeDominance
open GrandDAGCanonicalParameterElimination GrandDAGLazyRefreshAndMultiRegimeLedger
open GrandDAGPrecisionToGateAndBitCostBridge GrandDAGTwoWayMixtureAndConvexScheduleLedger
open GrandDAGCesaroHorizonAndTotalBitBudget GrandDAGCesaroCumulativeGateAndHostEnvelope
open GrandDAGMultiSampleCesaroBitAndGateSynthesis
open GrandDAGCesaroMarginalIncrementAndDegreeBridge
open DyadicPattern
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: General Additive & Multiplicative Laws of `cesaroCumulativePureDegreeEnvelope` -/

/-- Unit-sample identity: `cesaroCumulativePureDegreeEnvelope 1 U C_init C_loop` equals
`asymptoticHostScaleEnvelope U C_init C_loop U`. -/
theorem cesaroCumulativePureDegreeEnvelope_one (U C_init C_loop : ℕ) :
    cesaroCumulativePureDegreeEnvelope 1 U C_init C_loop =
      asymptoticHostScaleEnvelope U C_init C_loop U :=
  scaleExecutionLedger_one _

/-- Factorization of `cesaroCumulativePureDegreeEnvelope` as `scaleExecutionLedger S` applied to
the unit-sample pure-degree envelope `cesaroCumulativePureDegreeEnvelope 1 U C_init C_loop`. -/
theorem cesaroCumulativePureDegreeEnvelope_eq_scale_one (S U C_init C_loop : ℕ) :
    cesaroCumulativePureDegreeEnvelope S U C_init C_loop =
      scaleExecutionLedger S (cesaroCumulativePureDegreeEnvelope 1 U C_init C_loop) := by
  rw [cesaroCumulativePureDegreeEnvelope_one]
  rfl

/-- Exact sample-count additivity of `cesaroCumulativePureDegreeEnvelope` at fixed scale `U`. -/
theorem cesaroCumulativePureDegreeEnvelope_add_S (S₁ S₂ U C_init C_loop : ℕ) :
    cesaroCumulativePureDegreeEnvelope (S₁ + S₂) U C_init C_loop =
      addExecutionLedger
        (cesaroCumulativePureDegreeEnvelope S₁ U C_init C_loop)
        (cesaroCumulativePureDegreeEnvelope S₂ U C_init C_loop) :=
  scaleExecutionLedger_add S₁ S₂ (asymptoticHostScaleEnvelope U C_init C_loop U)

/-- Successor sample-count decomposition of `cesaroCumulativePureDegreeEnvelope` at fixed scale `U`. -/
theorem cesaroCumulativePureDegreeEnvelope_succ_S (S U C_init C_loop : ℕ) :
    cesaroCumulativePureDegreeEnvelope (S + 1) U C_init C_loop =
      addExecutionLedger
        (cesaroCumulativePureDegreeEnvelope S U C_init C_loop)
        (cesaroCumulativePureDegreeEnvelope 1 U C_init C_loop) :=
  cesaroCumulativePureDegreeEnvelope_add_S S 1 U C_init C_loop

/-- Whenever `0 < S`, the unit-sample pure-degree envelope is componentwise dominated by
`cesaroCumulativePureDegreeEnvelope S U C_init C_loop`. -/
theorem le_cesaroCumulativePureDegreeEnvelope_of_pos_S
    {S : ℕ} (hS : 0 < S) (U C_init C_loop : ℕ) :
    (cesaroCumulativePureDegreeEnvelope 1 U C_init C_loop).Le
      (cesaroCumulativePureDegreeEnvelope S U C_init C_loop) :=
  scaleExecutionLedger_mono_left hS _

/-- Strict positivity of `wordGates` in `cesaroCumulativePureDegreeEnvelope` whenever `0 < S` and `0 < U`. -/
theorem pos_cesaroCumulativePureDegreeEnvelope_wordGates
    {S U : ℕ} (hS : 0 < S) (hU : 0 < U) (C_init C_loop : ℕ) :
    0 < (cesaroCumulativePureDegreeEnvelope S U C_init C_loop).wordGates := by
  dsimp only [cesaroCumulativePureDegreeEnvelope, scaleExecutionLedger, asymptoticHostScaleEnvelope]
  exact Nat.mul_pos hS (Nat.mul_pos (by decide) (Nat.pow_pos hU))

/-! ## Part 2: Canonical Four-Regime Pure Degree Envelopes & Six-Level Cumulative Chains -/

/-- Pure two-variable $(S_K, U_{\mathrm{bivar}})$ cumulative Cesàro degree envelope for a
`d`-fold convex-mixture seed extension. -/
def iteratedConvexMixturePureDegreeEnvelope
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) : TotalExecutionLedger :=
  cesaroCumulativePureDegreeEnvelope
    (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K)
    (iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M K)
    C_init C_loop

/-- Pure two-variable $(S_K, U_{\mathrm{bivar}})$ cumulative Cesàro degree envelope for the
canonical `(m, K)` unit-horizon coalescing regime. -/
def canonicalCoalescingPureDegreeEnvelope
    (C_init C_loop m K : ℕ) : TotalExecutionLedger :=
  cesaroCumulativePureDegreeEnvelope
    (canonicalCoalescingCesaroSampleCount m K)
    (canonicalCoalescingBivariateScale m K)
    C_init C_loop

/-- Pure two-variable $(S_K, U_{\mathrm{bivar}})$ cumulative Cesàro degree envelope for the
rational refresh-horizon `(den, K)` regime. -/
def rationalRefreshHorizonPureDegreeEnvelope
    (m B R J C_init C_loop p r_step den B_c B_M K : ℕ) : TotalExecutionLedger :=
  cesaroCumulativePureDegreeEnvelope
    (rationalRefreshHorizonCesaroSampleCount r_step den B_c K)
    (rationalRefreshHorizonBivariateScale m B R J p r_step den B_c B_M K)
    C_init C_loop

/-- Pure two-variable $(S_K, U_{\mathrm{bivar}})$ cumulative Cesàro degree envelope for the
canonical 3-state refresh-swap regime (`d = 1, R = 2, p = 1`). -/
def canonicalSwapRefresh3PureDegreeEnvelope
    (C_init C_loop B N_ε K : ℕ) : TotalExecutionLedger :=
  cesaroCumulativePureDegreeEnvelope
    (canonicalSwapRefresh3CesaroSampleCount N_ε K)
    (canonicalSwapRefresh3BivariateScale B N_ε K)
    C_init C_loop

/-- Pure two-variable $(S_K, U_{\mathrm{bivar}})$ cumulative Cesàro degree envelope for the
canonical 3-state lazy-refresh regime (`d = 2, R = 3, p = 2`). -/
def canonicalLazyRefresh3PureDegreeEnvelope
    (C_init C_loop B N_ε K : ℕ) : TotalExecutionLedger :=
  cesaroCumulativePureDegreeEnvelope
    (canonicalLazyRefresh3CesaroSampleCount N_ε K)
    (canonicalLazyRefresh3BivariateScale B N_ε K)
    C_init C_loop

/-- In the canonical `(m, K)` coalescing regime, the mixing horizon `canonicalCoalescingMixingSteps m K`
is bounded above by `canonicalCoalescingBivariateScale m K`. -/
theorem canonicalCoalescingMixingSteps_le_bivariateScale (m K : ℕ) :
    canonicalCoalescingMixingSteps m K ≤ canonicalCoalescingBivariateScale m K :=
  iteratedConvexMixtureMixingSteps_le_bivariateScale m m m 0 (m - 1) 0 1 1 m (2 * m) K

/-- Componentwise domination of `canonicalCoalescingCesaroCumulativeBivariateEnvelope` by
`canonicalCoalescingPureDegreeEnvelope`. -/
theorem canonicalCoalescingCesaroCumulativeBivariate_le_pureDegreeEnvelope
    (C_init C_loop m K : ℕ) :
    (canonicalCoalescingCesaroCumulativeBivariateEnvelope C_init C_loop m K).Le
      (canonicalCoalescingPureDegreeEnvelope C_init C_loop m K) :=
  scaleExecutionLedger_mono_right _
    (asymptoticHostScaleEnvelope_mono le_rfl le_rfl le_rfl
      (canonicalCoalescingMixingSteps_le_bivariateScale m K))

/-- In the rational refresh-horizon regime, `rationalRefreshHorizonMixingSteps r_step den B_c K` is
bounded above by `rationalRefreshHorizonBivariateScale m B R J p r_step den B_c B_M K`. -/
theorem rationalRefreshHorizonMixingSteps_le_bivariateScale
    (m B R J p r_step den B_c B_M K : ℕ) :
    rationalRefreshHorizonMixingSteps r_step den B_c K ≤
      rationalRefreshHorizonBivariateScale m B R J p r_step den B_c B_M K :=
  iteratedConvexMixtureMixingSteps_le_bivariateScale m B R J p 0 r_step den B_c B_M K

/-- Componentwise domination of `rationalRefreshHorizonCesaroCumulativeBivariateEnvelope` by
`rationalRefreshHorizonPureDegreeEnvelope`. -/
theorem rationalRefreshHorizonCesaroCumulativeBivariate_le_pureDegreeEnvelope
    (m B R J C_init C_loop p r_step den B_c B_M K : ℕ) :
    (rationalRefreshHorizonCesaroCumulativeBivariateEnvelope
        m B R J C_init C_loop p r_step den B_c B_M K).Le
      (rationalRefreshHorizonPureDegreeEnvelope
        m B R J C_init C_loop p r_step den B_c B_M K) :=
  scaleExecutionLedger_mono_right _
    (asymptoticHostScaleEnvelope_mono le_rfl le_rfl le_rfl
      (rationalRefreshHorizonMixingSteps_le_bivariateScale m B R J p r_step den B_c B_M K))

/-- In the canonical 3-state refresh-swap regime (`d = 1`), `canonicalSwapRefresh3MixingSteps N_ε K`
is bounded above by `canonicalSwapRefresh3BivariateScale B N_ε K`. -/
theorem canonicalSwapRefresh3MixingSteps_le_bivariateScale (B N_ε K : ℕ) :
    canonicalSwapRefresh3MixingSteps N_ε K ≤ canonicalSwapRefresh3BivariateScale B N_ε K :=
  iteratedConvexMixtureMixingSteps_le_bivariateScale 2 B 1 0 0 1 1 N_ε 2 4 K

/-- Componentwise domination of `canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope` by
`canonicalSwapRefresh3PureDegreeEnvelope`. -/
theorem canonicalSwapRefresh3CesaroCumulativeBivariate_le_pureDegreeEnvelope
    (C_init C_loop B N_ε K : ℕ) :
    (canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope C_init C_loop B N_ε K).Le
      (canonicalSwapRefresh3PureDegreeEnvelope C_init C_loop B N_ε K) :=
  scaleExecutionLedger_mono_right _
    (asymptoticHostScaleEnvelope_mono le_rfl le_rfl le_rfl
      (canonicalSwapRefresh3MixingSteps_le_bivariateScale B N_ε K))

/-- In the canonical 3-state lazy-refresh regime (`d = 2`), `canonicalLazyRefresh3MixingSteps N_ε K`
is bounded above by `canonicalLazyRefresh3BivariateScale B N_ε K`. -/
theorem canonicalLazyRefresh3MixingSteps_le_bivariateScale (B N_ε K : ℕ) :
    canonicalLazyRefresh3MixingSteps N_ε K ≤ canonicalLazyRefresh3BivariateScale B N_ε K :=
  iteratedConvexMixtureMixingSteps_le_bivariateScale 2 B 1 0 0 2 1 N_ε 2 4 K

/-- Componentwise domination of `canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope` by
`canonicalLazyRefresh3PureDegreeEnvelope`. -/
theorem canonicalLazyRefresh3CesaroCumulativeBivariate_le_pureDegreeEnvelope
    (C_init C_loop B N_ε K : ℕ) :
    (canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope C_init C_loop B N_ε K).Le
      (canonicalLazyRefresh3PureDegreeEnvelope C_init C_loop B N_ε K) :=
  scaleExecutionLedger_mono_right _
    (asymptoticHostScaleEnvelope_mono le_rfl le_rfl le_rfl
      (canonicalLazyRefresh3MixingSteps_le_bivariateScale B N_ε K))

/-- Six-level cumulative Cesàro execution hierarchy for a `d`-fold convex-mixture seed extension:
`Primitive ≤ Universal ≤ Poly ≤ Asymptotic ≤ Bivariate ≤ PureDegree`. -/
theorem iteratedConvexMixture_cesaroCumulative_six_level_pureDegree_chain
    {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J p d : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop r_step N_ε B_c B_M K : ℕ)
    (hcap : R + J = p + 1) :
    let prim := iteratedConvexMixtureCesaroCumulativePrimitiveEnvelope
      m B R J p d G lookup D C_init C_loop r_step N_ε B_c B_M K
    let univ := iteratedConvexMixtureCesaroCumulativeUniversalEnvelope
      m B R J p d C_init C_loop r_step N_ε B_c B_M K
    let poly := iteratedConvexMixtureCesaroCumulativePolyEnvelope
      m B R J p d C_init C_loop r_step N_ε B_c B_M K
    let asymp := iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope
      m B R J p d C_init C_loop r_step N_ε B_c B_M K
    let bivar := iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
      m B R J p d C_init C_loop r_step N_ε B_c B_M K
    let pure := iteratedConvexMixturePureDegreeEnvelope
      m B R J p d C_init C_loop r_step N_ε B_c B_M K
    prim.Le univ ∧
    univ.Le poly ∧
    poly.Le asymp ∧
    asymp.Le bivar ∧
    bivar.Le pure ∧
    prim.Le pure := by
  have h5 := iteratedConvexMixture_cesaroCumulative_five_level_chain
    m B R J p d G lookup D C_init C_loop r_step N_ε B_c B_M K hcap
  have hPure := iteratedConvexMixtureCesaroCumulativeBivariate_le_pureDegreeEnvelope
    m B R J p d C_init C_loop r_step N_ε B_c B_M K
  exact ⟨h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, hPure, h5.2.2.2.2.2.2.trans hPure⟩

/-- Six-level cumulative Cesàro execution hierarchy for the canonical `(m, K)` coalescing regime
(`0 < m`): `Primitive ≤ Universal ≤ Poly ≤ Asymptotic ≤ Bivariate ≤ PureDegree`. -/
theorem canonicalCoalescing_cesaroCumulative_six_level_pureDegree_chain
    {n κ m : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (hm : 0 < m) (C_init C_loop K : ℕ) :
    let prim := canonicalCoalescingCesaroCumulativePrimitiveEnvelope G lookup D C_init C_loop m K
    let univ := canonicalCoalescingCesaroCumulativeUniversalEnvelope C_init C_loop m K
    let poly := canonicalCoalescingCesaroCumulativePolyEnvelope C_init C_loop m K
    let asymp := canonicalCoalescingCesaroCumulativeAsymptoticEnvelope C_init C_loop m K
    let bivar := canonicalCoalescingCesaroCumulativeBivariateEnvelope C_init C_loop m K
    let pure := canonicalCoalescingPureDegreeEnvelope C_init C_loop m K
    prim.Le univ ∧
    univ.Le poly ∧
    poly.Le asymp ∧
    asymp.Le bivar ∧
    bivar.Le pure ∧
    prim.Le pure := by
  have h5 := canonicalCoalescing_cesaroCumulative_five_level_chain G lookup D hm C_init C_loop K
  have hPure := canonicalCoalescingCesaroCumulativeBivariate_le_pureDegreeEnvelope
    C_init C_loop m K
  exact ⟨h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, hPure, h5.2.2.2.2.2.2.trans hPure⟩

/-- Six-level cumulative Cesàro execution hierarchy for the rational refresh-horizon regime:
`Primitive ≤ Universal ≤ Poly ≤ Asymptotic ≤ Bivariate ≤ PureDegree`. -/
theorem rationalRefreshHorizon_cesaroCumulative_six_level_pureDegree_chain
    {n κ m B R J p : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop r_step den B_c B_M K : ℕ)
    (hcap : R + J = p + 1) :
    let prim := rationalRefreshHorizonCesaroCumulativePrimitiveEnvelope m B R J G lookup D
      C_init C_loop p r_step den B_c B_M K
    let univ := rationalRefreshHorizonCesaroCumulativeUniversalEnvelope m B R J
      C_init C_loop p r_step den B_c B_M K
    let poly := rationalRefreshHorizonCesaroCumulativePolyEnvelope m B R J
      C_init C_loop p r_step den B_c B_M K
    let asymp := rationalRefreshHorizonCesaroCumulativeAsymptoticEnvelope m B R J
      C_init C_loop p r_step den B_c B_M K
    let bivar := rationalRefreshHorizonCesaroCumulativeBivariateEnvelope m B R J
      C_init C_loop p r_step den B_c B_M K
    let pure := rationalRefreshHorizonPureDegreeEnvelope m B R J
      C_init C_loop p r_step den B_c B_M K
    prim.Le univ ∧
    univ.Le poly ∧
    poly.Le asymp ∧
    asymp.Le bivar ∧
    bivar.Le pure ∧
    prim.Le pure := by
  have h5 := rationalRefreshHorizon_cesaroCumulative_five_level_chain (m := m) (B := B)
    G lookup D C_init C_loop r_step den B_c B_M K hcap
  have hPure := rationalRefreshHorizonCesaroCumulativeBivariate_le_pureDegreeEnvelope
    m B R J C_init C_loop p r_step den B_c B_M K
  exact ⟨h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, hPure, h5.2.2.2.2.2.2.trans hPure⟩

/-! ## Part 3: Cross-Regime Pure-Degree Dominance & Specializations (`d = 0, 1, 2`) -/

/-- Zero-extension (`d = 0`) specialization: `iteratedConvexMixturePureDegreeEnvelope` at `d = 0`
is definitionally equal to `rationalRefreshHorizonPureDegreeEnvelope`. -/
theorem iteratedConvexMixturePureDegreeEnvelope_zero
    (m B R J p C_init C_loop r_step den B_c B_M K : ℕ) :
    iteratedConvexMixturePureDegreeEnvelope m B R J p 0 C_init C_loop r_step den B_c B_M K =
      rationalRefreshHorizonPureDegreeEnvelope m B R J C_init C_loop p r_step den B_c B_M K :=
  rfl

/-- Two-way mixture (`d = 1`) specialization: `iteratedConvexMixturePureDegreeEnvelope` on the
base 3-state 1-seed tuple at `d = 1` is definitionally equal to
`canonicalSwapRefresh3PureDegreeEnvelope`. -/
theorem iteratedConvexMixture_d1_pureDegree_eq_canonicalSwapRefresh3
    (C_init C_loop B N_ε K : ℕ) :
    iteratedConvexMixturePureDegreeEnvelope 2 B 1 0 0 1 C_init C_loop 1 N_ε 2 4 K =
      canonicalSwapRefresh3PureDegreeEnvelope C_init C_loop B N_ε K :=
  rfl

/-- Iterated 3-way mixture (`d = 2`) specialization: `iteratedConvexMixturePureDegreeEnvelope` on
the base 3-state 1-seed tuple at `d = 2` is definitionally equal to
`canonicalLazyRefresh3PureDegreeEnvelope`. -/
theorem iteratedConvexMixture_d2_pureDegree_eq_canonicalLazyRefresh3
    (C_init C_loop B N_ε K : ℕ) :
    iteratedConvexMixturePureDegreeEnvelope 2 B 1 0 0 2 C_init C_loop 1 N_ε 2 4 K =
      canonicalLazyRefresh3PureDegreeEnvelope C_init C_loop B N_ε K :=
  rfl

/-- Extension-depth (`d₁ ≤ d₂`) monotonicity of `iteratedConvexMixturePureDegreeEnvelope`. -/
theorem iteratedConvexMixturePureDegreeEnvelope_mono_d
    {m B R J p d₁ d₂ C_init C_loop r_step N_ε B_c B_M K : ℕ}
    (hd : d₁ ≤ d₂) :
    (iteratedConvexMixturePureDegreeEnvelope
        m B R J p d₁ C_init C_loop r_step N_ε B_c B_M K).Le
      (iteratedConvexMixturePureDegreeEnvelope
        m B R J p d₂ C_init C_loop r_step N_ε B_c B_M K) :=
  cesaroCumulativePureDegreeEnvelope_mono le_rfl
    (iteratedConvexMixtureBivariateScale_mono_d hd) le_rfl le_rfl

/-- Target-precision (`K₁ ≤ K₂`) monotonicity of `iteratedConvexMixturePureDegreeEnvelope`. -/
theorem iteratedConvexMixturePureDegreeEnvelope_mono_K
    {m B R J p d C_init C_loop r_step N_ε B_c B_M K₁ K₂ : ℕ}
    (hK : K₁ ≤ K₂) :
    (iteratedConvexMixturePureDegreeEnvelope
        m B R J p d C_init C_loop r_step N_ε B_c B_M K₁).Le
      (iteratedConvexMixturePureDegreeEnvelope
        m B R J p d C_init C_loop r_step N_ε B_c B_M K₂) :=
  cesaroCumulativePureDegreeEnvelope_mono
    (iteratedConvexMixtureCesaroSampleCount_mono_K hK)
    (iteratedConvexMixtureBivariateScale_mono_K hK) le_rfl le_rfl

/-- Joint `(C_init, C_loop, m, K)`-monotonicity of `canonicalCoalescingPureDegreeEnvelope`. -/
theorem canonicalCoalescingPureDegreeEnvelope_mono
    {C_init₁ C_init₂ C_loop₁ C_loop₂ m₁ m₂ K₁ K₂ : ℕ}
    (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂)
    (hm : m₁ ≤ m₂) (hK : K₁ ≤ K₂) :
    (canonicalCoalescingPureDegreeEnvelope C_init₁ C_loop₁ m₁ K₁).Le
      (canonicalCoalescingPureDegreeEnvelope C_init₂ C_loop₂ m₂ K₂) :=
  cesaroCumulativePureDegreeEnvelope_mono
    (canonicalCoalescingCesaroSampleCount_mono hm hK)
    (canonicalCoalescingBivariateScale_mono hm hK) hCi hCl

/-- Monotonicity of `rationalRefreshHorizonPureDegreeEnvelope` in `den₁ ≤ den₂`. -/
theorem rationalRefreshHorizonPureDegreeEnvelope_mono_den
    {m B R J C_init C_loop p r_step den₁ den₂ B_c B_M K : ℕ}
    (hden : den₁ ≤ den₂) :
    (rationalRefreshHorizonPureDegreeEnvelope
        m B R J C_init C_loop p r_step den₁ B_c B_M K).Le
      (rationalRefreshHorizonPureDegreeEnvelope
        m B R J C_init C_loop p r_step den₂ B_c B_M K) :=
  cesaroCumulativePureDegreeEnvelope_mono
    (rationalRefreshHorizonCesaroSampleCount_mono_den hden)
    (rationalRefreshHorizonBivariateScale_mono_den hden) le_rfl le_rfl

/-- Monotonicity of `rationalRefreshHorizonPureDegreeEnvelope` in `K₁ ≤ K₂`. -/
theorem rationalRefreshHorizonPureDegreeEnvelope_mono_K
    {m B R J C_init C_loop p r_step den B_c B_M K₁ K₂ : ℕ}
    (hK : K₁ ≤ K₂) :
    (rationalRefreshHorizonPureDegreeEnvelope
        m B R J C_init C_loop p r_step den B_c B_M K₁).Le
      (rationalRefreshHorizonPureDegreeEnvelope
        m B R J C_init C_loop p r_step den B_c B_M K₂) :=
  cesaroCumulativePureDegreeEnvelope_mono
    (rationalRefreshHorizonCesaroSampleCount_mono_K hK)
    (bivariateLogHostScaleBound_mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hK)
    le_rfl le_rfl

/-- Cross-regime pure-degree dominance from unit-horizon coalescing (`N_ε = 1`) to any general
rational refresh-horizon (`1 ≤ den`). -/
theorem canonicalCoalescingPureDegree_le_rationalRefreshHorizon
    {m den : ℕ} (hden : 1 ≤ den) (C_init C_loop K : ℕ) :
    (canonicalCoalescingPureDegreeEnvelope C_init C_loop m K).Le
      (rationalRefreshHorizonPureDegreeEnvelope m m m 0 C_init C_loop (m - 1) 1 den m (2 * m) K) :=
  rationalRefreshHorizonPureDegreeEnvelope_mono_den hden

/-- Cross-regime pure-degree dominance from `canonicalSwapRefresh3` (`d = 1`) to
`canonicalLazyRefresh3` (`d = 2`) across `(C_init₁ ≤ C_init₂, C_loop₁ ≤ C_loop₂, B₁ ≤ B₂,
N₁ ≤ N₂, K₁ ≤ K₂)`. -/
theorem canonicalSwapRefresh3PureDegree_le_lazyRefresh3
    {C_init₁ C_init₂ C_loop₁ C_loop₂ B₁ B₂ N₁ N₂ K₁ K₂ : ℕ}
    (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂)
    (hB : B₁ ≤ B₂) (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂) :
    (canonicalSwapRefresh3PureDegreeEnvelope C_init₁ C_loop₁ B₁ N₁ K₁).Le
      (canonicalLazyRefresh3PureDegreeEnvelope C_init₂ C_loop₂ B₂ N₂ K₂) :=
  cesaroCumulativePureDegreeEnvelope_mono
    ((iteratedConvexMixtureCesaroSampleCount_mono_N_ε hN).trans
      (iteratedConvexMixtureCesaroSampleCount_mono_K hK))
    ((canonicalSwapRefresh3BivariateScale_le_lazyRefresh3 B₁ N₁ K₁).trans
      (canonicalLazyRefresh3BivariateScale_mono hB hN hK))
    hCi hCl

/-- Four-Regime Pure-Degree Comparison Chain uniting:
1. Regime I (`H = 0` singleton gate polynomial bound `cardinalitySingletonGatePoly m`),
2. Regime II (`canonicalCoalescingPureDegreeEnvelope` dominated by
   `rationalRefreshHorizonPureDegreeEnvelope` whenever `1 ≤ den`), and
3. Regime III vs. Regime IV (`canonicalSwapRefresh3PureDegreeEnvelope` dominated by
   `canonicalLazyRefresh3PureDegreeEnvelope` across all parameter increments). -/
theorem grandDAG_four_canonical_regimes_pureDegree_chain :
    -- (I) H = 0 singleton gate polynomial bound on identitySource
    (∀ (n m L : ℕ)
      (e : GrandDAGWord.Wires m 0 0
        (synthPreimageBlock m 0 0 (identityWeightedSlots n 1).lookup).nodes
        (GrandDAGScan.block (synthImageBlock (identityGrandRep n) m 0)
          (synthPreimageBlock m 0 0 (identityWeightedSlots n 1).lookup)).nodes ↪ Fin L),
      (universalSingletonWord (identityGrandRep n) (identityWeightedSlots n 1) e).length ≤
        cardinalitySingletonGatePoly m) ∧
    -- (II) Coalescing (N_ε = 1) ≤ Rational Refresh-Horizon (1 ≤ den) pure-degree dominance
    (∀ (m den C_init C_loop K : ℕ),
      1 ≤ den →
      (canonicalCoalescingPureDegreeEnvelope C_init C_loop m K).Le
        (rationalRefreshHorizonPureDegreeEnvelope m m m 0
          C_init C_loop (m - 1) 1 den m (2 * m) K)) ∧
    -- (III) SwapRefresh3 (d = 1) ≤ LazyRefresh3 (d = 2) pure-degree dominance
    (∀ {C_init₁ C_init₂ C_loop₁ C_loop₂ B₁ B₂ N₁ N₂ K₁ K₂ : ℕ},
      C_init₁ ≤ C_init₂ →
      C_loop₁ ≤ C_loop₂ →
      B₁ ≤ B₂ →
      N₁ ≤ N₂ →
      K₁ ≤ K₂ →
      (canonicalSwapRefresh3PureDegreeEnvelope C_init₁ C_loop₁ B₁ N₁ K₁).Le
        (canonicalLazyRefresh3PureDegreeEnvelope C_init₂ C_loop₂ B₂ N₂ K₂)) :=
  ⟨fun n _m _L e =>
    universalSingletonWord_length_le (identityGrandRep n) (identityWeightedSlots n 1) e,
   fun _m _den C_init C_loop K hden =>
    canonicalCoalescingPureDegree_le_rationalRefreshHorizon hden C_init C_loop K,
   fun hCi hCl hB hN hK =>
    canonicalSwapRefresh3PureDegree_le_lazyRefresh3 hCi hCl hB hN hK⟩

/-! ## Part 4: Marginal Pure-Degree Block Envelopes & $K \mapsto K + 1$ Two-Stage Dominance -/

/-- Marginal pure-degree sample-block envelope at refined accuracy `K + 1` for a `d`-fold
convex-mixture seed extension. -/
def iteratedConvexMixtureMarginalPureDegreeBlock
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) : TotalExecutionLedger :=
  cesaroCumulativePureDegreeEnvelope
    (iteratedConvexMixtureMarginalSampleIncrement r_step N_ε)
    (iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M (K + 1))
    C_init C_loop

/-- Marginal pure-degree sample-block envelope at refined accuracy `K + 1` for the canonical
`(m, K)` coalescing regime. -/
def canonicalCoalescingMarginalPureDegreeBlock
    (C_init C_loop m K : ℕ) : TotalExecutionLedger :=
  cesaroCumulativePureDegreeEnvelope
    canonicalCoalescingMarginalSampleIncrement
    (canonicalCoalescingBivariateScale m (K + 1))
    C_init C_loop

/-- Marginal pure-degree sample-block envelope at refined accuracy `K + 1` for the rational
refresh-horizon regime. -/
def rationalRefreshHorizonMarginalPureDegreeBlock
    (m B R J C_init C_loop p r_step den B_c B_M K : ℕ) : TotalExecutionLedger :=
  cesaroCumulativePureDegreeEnvelope
    (rationalRefreshHorizonMarginalSampleIncrement r_step den)
    (rationalRefreshHorizonBivariateScale m B R J p r_step den B_c B_M (K + 1))
    C_init C_loop

/-- Marginal pure-degree sample-block envelope at refined accuracy `K + 1` for the canonical
3-state refresh-swap regime (`d = 1`). -/
def canonicalSwapRefresh3MarginalPureDegreeBlock
    (C_init C_loop B N_ε K : ℕ) : TotalExecutionLedger :=
  cesaroCumulativePureDegreeEnvelope
    (canonicalSwapRefresh3MarginalSampleIncrement N_ε)
    (canonicalSwapRefresh3BivariateScale B N_ε (K + 1))
    C_init C_loop

/-- Marginal pure-degree sample-block envelope at refined accuracy `K + 1` for the canonical
3-state lazy-refresh regime (`d = 2`). -/
def canonicalLazyRefresh3MarginalPureDegreeBlock
    (C_init C_loop B N_ε K : ℕ) : TotalExecutionLedger :=
  cesaroCumulativePureDegreeEnvelope
    (canonicalLazyRefresh3MarginalSampleIncrement N_ε)
    (canonicalLazyRefresh3BivariateScale B N_ε (K + 1))
    C_init C_loop

/-- Exact next-precision (`K + 1`) decomposition of `iteratedConvexMixturePureDegreeEnvelope`. -/
theorem iteratedConvexMixturePureDegreeEnvelope_succ_K_eq
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    iteratedConvexMixturePureDegreeEnvelope m B R J p d C_init C_loop r_step N_ε B_c B_M (K + 1) =
      addExecutionLedger
        (cesaroCumulativePureDegreeEnvelope
          (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K)
          (iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M (K + 1))
          C_init C_loop)
        (iteratedConvexMixtureMarginalPureDegreeBlock
          m B R J p d C_init C_loop r_step N_ε B_c B_M K) := by
  unfold iteratedConvexMixturePureDegreeEnvelope iteratedConvexMixtureMarginalPureDegreeBlock
  rw [iteratedConvexMixtureCesaroSampleCount_eq_add_marginal,
    cesaroCumulativePureDegreeEnvelope_add_S]

/-- Stage 1 reweighted pure-degree dominance for `iteratedConvexMixture`. -/
theorem iteratedConvexMixturePureDegreeEnvelope_le_reweighted_succ_K
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    (iteratedConvexMixturePureDegreeEnvelope m B R J p d C_init C_loop r_step N_ε B_c B_M K).Le
      (cesaroCumulativePureDegreeEnvelope
        (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K)
        (iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M (K + 1))
        C_init C_loop) :=
  cesaroCumulativePureDegreeEnvelope_mono le_rfl
    (iteratedConvexMixtureBivariateScale_mono_K (Nat.le_succ K)) le_rfl le_rfl

/-- Stage 2 marginal pure-degree block inclusion for `iteratedConvexMixture`. -/
theorem iteratedConvexMixtureMarginalPureDegreeBlock_le_succ_K
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    (iteratedConvexMixtureMarginalPureDegreeBlock
        m B R J p d C_init C_loop r_step N_ε B_c B_M K).Le
      (iteratedConvexMixturePureDegreeEnvelope
        m B R J p d C_init C_loop r_step N_ε B_c B_M (K + 1)) := by
  rw [iteratedConvexMixturePureDegreeEnvelope_succ_K_eq]
  exact le_addExecutionLedger_right _ _

/-- Exact next-precision (`K + 1`) decomposition of `canonicalCoalescingPureDegreeEnvelope`. -/
theorem canonicalCoalescingPureDegreeEnvelope_succ_K_eq
    (C_init C_loop m K : ℕ) :
    canonicalCoalescingPureDegreeEnvelope C_init C_loop m (K + 1) =
      addExecutionLedger
        (cesaroCumulativePureDegreeEnvelope
          (canonicalCoalescingCesaroSampleCount m K)
          (canonicalCoalescingBivariateScale m (K + 1))
          C_init C_loop)
        (canonicalCoalescingMarginalPureDegreeBlock C_init C_loop m K) := by
  unfold canonicalCoalescingPureDegreeEnvelope canonicalCoalescingMarginalPureDegreeBlock
  rw [canonicalCoalescingCesaroSampleCount_eq_add_marginal,
    cesaroCumulativePureDegreeEnvelope_add_S]

/-- Stage 1 reweighted pure-degree dominance for `canonicalCoalescing`. -/
theorem canonicalCoalescingPureDegreeEnvelope_le_reweighted_succ_K
    (C_init C_loop m K : ℕ) :
    (canonicalCoalescingPureDegreeEnvelope C_init C_loop m K).Le
      (cesaroCumulativePureDegreeEnvelope
        (canonicalCoalescingCesaroSampleCount m K)
        (canonicalCoalescingBivariateScale m (K + 1))
        C_init C_loop) :=
  cesaroCumulativePureDegreeEnvelope_mono le_rfl
    (canonicalCoalescingBivariateScale_mono le_rfl (Nat.le_succ K)) le_rfl le_rfl

/-- Stage 2 marginal pure-degree block inclusion for `canonicalCoalescing`. -/
theorem canonicalCoalescingMarginalPureDegreeBlock_le_succ_K
    (C_init C_loop m K : ℕ) :
    (canonicalCoalescingMarginalPureDegreeBlock C_init C_loop m K).Le
      (canonicalCoalescingPureDegreeEnvelope C_init C_loop m (K + 1)) := by
  rw [canonicalCoalescingPureDegreeEnvelope_succ_K_eq]
  exact le_addExecutionLedger_right _ _

/-- Exact next-precision (`K + 1`) decomposition of `rationalRefreshHorizonPureDegreeEnvelope`. -/
theorem rationalRefreshHorizonPureDegreeEnvelope_succ_K_eq
    (m B R J C_init C_loop p r_step den B_c B_M K : ℕ) :
    rationalRefreshHorizonPureDegreeEnvelope m B R J C_init C_loop p r_step den B_c B_M (K + 1) =
      addExecutionLedger
        (cesaroCumulativePureDegreeEnvelope
          (rationalRefreshHorizonCesaroSampleCount r_step den B_c K)
          (rationalRefreshHorizonBivariateScale m B R J p r_step den B_c B_M (K + 1))
          C_init C_loop)
        (rationalRefreshHorizonMarginalPureDegreeBlock
          m B R J C_init C_loop p r_step den B_c B_M K) := by
  unfold rationalRefreshHorizonPureDegreeEnvelope rationalRefreshHorizonMarginalPureDegreeBlock
  rw [rationalRefreshHorizonCesaroSampleCount_eq_add_marginal,
    cesaroCumulativePureDegreeEnvelope_add_S]

/-- Stage 1 reweighted pure-degree dominance for `rationalRefreshHorizon`. -/
theorem rationalRefreshHorizonPureDegreeEnvelope_le_reweighted_succ_K
    (m B R J C_init C_loop p r_step den B_c B_M K : ℕ) :
    (rationalRefreshHorizonPureDegreeEnvelope m B R J C_init C_loop p r_step den B_c B_M K).Le
      (cesaroCumulativePureDegreeEnvelope
        (rationalRefreshHorizonCesaroSampleCount r_step den B_c K)
        (rationalRefreshHorizonBivariateScale m B R J p r_step den B_c B_M (K + 1))
        C_init C_loop) :=
  cesaroCumulativePureDegreeEnvelope_mono le_rfl
    (bivariateLogHostScaleBound_mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
      (Nat.le_succ K)) le_rfl le_rfl

/-- Stage 2 marginal pure-degree block inclusion for `rationalRefreshHorizon`. -/
theorem rationalRefreshHorizonMarginalPureDegreeBlock_le_succ_K
    (m B R J C_init C_loop p r_step den B_c B_M K : ℕ) :
    (rationalRefreshHorizonMarginalPureDegreeBlock
        m B R J C_init C_loop p r_step den B_c B_M K).Le
      (rationalRefreshHorizonPureDegreeEnvelope
        m B R J C_init C_loop p r_step den B_c B_M (K + 1)) := by
  rw [rationalRefreshHorizonPureDegreeEnvelope_succ_K_eq]
  exact le_addExecutionLedger_right _ _

/-- Exact next-precision (`K + 1`) decomposition of `canonicalSwapRefresh3PureDegreeEnvelope`. -/
theorem canonicalSwapRefresh3PureDegreeEnvelope_succ_K_eq
    (C_init C_loop B N_ε K : ℕ) :
    canonicalSwapRefresh3PureDegreeEnvelope C_init C_loop B N_ε (K + 1) =
      addExecutionLedger
        (cesaroCumulativePureDegreeEnvelope
          (canonicalSwapRefresh3CesaroSampleCount N_ε K)
          (canonicalSwapRefresh3BivariateScale B N_ε (K + 1))
          C_init C_loop)
        (canonicalSwapRefresh3MarginalPureDegreeBlock C_init C_loop B N_ε K) := by
  unfold canonicalSwapRefresh3PureDegreeEnvelope canonicalSwapRefresh3MarginalPureDegreeBlock
  rw [canonicalSwapRefresh3CesaroSampleCount_eq_add_marginal,
    cesaroCumulativePureDegreeEnvelope_add_S]

/-- Exact next-precision (`K + 1`) decomposition of `canonicalLazyRefresh3PureDegreeEnvelope`. -/
theorem canonicalLazyRefresh3PureDegreeEnvelope_succ_K_eq
    (C_init C_loop B N_ε K : ℕ) :
    canonicalLazyRefresh3PureDegreeEnvelope C_init C_loop B N_ε (K + 1) =
      addExecutionLedger
        (cesaroCumulativePureDegreeEnvelope
          (canonicalLazyRefresh3CesaroSampleCount N_ε K)
          (canonicalLazyRefresh3BivariateScale B N_ε (K + 1))
          C_init C_loop)
        (canonicalLazyRefresh3MarginalPureDegreeBlock C_init C_loop B N_ε K) := by
  unfold canonicalLazyRefresh3PureDegreeEnvelope canonicalLazyRefresh3MarginalPureDegreeBlock
  rw [canonicalLazyRefresh3CesaroSampleCount_eq_add_marginal,
    cesaroCumulativePureDegreeEnvelope_add_S]

/-! ## Part 5: Master Pure-Degree Multi-Regime & Marginal Increment Synthesis -/

/-- Master synthesis theorem uniting:
1. The unit-sample factorization and sample-count additivity of
   `cesaroCumulativePureDegreeEnvelope`,
2. Unconditional bivariate-to-pure-degree domination and the six-level cumulative Cesàro
   hierarchies across `iteratedConvexMixture`, `canonicalCoalescing`, and `rationalRefreshHorizon`,
3. Cross-regime pure-degree dominance (`canonicalCoalescingPureDegree_le_rationalRefreshHorizon`
   and `canonicalSwapRefresh3PureDegree_le_lazyRefresh3`), and
4. The $K \mapsto K + 1$ additive marginal pure-degree splitting and two-stage cross-precision
   dominance. -/
theorem grandDAG_pure_degree_multi_regime_and_increment_master_synthesis :
    -- (I) General pure-degree sample-count additivity and unit-sample factorization
    (∀ (S₁ S₂ U C_init C_loop : ℕ),
      cesaroCumulativePureDegreeEnvelope S₁ U C_init C_loop =
        scaleExecutionLedger S₁ (cesaroCumulativePureDegreeEnvelope 1 U C_init C_loop) ∧
      cesaroCumulativePureDegreeEnvelope (S₁ + S₂) U C_init C_loop =
        addExecutionLedger
          (cesaroCumulativePureDegreeEnvelope S₁ U C_init C_loop)
          (cesaroCumulativePureDegreeEnvelope S₂ U C_init C_loop)) ∧
    -- (II) Six-level cumulative Cesàro pure-degree hierarchy for d-fold convex mixtures
    (∀ {n κ : ℕ} {S : CouplingSource (Fin n)}
      (m B R J p d : ℕ)
      (G : GrandRepresentation S κ)
      (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
      (D : GrandNumericalFields n κ)
      (C_init C_loop r_step N_ε B_c B_M K : ℕ),
      R + J = p + 1 →
      (iteratedConvexMixtureCesaroCumulativePrimitiveEnvelope
          m B R J p d G lookup D C_init C_loop r_step N_ε B_c B_M K).Le
        (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
          m B R J p d C_init C_loop r_step N_ε B_c B_M K) ∧
      (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
          m B R J p d C_init C_loop r_step N_ε B_c B_M K).Le
        (iteratedConvexMixturePureDegreeEnvelope
          m B R J p d C_init C_loop r_step N_ε B_c B_M K) ∧
      (iteratedConvexMixtureCesaroCumulativePrimitiveEnvelope
          m B R J p d G lookup D C_init C_loop r_step N_ε B_c B_M K).Le
        (iteratedConvexMixturePureDegreeEnvelope
          m B R J p d C_init C_loop r_step N_ε B_c B_M K)) ∧
    -- (III) Four-regime pure-degree dominance & d = 1 / d = 2 exact specializations
    (∀ (m den C_init C_loop B N₁ N₂ K : ℕ),
      1 ≤ den →
      N₁ ≤ N₂ →
      iteratedConvexMixturePureDegreeEnvelope 2 B 1 0 0 1 C_init C_loop 1 N₁ 2 4 K =
        canonicalSwapRefresh3PureDegreeEnvelope C_init C_loop B N₁ K ∧
      iteratedConvexMixturePureDegreeEnvelope 2 B 1 0 0 2 C_init C_loop 1 N₂ 2 4 K =
        canonicalLazyRefresh3PureDegreeEnvelope C_init C_loop B N₂ K ∧
      (canonicalCoalescingPureDegreeEnvelope C_init C_loop m K).Le
        (rationalRefreshHorizonPureDegreeEnvelope m m m 0
          C_init C_loop (m - 1) 1 den m (2 * m) K) ∧
      (canonicalSwapRefresh3PureDegreeEnvelope C_init C_loop B N₁ K).Le
        (canonicalLazyRefresh3PureDegreeEnvelope C_init C_loop B N₂ K)) ∧
    -- (IV) K -> K + 1 marginal pure-degree splitting and two-stage dominance
    (∀ (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ),
      iteratedConvexMixturePureDegreeEnvelope m B R J p d C_init C_loop r_step N_ε B_c B_M (K + 1) =
        addExecutionLedger
          (cesaroCumulativePureDegreeEnvelope
            (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K)
            (iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M (K + 1))
            C_init C_loop)
          (iteratedConvexMixtureMarginalPureDegreeBlock
            m B R J p d C_init C_loop r_step N_ε B_c B_M K) ∧
      (iteratedConvexMixtureMarginalPureDegreeBlock
          m B R J p d C_init C_loop r_step N_ε B_c B_M K).Le
        (iteratedConvexMixturePureDegreeEnvelope
          m B R J p d C_init C_loop r_step N_ε B_c B_M (K + 1))) := by
  refine ⟨fun S₁ S₂ U C_init C_loop =>
      ⟨cesaroCumulativePureDegreeEnvelope_eq_scale_one S₁ U C_init C_loop,
       cesaroCumulativePureDegreeEnvelope_add_S S₁ S₂ U C_init C_loop⟩,
    fun m B R J p d G lookup D C_init C_loop r_step N_ε B_c B_M K hcap => ?_,
    fun m den C_init C_loop B N₁ N₂ K hden hN =>
      ⟨rfl, rfl,
       canonicalCoalescingPureDegree_le_rationalRefreshHorizon hden C_init C_loop K,
       canonicalSwapRefresh3PureDegree_le_lazyRefresh3 le_rfl le_rfl le_rfl hN le_rfl⟩,
    fun m B R J p d C_init C_loop r_step N_ε B_c B_M K =>
      ⟨iteratedConvexMixturePureDegreeEnvelope_succ_K_eq
         m B R J p d C_init C_loop r_step N_ε B_c B_M K,
       iteratedConvexMixtureMarginalPureDegreeBlock_le_succ_K
         m B R J p d C_init C_loop r_step N_ε B_c B_M K⟩⟩
  have h6 := iteratedConvexMixture_cesaroCumulative_six_level_pureDegree_chain
    m B R J p d G lookup D C_init C_loop r_step N_ε B_c B_M K hcap
  have h5 := iteratedConvexMixture_cesaroCumulative_five_level_chain
    m B R J p d G lookup D C_init C_loop r_step N_ε B_c B_M K hcap
  exact ⟨h5.2.2.2.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGPureDegreeMultiRegimeAndIncrementSynthesis

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGPureDegreeMultiRegimeAndIncrementSynthesis
  (cesaroCumulativePureDegreeEnvelope_one
   cesaroCumulativePureDegreeEnvelope_eq_scale_one
   cesaroCumulativePureDegreeEnvelope_add_S
   cesaroCumulativePureDegreeEnvelope_succ_S
   le_cesaroCumulativePureDegreeEnvelope_of_pos_S
   pos_cesaroCumulativePureDegreeEnvelope_wordGates
   iteratedConvexMixturePureDegreeEnvelope
   canonicalCoalescingPureDegreeEnvelope
   rationalRefreshHorizonPureDegreeEnvelope
   canonicalSwapRefresh3PureDegreeEnvelope
   canonicalLazyRefresh3PureDegreeEnvelope
   canonicalCoalescingMixingSteps_le_bivariateScale
   canonicalCoalescingCesaroCumulativeBivariate_le_pureDegreeEnvelope
   rationalRefreshHorizonMixingSteps_le_bivariateScale
   rationalRefreshHorizonCesaroCumulativeBivariate_le_pureDegreeEnvelope
   canonicalSwapRefresh3MixingSteps_le_bivariateScale
   canonicalSwapRefresh3CesaroCumulativeBivariate_le_pureDegreeEnvelope
   canonicalLazyRefresh3MixingSteps_le_bivariateScale
   canonicalLazyRefresh3CesaroCumulativeBivariate_le_pureDegreeEnvelope
   iteratedConvexMixture_cesaroCumulative_six_level_pureDegree_chain
   canonicalCoalescing_cesaroCumulative_six_level_pureDegree_chain
   rationalRefreshHorizon_cesaroCumulative_six_level_pureDegree_chain
   iteratedConvexMixturePureDegreeEnvelope_zero
   iteratedConvexMixture_d1_pureDegree_eq_canonicalSwapRefresh3
   iteratedConvexMixture_d2_pureDegree_eq_canonicalLazyRefresh3
   iteratedConvexMixturePureDegreeEnvelope_mono_d
   iteratedConvexMixturePureDegreeEnvelope_mono_K
   canonicalCoalescingPureDegreeEnvelope_mono
   rationalRefreshHorizonPureDegreeEnvelope_mono_den
   rationalRefreshHorizonPureDegreeEnvelope_mono_K
   canonicalCoalescingPureDegree_le_rationalRefreshHorizon
   canonicalSwapRefresh3PureDegree_le_lazyRefresh3
   grandDAG_four_canonical_regimes_pureDegree_chain
   iteratedConvexMixtureMarginalPureDegreeBlock
   canonicalCoalescingMarginalPureDegreeBlock
   rationalRefreshHorizonMarginalPureDegreeBlock
   canonicalSwapRefresh3MarginalPureDegreeBlock
   canonicalLazyRefresh3MarginalPureDegreeBlock
   iteratedConvexMixturePureDegreeEnvelope_succ_K_eq
   iteratedConvexMixturePureDegreeEnvelope_le_reweighted_succ_K
   iteratedConvexMixtureMarginalPureDegreeBlock_le_succ_K
   canonicalCoalescingPureDegreeEnvelope_succ_K_eq
   canonicalCoalescingPureDegreeEnvelope_le_reweighted_succ_K
   canonicalCoalescingMarginalPureDegreeBlock_le_succ_K
   rationalRefreshHorizonPureDegreeEnvelope_succ_K_eq
   rationalRefreshHorizonPureDegreeEnvelope_le_reweighted_succ_K
   rationalRefreshHorizonMarginalPureDegreeBlock_le_succ_K
   canonicalSwapRefresh3PureDegreeEnvelope_succ_K_eq
   canonicalLazyRefresh3PureDegreeEnvelope_succ_K_eq
   grandDAG_pure_degree_multi_regime_and_increment_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGPureDegreeMultiRegimeAndIncrementSynthesis
  (cesaroCumulativePureDegreeEnvelope_one
   cesaroCumulativePureDegreeEnvelope_eq_scale_one
   cesaroCumulativePureDegreeEnvelope_add_S
   cesaroCumulativePureDegreeEnvelope_succ_S
   le_cesaroCumulativePureDegreeEnvelope_of_pos_S
   pos_cesaroCumulativePureDegreeEnvelope_wordGates
   iteratedConvexMixturePureDegreeEnvelope
   canonicalCoalescingPureDegreeEnvelope
   rationalRefreshHorizonPureDegreeEnvelope
   canonicalSwapRefresh3PureDegreeEnvelope
   canonicalLazyRefresh3PureDegreeEnvelope
   canonicalCoalescingMixingSteps_le_bivariateScale
   canonicalCoalescingCesaroCumulativeBivariate_le_pureDegreeEnvelope
   rationalRefreshHorizonMixingSteps_le_bivariateScale
   rationalRefreshHorizonCesaroCumulativeBivariate_le_pureDegreeEnvelope
   canonicalSwapRefresh3MixingSteps_le_bivariateScale
   canonicalSwapRefresh3CesaroCumulativeBivariate_le_pureDegreeEnvelope
   canonicalLazyRefresh3MixingSteps_le_bivariateScale
   canonicalLazyRefresh3CesaroCumulativeBivariate_le_pureDegreeEnvelope
   iteratedConvexMixture_cesaroCumulative_six_level_pureDegree_chain
   canonicalCoalescing_cesaroCumulative_six_level_pureDegree_chain
   rationalRefreshHorizon_cesaroCumulative_six_level_pureDegree_chain
   iteratedConvexMixturePureDegreeEnvelope_zero
   iteratedConvexMixture_d1_pureDegree_eq_canonicalSwapRefresh3
   iteratedConvexMixture_d2_pureDegree_eq_canonicalLazyRefresh3
   iteratedConvexMixturePureDegreeEnvelope_mono_d
   iteratedConvexMixturePureDegreeEnvelope_mono_K
   canonicalCoalescingPureDegreeEnvelope_mono
   rationalRefreshHorizonPureDegreeEnvelope_mono_den
   rationalRefreshHorizonPureDegreeEnvelope_mono_K
   canonicalCoalescingPureDegree_le_rationalRefreshHorizon
   canonicalSwapRefresh3PureDegree_le_lazyRefresh3
   grandDAG_four_canonical_regimes_pureDegree_chain
   iteratedConvexMixtureMarginalPureDegreeBlock
   canonicalCoalescingMarginalPureDegreeBlock
   rationalRefreshHorizonMarginalPureDegreeBlock
   canonicalSwapRefresh3MarginalPureDegreeBlock
   canonicalLazyRefresh3MarginalPureDegreeBlock
   iteratedConvexMixturePureDegreeEnvelope_succ_K_eq
   iteratedConvexMixturePureDegreeEnvelope_le_reweighted_succ_K
   iteratedConvexMixtureMarginalPureDegreeBlock_le_succ_K
   canonicalCoalescingPureDegreeEnvelope_succ_K_eq
   canonicalCoalescingPureDegreeEnvelope_le_reweighted_succ_K
   canonicalCoalescingMarginalPureDegreeBlock_le_succ_K
   rationalRefreshHorizonPureDegreeEnvelope_succ_K_eq
   rationalRefreshHorizonPureDegreeEnvelope_le_reweighted_succ_K
   rationalRefreshHorizonMarginalPureDegreeBlock_le_succ_K
   canonicalSwapRefresh3PureDegreeEnvelope_succ_K_eq
   canonicalLazyRefresh3PureDegreeEnvelope_succ_K_eq
   grandDAG_pure_degree_multi_regime_and_increment_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGPureDegreeMultiRegimeAndIncrementSynthesis
  (cesaroCumulativePureDegreeEnvelope_one
   cesaroCumulativePureDegreeEnvelope_eq_scale_one
   cesaroCumulativePureDegreeEnvelope_add_S
   cesaroCumulativePureDegreeEnvelope_succ_S
   le_cesaroCumulativePureDegreeEnvelope_of_pos_S
   pos_cesaroCumulativePureDegreeEnvelope_wordGates
   iteratedConvexMixturePureDegreeEnvelope
   canonicalCoalescingPureDegreeEnvelope
   rationalRefreshHorizonPureDegreeEnvelope
   canonicalSwapRefresh3PureDegreeEnvelope
   canonicalLazyRefresh3PureDegreeEnvelope
   canonicalCoalescingMixingSteps_le_bivariateScale
   canonicalCoalescingCesaroCumulativeBivariate_le_pureDegreeEnvelope
   rationalRefreshHorizonMixingSteps_le_bivariateScale
   rationalRefreshHorizonCesaroCumulativeBivariate_le_pureDegreeEnvelope
   canonicalSwapRefresh3MixingSteps_le_bivariateScale
   canonicalSwapRefresh3CesaroCumulativeBivariate_le_pureDegreeEnvelope
   canonicalLazyRefresh3MixingSteps_le_bivariateScale
   canonicalLazyRefresh3CesaroCumulativeBivariate_le_pureDegreeEnvelope
   iteratedConvexMixture_cesaroCumulative_six_level_pureDegree_chain
   canonicalCoalescing_cesaroCumulative_six_level_pureDegree_chain
   rationalRefreshHorizon_cesaroCumulative_six_level_pureDegree_chain
   iteratedConvexMixturePureDegreeEnvelope_zero
   iteratedConvexMixture_d1_pureDegree_eq_canonicalSwapRefresh3
   iteratedConvexMixture_d2_pureDegree_eq_canonicalLazyRefresh3
   iteratedConvexMixturePureDegreeEnvelope_mono_d
   iteratedConvexMixturePureDegreeEnvelope_mono_K
   canonicalCoalescingPureDegreeEnvelope_mono
   rationalRefreshHorizonPureDegreeEnvelope_mono_den
   rationalRefreshHorizonPureDegreeEnvelope_mono_K
   canonicalCoalescingPureDegree_le_rationalRefreshHorizon
   canonicalSwapRefresh3PureDegree_le_lazyRefresh3
   grandDAG_four_canonical_regimes_pureDegree_chain
   iteratedConvexMixtureMarginalPureDegreeBlock
   canonicalCoalescingMarginalPureDegreeBlock
   rationalRefreshHorizonMarginalPureDegreeBlock
   canonicalSwapRefresh3MarginalPureDegreeBlock
   canonicalLazyRefresh3MarginalPureDegreeBlock
   iteratedConvexMixturePureDegreeEnvelope_succ_K_eq
   iteratedConvexMixturePureDegreeEnvelope_le_reweighted_succ_K
   iteratedConvexMixtureMarginalPureDegreeBlock_le_succ_K
   canonicalCoalescingPureDegreeEnvelope_succ_K_eq
   canonicalCoalescingPureDegreeEnvelope_le_reweighted_succ_K
   canonicalCoalescingMarginalPureDegreeBlock_le_succ_K
   rationalRefreshHorizonPureDegreeEnvelope_succ_K_eq
   rationalRefreshHorizonPureDegreeEnvelope_le_reweighted_succ_K
   rationalRefreshHorizonMarginalPureDegreeBlock_le_succ_K
   canonicalSwapRefresh3PureDegreeEnvelope_succ_K_eq
   canonicalLazyRefresh3PureDegreeEnvelope_succ_K_eq
   grandDAG_pure_degree_multi_regime_and_increment_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
