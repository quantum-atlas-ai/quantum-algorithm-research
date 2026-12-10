import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGMultiSampleCesaroBitAndGateSynthesis
set_option backward.isDefEq.respectTransparency false
/-!
# Cesàro Marginal Sample-Increment Ledgers, Two-Stage Precision Refinement, and Pure $(S_K, U_{\mathrm{bivar}})$ Degree Bounds

This module deepens the multi-sample Cesàro execution complexity theory of
`GrandDAGMultiSampleCesaroBitAndGateSynthesis` along four directions:

1. **Part 1 — Marginal Sample-Count Increments Under Precision Refinement ($K \mapsto K + 1$)**:
   - Defines the explicit marginal sample-count increments across all five canonical and
     parameterized regimes:
     `iteratedConvexMixtureMarginalSampleIncrement r_step N_ε = 2 * r_step * N_ε`,
     `canonicalCoalescingMarginalSampleIncrement = 2`,
     `rationalRefreshHorizonMarginalSampleIncrement r_step den = 2 * r_step * den`,
     `canonicalSwapRefresh3MarginalSampleIncrement N_ε = 2 * N_ε`, and
     `canonicalLazyRefresh3MarginalSampleIncrement N_ε = 2 * N_ε`.
   - Proves exact additive decompositions `*_CesaroSampleCount ... (K + 1) =
     *_CesaroSampleCount ... K + *_MarginalSampleIncrement ...`, strict positivity under positive
     step/rate parameters, and monotonicity in `(r_step, N_ε)` and `(r_step, den)`.

2. **Part 2 — Marginal Sample-Block Execution Ledgers & Fixed-Ledger Additive Splitting**:
   - Defines `iteratedConvexMixtureMarginalSampleBlockLedger`,
     `canonicalCoalescingMarginalSampleBlockLedger`,
     `rationalRefreshHorizonMarginalSampleBlockLedger`,
     `canonicalSwapRefresh3MarginalSampleBlockLedger`, and
     `canonicalLazyRefresh3MarginalSampleBlockLedger`.
   - Proves exact fixed-ledger $K \mapsto K + 1$ additive splitting (`scaleExecutionLedger_*_eq_add_marginalBlock`)
     and joint monotonicity of the marginal sample-block ledgers.

3. **Part 3 — Two-Stage Cross-Precision Cumulative Envelope Dominance ($K \mapsto K + 1$)**:
   - When target precision advances from $K$ to $K + 1$, both the Cesàro sample count
     $S_K \mapsto S_{K+1} = S_K + \Delta S$ and the single-trajectory execution envelope
     $E(K) \mapsto E(K+1)$ increase.
   - Defines `iteratedConvexMixtureMarginalBivariateBlockEnvelope`,
     `canonicalCoalescingMarginalBivariateBlockEnvelope`,
     `rationalRefreshHorizonMarginalBivariateBlockEnvelope`,
     `canonicalSwapRefresh3MarginalBivariateBlockEnvelope`, and
     `canonicalLazyRefresh3MarginalBivariateBlockEnvelope`.
   - Proves the exact next-precision decomposition (`*_succ_K_eq`), the reweighted intermediate
     dominance (`*_le_reweighted_succ_K`), and the marginal block upper-bound inclusion
     (`*MarginalBivariateBlockEnvelope_le_succ_K`).

4. **Part 4 — Pure $(S_K, U_{\mathrm{bivar}})$ Degree Envelope & Explicit Monomial Degree Bounds**:
   - Proves `iteratedConvexMixtureMixingSteps_le_bivariateScale` (`j_mix ≤ U_bivar`), eliminating
     the separate horizon factor `j_mix` inside `quantumGates` and `quantumMeasurements`.
   - Defines `cesaroCumulativePureDegreeEnvelope (S U C_init C_loop : ℕ) : TotalExecutionLedger`
     (homogeneous of degree $1$ in the Cesàro sample count $S$ and pure monomials in $U$), and
     proves `iteratedConvexMixtureCesaroCumulativeBivariate_le_pureDegreeEnvelope` along with
     explicit monomial bounds for `layoutWidth` ($11000 S_K U^3$), `wordGates` ($1300000 S_K U^4$),
     `transcriptControllerSteps` ($1300010 S_K U^5$), `quantumGates` ($\le 1300004 S_K U^5$),
     `quantumMeasurements` ($\le S_K U^2$), `driverLoopBudgetBits` ($60000000000 S_K U^7$), and
     `initialEmitBudgetBits` ($181000000000 S_K U^7$).
   - Packages Parts 1–4 into `grandDAG_cesaro_marginal_increment_and_degree_master_synthesis`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCesaroMarginalIncrementAndDegreeBridge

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
open DyadicPattern
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Marginal Sample-Count Increments Under Precision Refinement ($K \mapsto K + 1$) -/

/-- Marginal Cesàro sample-count increment `ΔS = 2 * r_step * N_ε` per additional bit of target
accuracy (`K ↦ K + 1`) for a `d`-fold convex-mixture seed extension. -/
def iteratedConvexMixtureMarginalSampleIncrement (r_step N_ε : ℕ) : ℕ :=
  2 * r_step * N_ε

/-- Marginal Cesàro sample-count increment `ΔS = 2` per additional bit of target accuracy
(`K ↦ K + 1`) for the canonical `(m, K)` unit-horizon coalescing regime (`r_step = 1, N_ε = 1`). -/
def canonicalCoalescingMarginalSampleIncrement : ℕ :=
  2

/-- Marginal Cesàro sample-count increment `ΔS = 2 * r_step * den` per additional bit of target
accuracy (`K ↦ K + 1`) for the rational refresh-horizon regime (`N_ε = den`). -/
def rationalRefreshHorizonMarginalSampleIncrement (r_step den : ℕ) : ℕ :=
  2 * r_step * den

/-- Marginal Cesàro sample-count increment `ΔS = 2 * N_ε` per additional bit of target accuracy
(`K ↦ K + 1`) for the canonical 3-state refresh-swap regime (`r_step = 1, B_c = 2`). -/
def canonicalSwapRefresh3MarginalSampleIncrement (N_ε : ℕ) : ℕ :=
  2 * N_ε

/-- Marginal Cesàro sample-count increment `ΔS = 2 * N_ε` per additional bit of target accuracy
(`K ↦ K + 1`) for the canonical 3-state lazy-refresh regime (`r_step = 1, B_c = 2`). -/
def canonicalLazyRefresh3MarginalSampleIncrement (N_ε : ℕ) : ℕ :=
  2 * N_ε

/-- Exact additive decomposition of `iteratedConvexMixtureCesaroSampleCount` at `K + 1`. -/
theorem iteratedConvexMixtureCesaroSampleCount_eq_add_marginal
    (r_step N_ε B_c K : ℕ) :
    iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c (K + 1) =
      iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K +
        iteratedConvexMixtureMarginalSampleIncrement r_step N_ε :=
  iteratedConvexMixtureCesaroSampleCount_succ_K r_step N_ε B_c K

/-- Exact additive decomposition of `canonicalCoalescingCesaroSampleCount` at `K + 1`. -/
theorem canonicalCoalescingCesaroSampleCount_eq_add_marginal
    (m K : ℕ) :
    canonicalCoalescingCesaroSampleCount m (K + 1) =
      canonicalCoalescingCesaroSampleCount m K +
        canonicalCoalescingMarginalSampleIncrement :=
  canonicalCoalescingCesaroSampleCount_succ_K m K

/-- Exact additive decomposition of `rationalRefreshHorizonCesaroSampleCount` at `K + 1`. -/
theorem rationalRefreshHorizonCesaroSampleCount_eq_add_marginal
    (r_step den B_c K : ℕ) :
    rationalRefreshHorizonCesaroSampleCount r_step den B_c (K + 1) =
      rationalRefreshHorizonCesaroSampleCount r_step den B_c K +
        rationalRefreshHorizonMarginalSampleIncrement r_step den :=
  iteratedConvexMixtureCesaroSampleCount_succ_K r_step den B_c K

/-- Exact additive decomposition of `canonicalSwapRefresh3CesaroSampleCount` at `K + 1`. -/
theorem canonicalSwapRefresh3CesaroSampleCount_eq_add_marginal
    (N_ε K : ℕ) :
    canonicalSwapRefresh3CesaroSampleCount N_ε (K + 1) =
      canonicalSwapRefresh3CesaroSampleCount N_ε K +
        canonicalSwapRefresh3MarginalSampleIncrement N_ε := by
  rw [canonicalSwapRefresh3CesaroSampleCount_eq, canonicalSwapRefresh3CesaroSampleCount_eq]
  dsimp only [canonicalSwapRefresh3MarginalSampleIncrement]
  ring

/-- Exact additive decomposition of `canonicalLazyRefresh3CesaroSampleCount` at `K + 1`. -/
theorem canonicalLazyRefresh3CesaroSampleCount_eq_add_marginal
    (N_ε K : ℕ) :
    canonicalLazyRefresh3CesaroSampleCount N_ε (K + 1) =
      canonicalLazyRefresh3CesaroSampleCount N_ε K +
        canonicalLazyRefresh3MarginalSampleIncrement N_ε :=
  canonicalSwapRefresh3CesaroSampleCount_eq_add_marginal N_ε K

/-- Strict positivity of `iteratedConvexMixtureMarginalSampleIncrement` when `0 < r_step` and `0 < N_ε`. -/
theorem pos_iteratedConvexMixtureMarginalSampleIncrement
    {r_step N_ε : ℕ} (hr : 0 < r_step) (hN : 0 < N_ε) :
    0 < iteratedConvexMixtureMarginalSampleIncrement r_step N_ε := by
  dsimp only [iteratedConvexMixtureMarginalSampleIncrement]
  exact Nat.mul_pos (Nat.mul_pos (by decide) hr) hN

/-- Strict positivity of `canonicalCoalescingMarginalSampleIncrement`. -/
theorem pos_canonicalCoalescingMarginalSampleIncrement :
    0 < canonicalCoalescingMarginalSampleIncrement := by
  decide

/-- Strict positivity of `rationalRefreshHorizonMarginalSampleIncrement` when `0 < r_step` and `0 < den`. -/
theorem pos_rationalRefreshHorizonMarginalSampleIncrement
    {r_step den : ℕ} (hr : 0 < r_step) (hden : 0 < den) :
    0 < rationalRefreshHorizonMarginalSampleIncrement r_step den :=
  pos_iteratedConvexMixtureMarginalSampleIncrement hr hden

/-- Strict positivity of `canonicalSwapRefresh3MarginalSampleIncrement` when `0 < N_ε`. -/
theorem pos_canonicalSwapRefresh3MarginalSampleIncrement
    {N_ε : ℕ} (hN : 0 < N_ε) :
    0 < canonicalSwapRefresh3MarginalSampleIncrement N_ε :=
  Nat.mul_pos (by decide) hN

/-- Strict positivity of `canonicalLazyRefresh3MarginalSampleIncrement` when `0 < N_ε`. -/
theorem pos_canonicalLazyRefresh3MarginalSampleIncrement
    {N_ε : ℕ} (hN : 0 < N_ε) :
    0 < canonicalLazyRefresh3MarginalSampleIncrement N_ε :=
  Nat.mul_pos (by decide) hN

/-- Monotonicity of `iteratedConvexMixtureMarginalSampleIncrement` in `(r_step, N_ε)`. -/
theorem iteratedConvexMixtureMarginalSampleIncrement_mono
    {r₁ r₂ N₁ N₂ : ℕ} (hr : r₁ ≤ r₂) (hN : N₁ ≤ N₂) :
    iteratedConvexMixtureMarginalSampleIncrement r₁ N₁ ≤
      iteratedConvexMixtureMarginalSampleIncrement r₂ N₂ :=
  Nat.mul_le_mul (Nat.mul_le_mul_left 2 hr) hN

/-- Monotonicity of `rationalRefreshHorizonMarginalSampleIncrement` in `(r_step, den)`. -/
theorem rationalRefreshHorizonMarginalSampleIncrement_mono
    {r₁ r₂ den₁ den₂ : ℕ} (hr : r₁ ≤ r₂) (hden : den₁ ≤ den₂) :
    rationalRefreshHorizonMarginalSampleIncrement r₁ den₁ ≤
      rationalRefreshHorizonMarginalSampleIncrement r₂ den₂ :=
  iteratedConvexMixtureMarginalSampleIncrement_mono hr hden

/-- Monotonicity of `canonicalSwapRefresh3MarginalSampleIncrement` in `N_ε`. -/
theorem canonicalSwapRefresh3MarginalSampleIncrement_mono
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    canonicalSwapRefresh3MarginalSampleIncrement N₁ ≤
      canonicalSwapRefresh3MarginalSampleIncrement N₂ :=
  Nat.mul_le_mul_left 2 hN

/-- Monotonicity of `canonicalLazyRefresh3MarginalSampleIncrement` in `N_ε`. -/
theorem canonicalLazyRefresh3MarginalSampleIncrement_mono
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    canonicalLazyRefresh3MarginalSampleIncrement N₁ ≤
      canonicalLazyRefresh3MarginalSampleIncrement N₂ :=
  Nat.mul_le_mul_left 2 hN

/-! ## Part 2: Marginal Sample-Block Execution Ledgers & Fixed-Ledger Additive Splitting -/

/-- Marginal sample-block execution ledger scaling a single-trajectory ledger `L` by
`iteratedConvexMixtureMarginalSampleIncrement r_step N_ε`. -/
def iteratedConvexMixtureMarginalSampleBlockLedger
    (r_step N_ε : ℕ) (L : TotalExecutionLedger) : TotalExecutionLedger :=
  scaleExecutionLedger (iteratedConvexMixtureMarginalSampleIncrement r_step N_ε) L

/-- Marginal sample-block execution ledger scaling a single-trajectory ledger `L` by
`canonicalCoalescingMarginalSampleIncrement = 2`. -/
def canonicalCoalescingMarginalSampleBlockLedger
    (L : TotalExecutionLedger) : TotalExecutionLedger :=
  scaleExecutionLedger canonicalCoalescingMarginalSampleIncrement L

/-- Marginal sample-block execution ledger scaling a single-trajectory ledger `L` by
`rationalRefreshHorizonMarginalSampleIncrement r_step den`. -/
def rationalRefreshHorizonMarginalSampleBlockLedger
    (r_step den : ℕ) (L : TotalExecutionLedger) : TotalExecutionLedger :=
  scaleExecutionLedger (rationalRefreshHorizonMarginalSampleIncrement r_step den) L

/-- Marginal sample-block execution ledger scaling a single-trajectory ledger `L` by
`canonicalSwapRefresh3MarginalSampleIncrement N_ε = 2 * N_ε`. -/
def canonicalSwapRefresh3MarginalSampleBlockLedger
    (N_ε : ℕ) (L : TotalExecutionLedger) : TotalExecutionLedger :=
  scaleExecutionLedger (canonicalSwapRefresh3MarginalSampleIncrement N_ε) L

/-- Marginal sample-block execution ledger scaling a single-trajectory ledger `L` by
`canonicalLazyRefresh3MarginalSampleIncrement N_ε = 2 * N_ε`. -/
def canonicalLazyRefresh3MarginalSampleBlockLedger
    (N_ε : ℕ) (L : TotalExecutionLedger) : TotalExecutionLedger :=
  scaleExecutionLedger (canonicalLazyRefresh3MarginalSampleIncrement N_ε) L

/-- Fixed-ledger $K \mapsto K + 1$ additive splitting for `iteratedConvexMixtureCesaroSampleCount`. -/
theorem scaleExecutionLedger_iteratedConvexMixture_eq_add_marginalBlock
    (r_step N_ε B_c K : ℕ) (L : TotalExecutionLedger) :
    scaleExecutionLedger (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c (K + 1)) L =
      addExecutionLedger
        (scaleExecutionLedger (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K) L)
        (iteratedConvexMixtureMarginalSampleBlockLedger r_step N_ε L) :=
  scaleExecutionLedger_iteratedConvexMixtureCesaroSampleCount_succ_K r_step N_ε B_c K L

/-- Fixed-ledger $K \mapsto K + 1$ additive splitting for `canonicalCoalescingCesaroSampleCount`. -/
theorem scaleExecutionLedger_canonicalCoalescing_eq_add_marginalBlock
    (m K : ℕ) (L : TotalExecutionLedger) :
    scaleExecutionLedger (canonicalCoalescingCesaroSampleCount m (K + 1)) L =
      addExecutionLedger
        (scaleExecutionLedger (canonicalCoalescingCesaroSampleCount m K) L)
        (canonicalCoalescingMarginalSampleBlockLedger L) :=
  scaleExecutionLedger_canonicalCoalescingCesaroSampleCount_succ_K m K L

/-- Fixed-ledger $K \mapsto K + 1$ additive splitting for `rationalRefreshHorizonCesaroSampleCount`. -/
theorem scaleExecutionLedger_rationalRefreshHorizon_eq_add_marginalBlock
    (r_step den B_c K : ℕ) (L : TotalExecutionLedger) :
    scaleExecutionLedger (rationalRefreshHorizonCesaroSampleCount r_step den B_c (K + 1)) L =
      addExecutionLedger
        (scaleExecutionLedger (rationalRefreshHorizonCesaroSampleCount r_step den B_c K) L)
        (rationalRefreshHorizonMarginalSampleBlockLedger r_step den L) :=
  scaleExecutionLedger_iteratedConvexMixtureCesaroSampleCount_succ_K r_step den B_c K L

/-- Fixed-ledger $K \mapsto K + 1$ additive splitting for `canonicalSwapRefresh3CesaroSampleCount`. -/
theorem scaleExecutionLedger_canonicalSwapRefresh3_eq_add_marginalBlock
    (N_ε K : ℕ) (L : TotalExecutionLedger) :
    scaleExecutionLedger (canonicalSwapRefresh3CesaroSampleCount N_ε (K + 1)) L =
      addExecutionLedger
        (scaleExecutionLedger (canonicalSwapRefresh3CesaroSampleCount N_ε K) L)
        (canonicalSwapRefresh3MarginalSampleBlockLedger N_ε L) := by
  rw [canonicalSwapRefresh3CesaroSampleCount_eq_add_marginal, scaleExecutionLedger_add]
  rfl

/-- Fixed-ledger $K \mapsto K + 1$ additive splitting for `canonicalLazyRefresh3CesaroSampleCount`. -/
theorem scaleExecutionLedger_canonicalLazyRefresh3_eq_add_marginalBlock
    (N_ε K : ℕ) (L : TotalExecutionLedger) :
    scaleExecutionLedger (canonicalLazyRefresh3CesaroSampleCount N_ε (K + 1)) L =
      addExecutionLedger
        (scaleExecutionLedger (canonicalLazyRefresh3CesaroSampleCount N_ε K) L)
        (canonicalLazyRefresh3MarginalSampleBlockLedger N_ε L) :=
  scaleExecutionLedger_canonicalSwapRefresh3_eq_add_marginalBlock N_ε K L

/-- Joint monotonicity of `iteratedConvexMixtureMarginalSampleBlockLedger` in `(r_step, N_ε, L)`. -/
theorem iteratedConvexMixtureMarginalSampleBlockLedger_mono
    {r₁ r₂ N₁ N₂ : ℕ} {L₁ L₂ : TotalExecutionLedger}
    (hr : r₁ ≤ r₂) (hN : N₁ ≤ N₂) (hL : L₁.Le L₂) :
    (iteratedConvexMixtureMarginalSampleBlockLedger r₁ N₁ L₁).Le
      (iteratedConvexMixtureMarginalSampleBlockLedger r₂ N₂ L₂) :=
  scaleExecutionLedger_mono
    (iteratedConvexMixtureMarginalSampleIncrement_mono hr hN) hL

/-- Monotonicity of `canonicalCoalescingMarginalSampleBlockLedger` in `L`. -/
theorem canonicalCoalescingMarginalSampleBlockLedger_mono
    {L₁ L₂ : TotalExecutionLedger} (hL : L₁.Le L₂) :
    (canonicalCoalescingMarginalSampleBlockLedger L₁).Le
      (canonicalCoalescingMarginalSampleBlockLedger L₂) :=
  scaleExecutionLedger_mono_right canonicalCoalescingMarginalSampleIncrement hL

/-- Joint monotonicity of `rationalRefreshHorizonMarginalSampleBlockLedger` in `(r_step, den, L)`. -/
theorem rationalRefreshHorizonMarginalSampleBlockLedger_mono
    {r₁ r₂ den₁ den₂ : ℕ} {L₁ L₂ : TotalExecutionLedger}
    (hr : r₁ ≤ r₂) (hden : den₁ ≤ den₂) (hL : L₁.Le L₂) :
    (rationalRefreshHorizonMarginalSampleBlockLedger r₁ den₁ L₁).Le
      (rationalRefreshHorizonMarginalSampleBlockLedger r₂ den₂ L₂) :=
  scaleExecutionLedger_mono
    (rationalRefreshHorizonMarginalSampleIncrement_mono hr hden) hL

/-! ## Part 3: Two-Stage Cross-Precision Cumulative Envelope Dominance ($K \mapsto K + 1$) -/

/-- Marginal sample-block bivariate envelope at refined accuracy `K + 1` for a `d`-fold
convex-mixture seed extension. -/
def iteratedConvexMixtureMarginalBivariateBlockEnvelope
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) : TotalExecutionLedger :=
  iteratedConvexMixtureMarginalSampleBlockLedger r_step N_ε
    (iteratedConvexMixtureBivariateEnvelope m B R J p d C_init C_loop r_step N_ε B_c B_M (K + 1))

/-- Marginal sample-block bivariate envelope at refined accuracy `K + 1` for the canonical
`(m, K)` coalescing regime. -/
def canonicalCoalescingMarginalBivariateBlockEnvelope
    (C_init C_loop m K : ℕ) : TotalExecutionLedger :=
  canonicalCoalescingMarginalSampleBlockLedger
    (canonicalCoalescingBivariateEnvelope C_init C_loop m (K + 1))

/-- Marginal sample-block bivariate envelope at refined accuracy `K + 1` for the rational
refresh-horizon regime. -/
def rationalRefreshHorizonMarginalBivariateBlockEnvelope
    (m B R J C_init C_loop p r_step den B_c B_M K : ℕ) : TotalExecutionLedger :=
  rationalRefreshHorizonMarginalSampleBlockLedger r_step den
    (rationalRefreshHorizonBivariateEnvelope m B R J C_init C_loop p r_step den B_c B_M (K + 1))

/-- Marginal sample-block bivariate envelope at refined accuracy `K + 1` for the canonical
3-state refresh-swap regime (`d = 1`). -/
def canonicalSwapRefresh3MarginalBivariateBlockEnvelope
    (C_init C_loop B N_ε K : ℕ) : TotalExecutionLedger :=
  canonicalSwapRefresh3MarginalSampleBlockLedger N_ε
    (canonicalSwapRefresh3BivariateEnvelope C_init C_loop B N_ε (K + 1))

/-- Marginal sample-block bivariate envelope at refined accuracy `K + 1` for the canonical
3-state lazy-refresh regime (`d = 2`). -/
def canonicalLazyRefresh3MarginalBivariateBlockEnvelope
    (C_init C_loop B N_ε K : ℕ) : TotalExecutionLedger :=
  canonicalLazyRefresh3MarginalSampleBlockLedger N_ε
    (canonicalLazyRefresh3BivariateEnvelope C_init C_loop B N_ε (K + 1))

/-- Exact next-precision (`K + 1`) decomposition of
`iteratedConvexMixtureCesaroCumulativeBivariateEnvelope` into the `S_K`-reweighted `K + 1`
envelope plus `iteratedConvexMixtureMarginalBivariateBlockEnvelope`. -/
theorem iteratedConvexMixtureCesaroCumulativeBivariateEnvelope_succ_K_eq
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
        m B R J p d C_init C_loop r_step N_ε B_c B_M (K + 1) =
      addExecutionLedger
        (scaleExecutionLedger
          (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K)
          (iteratedConvexMixtureBivariateEnvelope m B R J p d
            C_init C_loop r_step N_ε B_c B_M (K + 1)))
        (iteratedConvexMixtureMarginalBivariateBlockEnvelope
          m B R J p d C_init C_loop r_step N_ε B_c B_M K) :=
  scaleExecutionLedger_iteratedConvexMixture_eq_add_marginalBlock r_step N_ε B_c K _

/-- Stage 1 of the $K \mapsto K + 1$ transition for `iteratedConvexMixture`: keeping the sample
count fixed at `S_K` while refining the single-run bivariate envelope from `K` to `K + 1`
monotonically dominates `iteratedConvexMixtureCesaroCumulativeBivariateEnvelope ... K`. -/
theorem iteratedConvexMixtureCesaroCumulativeBivariateEnvelope_le_reweighted_succ_K
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
        m B R J p d C_init C_loop r_step N_ε B_c B_M K).Le
      (scaleExecutionLedger
        (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K)
        (iteratedConvexMixtureBivariateEnvelope m B R J p d
          C_init C_loop r_step N_ε B_c B_M (K + 1))) :=
  scaleExecutionLedger_mono_right _
    (iteratedConvexMixtureBivariateEnvelope_mono_K (Nat.le_succ K))

/-- Stage 2 inclusion for `iteratedConvexMixture`: the marginal sample-block bivariate envelope is
componentwise bounded by `iteratedConvexMixtureCesaroCumulativeBivariateEnvelope ... (K + 1)`. -/
theorem iteratedConvexMixtureMarginalBivariateBlockEnvelope_le_succ_K
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    (iteratedConvexMixtureMarginalBivariateBlockEnvelope
        m B R J p d C_init C_loop r_step N_ε B_c B_M K).Le
      (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
        m B R J p d C_init C_loop r_step N_ε B_c B_M (K + 1)) := by
  rw [iteratedConvexMixtureCesaroCumulativeBivariateEnvelope_succ_K_eq]
  exact le_addExecutionLedger_right _ _

/-- Exact next-precision (`K + 1`) decomposition of
`canonicalCoalescingCesaroCumulativeBivariateEnvelope`. -/
theorem canonicalCoalescingCesaroCumulativeBivariateEnvelope_succ_K_eq
    (C_init C_loop m K : ℕ) :
    canonicalCoalescingCesaroCumulativeBivariateEnvelope C_init C_loop m (K + 1) =
      addExecutionLedger
        (scaleExecutionLedger
          (canonicalCoalescingCesaroSampleCount m K)
          (canonicalCoalescingBivariateEnvelope C_init C_loop m (K + 1)))
        (canonicalCoalescingMarginalBivariateBlockEnvelope C_init C_loop m K) :=
  scaleExecutionLedger_canonicalCoalescing_eq_add_marginalBlock m K _

/-- Stage 1 of the $K \mapsto K + 1$ transition for `canonicalCoalescing`. -/
theorem canonicalCoalescingCesaroCumulativeBivariateEnvelope_le_reweighted_succ_K
    (C_init C_loop m K : ℕ) :
    (canonicalCoalescingCesaroCumulativeBivariateEnvelope C_init C_loop m K).Le
      (scaleExecutionLedger
        (canonicalCoalescingCesaroSampleCount m K)
        (canonicalCoalescingBivariateEnvelope C_init C_loop m (K + 1))) :=
  scaleExecutionLedger_mono_right _
    (canonicalCoalescingBivariateEnvelope_mono le_rfl le_rfl le_rfl (Nat.le_succ K))

/-- Stage 2 inclusion for `canonicalCoalescing`: the marginal 2-sample block envelope is
componentwise bounded by `canonicalCoalescingCesaroCumulativeBivariateEnvelope ... (K + 1)`. -/
theorem canonicalCoalescingMarginalBivariateBlockEnvelope_le_succ_K
    (C_init C_loop m K : ℕ) :
    (canonicalCoalescingMarginalBivariateBlockEnvelope C_init C_loop m K).Le
      (canonicalCoalescingCesaroCumulativeBivariateEnvelope C_init C_loop m (K + 1)) := by
  rw [canonicalCoalescingCesaroCumulativeBivariateEnvelope_succ_K_eq]
  exact le_addExecutionLedger_right _ _

/-- Exact next-precision (`K + 1`) decomposition of
`rationalRefreshHorizonCesaroCumulativeBivariateEnvelope`. -/
theorem rationalRefreshHorizonCesaroCumulativeBivariateEnvelope_succ_K_eq
    (m B R J C_init C_loop p r_step den B_c B_M K : ℕ) :
    rationalRefreshHorizonCesaroCumulativeBivariateEnvelope
        m B R J C_init C_loop p r_step den B_c B_M (K + 1) =
      addExecutionLedger
        (scaleExecutionLedger
          (rationalRefreshHorizonCesaroSampleCount r_step den B_c K)
          (rationalRefreshHorizonBivariateEnvelope
            m B R J C_init C_loop p r_step den B_c B_M (K + 1)))
        (rationalRefreshHorizonMarginalBivariateBlockEnvelope
          m B R J C_init C_loop p r_step den B_c B_M K) :=
  scaleExecutionLedger_rationalRefreshHorizon_eq_add_marginalBlock r_step den B_c K _

/-- Stage 1 of the $K \mapsto K + 1$ transition for `rationalRefreshHorizon`. -/
theorem rationalRefreshHorizonCesaroCumulativeBivariateEnvelope_le_reweighted_succ_K
    (m B R J C_init C_loop p r_step den B_c B_M K : ℕ) :
    (rationalRefreshHorizonCesaroCumulativeBivariateEnvelope
        m B R J C_init C_loop p r_step den B_c B_M K).Le
      (scaleExecutionLedger
        (rationalRefreshHorizonCesaroSampleCount r_step den B_c K)
        (rationalRefreshHorizonBivariateEnvelope
          m B R J C_init C_loop p r_step den B_c B_M (K + 1))) :=
  scaleExecutionLedger_mono_right _
    (bivariateLogDegreeEnvelope_mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
      le_rfl le_rfl le_rfl le_rfl le_rfl (Nat.le_succ K))

/-- Stage 2 inclusion for `rationalRefreshHorizon`. -/
theorem rationalRefreshHorizonMarginalBivariateBlockEnvelope_le_succ_K
    (m B R J C_init C_loop p r_step den B_c B_M K : ℕ) :
    (rationalRefreshHorizonMarginalBivariateBlockEnvelope
        m B R J C_init C_loop p r_step den B_c B_M K).Le
      (rationalRefreshHorizonCesaroCumulativeBivariateEnvelope
        m B R J C_init C_loop p r_step den B_c B_M (K + 1)) := by
  rw [rationalRefreshHorizonCesaroCumulativeBivariateEnvelope_succ_K_eq]
  exact le_addExecutionLedger_right _ _

/-- Exact next-precision (`K + 1`) decomposition of
`canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope`. -/
theorem canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope_succ_K_eq
    (C_init C_loop B N_ε K : ℕ) :
    canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope C_init C_loop B N_ε (K + 1) =
      addExecutionLedger
        (scaleExecutionLedger
          (iteratedConvexMixtureCesaroSampleCount 1 N_ε 2 K)
          (canonicalSwapRefresh3BivariateEnvelope C_init C_loop B N_ε (K + 1)))
        (canonicalSwapRefresh3MarginalBivariateBlockEnvelope C_init C_loop B N_ε K) := by
  unfold canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope
    canonicalSwapRefresh3MarginalBivariateBlockEnvelope
    canonicalSwapRefresh3MarginalSampleBlockLedger
  rw [iteratedConvexMixtureCesaroSampleCount_succ_K, scaleExecutionLedger_add]
  simp [canonicalSwapRefresh3MarginalSampleIncrement]

/-- Exact next-precision (`K + 1`) decomposition of
`canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope`. -/
theorem canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope_succ_K_eq
    (C_init C_loop B N_ε K : ℕ) :
    canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope C_init C_loop B N_ε (K + 1) =
      addExecutionLedger
        (scaleExecutionLedger
          (iteratedConvexMixtureCesaroSampleCount 1 N_ε 2 K)
          (canonicalLazyRefresh3BivariateEnvelope C_init C_loop B N_ε (K + 1)))
        (canonicalLazyRefresh3MarginalBivariateBlockEnvelope C_init C_loop B N_ε K) := by
  unfold canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope
    canonicalLazyRefresh3MarginalBivariateBlockEnvelope
    canonicalLazyRefresh3MarginalSampleBlockLedger
  rw [iteratedConvexMixtureCesaroSampleCount_succ_K, scaleExecutionLedger_add]
  simp [canonicalLazyRefresh3MarginalSampleIncrement]

/-! ## Part 4: Pure $(S_K, U_{\mathrm{bivar}})$ Degree Envelope & Explicit Monomial Degree Bounds -/

/-- The mixing-step horizon `iteratedConvexMixtureMixingSteps r_step N_ε B_c K` is bounded above by
`iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M K`. -/
theorem iteratedConvexMixtureMixingSteps_le_bivariateScale
    (m B R J p d r_step N_ε B_c B_M K : ℕ) :
    iteratedConvexMixtureMixingSteps r_step N_ε B_c K ≤
      iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M K := by
  dsimp only [iteratedConvexMixtureMixingSteps, iteratedConvexMixtureBivariateScale,
    bivariateLogHostScaleBound, bivariateHostScaleBound]
  omega

/-- Pure two-variable cumulative Cesàro degree envelope in `(S, U)` (and TM0 simulation constants
`C_init, C_loop`), obtained by scaling `asymptoticHostScaleEnvelope U C_init C_loop U` by `S`.
Every field is homogeneous of degree `1` in `S` and a pure monomial in `U`. -/
def cesaroCumulativePureDegreeEnvelope (S U C_init C_loop : ℕ) : TotalExecutionLedger :=
  scaleExecutionLedger S (asymptoticHostScaleEnvelope U C_init C_loop U)

/-- Joint monotonicity of `cesaroCumulativePureDegreeEnvelope` in `(S, U, C_init, C_loop)`. -/
theorem cesaroCumulativePureDegreeEnvelope_mono
    {S₁ S₂ U₁ U₂ C_init₁ C_init₂ C_loop₁ C_loop₂ : ℕ}
    (hS : S₁ ≤ S₂) (hU : U₁ ≤ U₂) (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂) :
    (cesaroCumulativePureDegreeEnvelope S₁ U₁ C_init₁ C_loop₁).Le
      (cesaroCumulativePureDegreeEnvelope S₂ U₂ C_init₂ C_loop₂) :=
  scaleExecutionLedger_mono hS (asymptoticHostScaleEnvelope_mono hU hCi hCl hU)

/-- Componentwise domination of `iteratedConvexMixtureCesaroCumulativeBivariateEnvelope` by
`cesaroCumulativePureDegreeEnvelope` evaluated at
`S_K = iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K` and
`U_bivar = iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M K`. -/
theorem iteratedConvexMixtureCesaroCumulativeBivariate_le_pureDegreeEnvelope
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
        m B R J p d C_init C_loop r_step N_ε B_c B_M K).Le
      (cesaroCumulativePureDegreeEnvelope
        (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K)
        (iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M K)
        C_init C_loop) :=
  scaleExecutionLedger_mono_right _
    (asymptoticHostScaleEnvelope_mono le_rfl le_rfl le_rfl
      (iteratedConvexMixtureMixingSteps_le_bivariateScale m B R J p d r_step N_ε B_c B_M K))

/-- Exact degree-(1, 1) monomial identity for `descriptorBits` and `hostScale` of
`iteratedConvexMixtureCesaroCumulativeBivariateEnvelope`. -/
theorem iteratedConvexMixtureCesaroCumulativeBivariate_descriptor_and_hostScale_eq
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    let S_K := iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K
    let U_bivar := iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M K
    let E := iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
      m B R J p d C_init C_loop r_step N_ε B_c B_M K
    E.descriptorBits = S_K * U_bivar ∧
    E.hostScale = S_K * U_bivar :=
  ⟨rfl, rfl⟩

/-- Explicit degree-(1, 3) monomial bound `11000 * S_K * U_bivar ^ 3` on `layoutWidth` of
`iteratedConvexMixtureCesaroCumulativeBivariateEnvelope`. -/
theorem iteratedConvexMixtureCesaroCumulativeBivariate_layoutWidth_degree_bound
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
      m B R J p d C_init C_loop r_step N_ε B_c B_M K).layoutWidth ≤
      11000 * iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K *
        (iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M K) ^ 3 := by
  apply le_of_eq
  dsimp only [iteratedConvexMixtureCesaroCumulativeBivariateEnvelope,
    iteratedConvexMixtureBivariateEnvelope, bivariateLogDegreeEnvelope,
    bivariateExecutionDegreeEnvelope, asymptoticHostScaleEnvelope,
    iteratedConvexMixtureBivariateScale, bivariateLogHostScaleBound, scaleExecutionLedger]
  ring

/-- Explicit degree-(1, 4) monomial bound `1300000 * S_K * U_bivar ^ 4` on `wordGates` of
`iteratedConvexMixtureCesaroCumulativeBivariateEnvelope`. -/
theorem iteratedConvexMixtureCesaroCumulativeBivariate_wordGates_degree_bound
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
      m B R J p d C_init C_loop r_step N_ε B_c B_M K).wordGates ≤
      1300000 * iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K *
        (iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M K) ^ 4 := by
  apply le_of_eq
  dsimp only [iteratedConvexMixtureCesaroCumulativeBivariateEnvelope,
    iteratedConvexMixtureBivariateEnvelope, bivariateLogDegreeEnvelope,
    bivariateExecutionDegreeEnvelope, asymptoticHostScaleEnvelope,
    iteratedConvexMixtureBivariateScale, bivariateLogHostScaleBound, scaleExecutionLedger]
  ring

/-- Explicit degree-(1, 5) monomial bound `1300010 * S_K * U_bivar ^ 5` on
`transcriptControllerSteps` of `iteratedConvexMixtureCesaroCumulativeBivariateEnvelope`. -/
theorem iteratedConvexMixtureCesaroCumulativeBivariate_controllerSteps_degree_bound
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
      m B R J p d C_init C_loop r_step N_ε B_c B_M K).transcriptControllerSteps ≤
      1300010 * iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K *
        (iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M K) ^ 5 := by
  apply le_of_eq
  dsimp only [iteratedConvexMixtureCesaroCumulativeBivariateEnvelope,
    iteratedConvexMixtureBivariateEnvelope, bivariateLogDegreeEnvelope,
    bivariateExecutionDegreeEnvelope, asymptoticHostScaleEnvelope,
    iteratedConvexMixtureBivariateScale, bivariateLogHostScaleBound, scaleExecutionLedger]
  ring

/-- Explicit degree-(1, 7) monomial bound `60000000000 * S_K * U_bivar ^ 7` on
`driverLoopBudgetBits` of `iteratedConvexMixtureCesaroCumulativeBivariateEnvelope`. -/
theorem iteratedConvexMixtureCesaroCumulativeBivariate_driverBudgetBits_degree_bound
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
      m B R J p d C_init C_loop r_step N_ε B_c B_M K).driverLoopBudgetBits ≤
      60000000000 * iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K *
        (iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M K) ^ 7 := by
  apply le_of_eq
  dsimp only [iteratedConvexMixtureCesaroCumulativeBivariateEnvelope,
    iteratedConvexMixtureBivariateEnvelope, bivariateLogDegreeEnvelope,
    bivariateExecutionDegreeEnvelope, asymptoticHostScaleEnvelope,
    iteratedConvexMixtureBivariateScale, bivariateLogHostScaleBound, scaleExecutionLedger]
  ring

/-- Explicit degree-(1, 5) monomial bound `1300004 * S_K * U_bivar ^ 5` on `quantumGates` of
`iteratedConvexMixtureCesaroCumulativeBivariateEnvelope`. -/
theorem iteratedConvexMixtureCesaroCumulativeBivariate_quantumGates_degree_bound
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
      m B R J p d C_init C_loop r_step N_ε B_c B_M K).quantumGates ≤
      1300004 * iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K *
        (iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M K) ^ 5 := by
  have hPure := (iteratedConvexMixtureCesaroCumulativeBivariate_le_pureDegreeEnvelope
    m B R J p d C_init C_loop r_step N_ε B_c B_M K).2.2.2.2.2.2.2.2.2.2.1
  calc (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
        m B R J p d C_init C_loop r_step N_ε B_c B_M K).quantumGates
      ≤ (cesaroCumulativePureDegreeEnvelope
          (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K)
          (iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M K)
          C_init C_loop).quantumGates := hPure
    _ = 1300004 * iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K *
          (iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M K) ^ 5 := by
        dsimp only [cesaroCumulativePureDegreeEnvelope, scaleExecutionLedger,
          asymptoticHostScaleEnvelope]
        ring

/-- Explicit degree-(1, 2) monomial bound `S_K * U_bivar ^ 2` on `quantumMeasurements` of
`iteratedConvexMixtureCesaroCumulativeBivariateEnvelope`. -/
theorem iteratedConvexMixtureCesaroCumulativeBivariate_quantumMeasurements_degree_bound
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
      m B R J p d C_init C_loop r_step N_ε B_c B_M K).quantumMeasurements ≤
      iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K *
        (iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M K) ^ 2 := by
  have hPure := (iteratedConvexMixtureCesaroCumulativeBivariate_le_pureDegreeEnvelope
    m B R J p d C_init C_loop r_step N_ε B_c B_M K).2.2.2.2.2.2.2.2.2.2.2
  calc (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
        m B R J p d C_init C_loop r_step N_ε B_c B_M K).quantumMeasurements
      ≤ (cesaroCumulativePureDegreeEnvelope
          (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K)
          (iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M K)
          C_init C_loop).quantumMeasurements := hPure
    _ = iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K *
          (iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M K) ^ 2 := by
        dsimp only [cesaroCumulativePureDegreeEnvelope, scaleExecutionLedger,
          asymptoticHostScaleEnvelope]
        ring

/-- Master synthesis theorem uniting:
1. Marginal sample-count increments across all five canonical and parameterized regimes,
2. The two-stage cross-precision ($K \mapsto K + 1$) cumulative envelope decomposition and
   dominance for `iteratedConvexMixture`, `canonicalCoalescing`, and `rationalRefreshHorizon`, and
3. The pure two-variable degree envelope `cesaroCumulativePureDegreeEnvelope` together with
   explicit $(S_K, U_{\mathrm{bivar}})$ monomial degree bounds on quantum gates, quantum
   measurements, layout width, word gates, controller steps, and driver bit budgets. -/
theorem grandDAG_cesaro_marginal_increment_and_degree_master_synthesis :
    -- (I) Five-regime marginal sample-count additive decompositions at K + 1
    (∀ (m r_step den N_ε B_c K : ℕ),
      iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c (K + 1) =
        iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K +
          iteratedConvexMixtureMarginalSampleIncrement r_step N_ε ∧
      canonicalCoalescingCesaroSampleCount m (K + 1) =
        canonicalCoalescingCesaroSampleCount m K +
          canonicalCoalescingMarginalSampleIncrement ∧
      rationalRefreshHorizonCesaroSampleCount r_step den B_c (K + 1) =
        rationalRefreshHorizonCesaroSampleCount r_step den B_c K +
          rationalRefreshHorizonMarginalSampleIncrement r_step den ∧
      canonicalSwapRefresh3CesaroSampleCount N_ε (K + 1) =
        canonicalSwapRefresh3CesaroSampleCount N_ε K +
          canonicalSwapRefresh3MarginalSampleIncrement N_ε ∧
      canonicalLazyRefresh3CesaroSampleCount N_ε (K + 1) =
        canonicalLazyRefresh3CesaroSampleCount N_ε K +
          canonicalLazyRefresh3MarginalSampleIncrement N_ε) ∧
    -- (II) Two-stage K -> K + 1 decomposition and dominance
    (∀ (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ),
      iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
          m B R J p d C_init C_loop r_step N_ε B_c B_M (K + 1) =
        addExecutionLedger
          (scaleExecutionLedger
            (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K)
            (iteratedConvexMixtureBivariateEnvelope m B R J p d
              C_init C_loop r_step N_ε B_c B_M (K + 1)))
          (iteratedConvexMixtureMarginalBivariateBlockEnvelope
            m B R J p d C_init C_loop r_step N_ε B_c B_M K) ∧
      (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
          m B R J p d C_init C_loop r_step N_ε B_c B_M K).Le
        (scaleExecutionLedger
          (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K)
          (iteratedConvexMixtureBivariateEnvelope m B R J p d
            C_init C_loop r_step N_ε B_c B_M (K + 1))) ∧
      (iteratedConvexMixtureMarginalBivariateBlockEnvelope
          m B R J p d C_init C_loop r_step N_ε B_c B_M K).Le
        (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
          m B R J p d C_init C_loop r_step N_ε B_c B_M (K + 1))) ∧
    -- (III) Pure (S_K, U_bivar) degree envelope dominance & explicit monomial bounds
    (∀ (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ),
      (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
          m B R J p d C_init C_loop r_step N_ε B_c B_M K).Le
        (cesaroCumulativePureDegreeEnvelope
          (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K)
          (iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M K)
          C_init C_loop) ∧
      (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
        m B R J p d C_init C_loop r_step N_ε B_c B_M K).quantumGates ≤
        1300004 * iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K *
          (iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M K) ^ 5 ∧
      (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
        m B R J p d C_init C_loop r_step N_ε B_c B_M K).quantumMeasurements ≤
        iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K *
          (iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M K) ^ 2) :=
  ⟨fun m r_step den N_ε B_c K =>
    ⟨iteratedConvexMixtureCesaroSampleCount_eq_add_marginal r_step N_ε B_c K,
     canonicalCoalescingCesaroSampleCount_eq_add_marginal m K,
     rationalRefreshHorizonCesaroSampleCount_eq_add_marginal r_step den B_c K,
     canonicalSwapRefresh3CesaroSampleCount_eq_add_marginal N_ε K,
     canonicalLazyRefresh3CesaroSampleCount_eq_add_marginal N_ε K⟩,
   fun m B R J p d C_init C_loop r_step N_ε B_c B_M K =>
    ⟨iteratedConvexMixtureCesaroCumulativeBivariateEnvelope_succ_K_eq
       m B R J p d C_init C_loop r_step N_ε B_c B_M K,
     iteratedConvexMixtureCesaroCumulativeBivariateEnvelope_le_reweighted_succ_K
       m B R J p d C_init C_loop r_step N_ε B_c B_M K,
     iteratedConvexMixtureMarginalBivariateBlockEnvelope_le_succ_K
       m B R J p d C_init C_loop r_step N_ε B_c B_M K⟩,
   fun m B R J p d C_init C_loop r_step N_ε B_c B_M K =>
    ⟨iteratedConvexMixtureCesaroCumulativeBivariate_le_pureDegreeEnvelope
       m B R J p d C_init C_loop r_step N_ε B_c B_M K,
     iteratedConvexMixtureCesaroCumulativeBivariate_quantumGates_degree_bound
       m B R J p d C_init C_loop r_step N_ε B_c B_M K,
     iteratedConvexMixtureCesaroCumulativeBivariate_quantumMeasurements_degree_bound
       m B R J p d C_init C_loop r_step N_ε B_c B_M K⟩⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCesaroMarginalIncrementAndDegreeBridge

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCesaroMarginalIncrementAndDegreeBridge
  (iteratedConvexMixtureMarginalSampleIncrement
   canonicalCoalescingMarginalSampleIncrement
   rationalRefreshHorizonMarginalSampleIncrement
   canonicalSwapRefresh3MarginalSampleIncrement
   canonicalLazyRefresh3MarginalSampleIncrement
   iteratedConvexMixtureCesaroSampleCount_eq_add_marginal
   canonicalCoalescingCesaroSampleCount_eq_add_marginal
   rationalRefreshHorizonCesaroSampleCount_eq_add_marginal
   canonicalSwapRefresh3CesaroSampleCount_eq_add_marginal
   canonicalLazyRefresh3CesaroSampleCount_eq_add_marginal
   pos_iteratedConvexMixtureMarginalSampleIncrement
   pos_canonicalCoalescingMarginalSampleIncrement
   pos_rationalRefreshHorizonMarginalSampleIncrement
   pos_canonicalSwapRefresh3MarginalSampleIncrement
   pos_canonicalLazyRefresh3MarginalSampleIncrement
   iteratedConvexMixtureMarginalSampleIncrement_mono
   rationalRefreshHorizonMarginalSampleIncrement_mono
   canonicalSwapRefresh3MarginalSampleIncrement_mono
   canonicalLazyRefresh3MarginalSampleIncrement_mono
   iteratedConvexMixtureMarginalSampleBlockLedger
   canonicalCoalescingMarginalSampleBlockLedger
   rationalRefreshHorizonMarginalSampleBlockLedger
   canonicalSwapRefresh3MarginalSampleBlockLedger
   canonicalLazyRefresh3MarginalSampleBlockLedger
   scaleExecutionLedger_iteratedConvexMixture_eq_add_marginalBlock
   scaleExecutionLedger_canonicalCoalescing_eq_add_marginalBlock
   scaleExecutionLedger_rationalRefreshHorizon_eq_add_marginalBlock
   scaleExecutionLedger_canonicalSwapRefresh3_eq_add_marginalBlock
   scaleExecutionLedger_canonicalLazyRefresh3_eq_add_marginalBlock
   iteratedConvexMixtureMarginalSampleBlockLedger_mono
   canonicalCoalescingMarginalSampleBlockLedger_mono
   rationalRefreshHorizonMarginalSampleBlockLedger_mono
   iteratedConvexMixtureMarginalBivariateBlockEnvelope
   canonicalCoalescingMarginalBivariateBlockEnvelope
   rationalRefreshHorizonMarginalBivariateBlockEnvelope
   canonicalSwapRefresh3MarginalBivariateBlockEnvelope
   canonicalLazyRefresh3MarginalBivariateBlockEnvelope
   iteratedConvexMixtureCesaroCumulativeBivariateEnvelope_succ_K_eq
   iteratedConvexMixtureCesaroCumulativeBivariateEnvelope_le_reweighted_succ_K
   iteratedConvexMixtureMarginalBivariateBlockEnvelope_le_succ_K
   canonicalCoalescingCesaroCumulativeBivariateEnvelope_succ_K_eq
   canonicalCoalescingCesaroCumulativeBivariateEnvelope_le_reweighted_succ_K
   canonicalCoalescingMarginalBivariateBlockEnvelope_le_succ_K
   rationalRefreshHorizonCesaroCumulativeBivariateEnvelope_succ_K_eq
   rationalRefreshHorizonCesaroCumulativeBivariateEnvelope_le_reweighted_succ_K
   rationalRefreshHorizonMarginalBivariateBlockEnvelope_le_succ_K
   canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope_succ_K_eq
   canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope_succ_K_eq
   iteratedConvexMixtureMixingSteps_le_bivariateScale
   cesaroCumulativePureDegreeEnvelope
   cesaroCumulativePureDegreeEnvelope_mono
   iteratedConvexMixtureCesaroCumulativeBivariate_le_pureDegreeEnvelope
   iteratedConvexMixtureCesaroCumulativeBivariate_descriptor_and_hostScale_eq
   iteratedConvexMixtureCesaroCumulativeBivariate_layoutWidth_degree_bound
   iteratedConvexMixtureCesaroCumulativeBivariate_wordGates_degree_bound
   iteratedConvexMixtureCesaroCumulativeBivariate_controllerSteps_degree_bound
   iteratedConvexMixtureCesaroCumulativeBivariate_driverBudgetBits_degree_bound
   iteratedConvexMixtureCesaroCumulativeBivariate_quantumGates_degree_bound
   iteratedConvexMixtureCesaroCumulativeBivariate_quantumMeasurements_degree_bound
   grandDAG_cesaro_marginal_increment_and_degree_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCesaroMarginalIncrementAndDegreeBridge
  (iteratedConvexMixtureMarginalSampleIncrement
   canonicalCoalescingMarginalSampleIncrement
   rationalRefreshHorizonMarginalSampleIncrement
   canonicalSwapRefresh3MarginalSampleIncrement
   canonicalLazyRefresh3MarginalSampleIncrement
   iteratedConvexMixtureCesaroSampleCount_eq_add_marginal
   canonicalCoalescingCesaroSampleCount_eq_add_marginal
   rationalRefreshHorizonCesaroSampleCount_eq_add_marginal
   canonicalSwapRefresh3CesaroSampleCount_eq_add_marginal
   canonicalLazyRefresh3CesaroSampleCount_eq_add_marginal
   pos_iteratedConvexMixtureMarginalSampleIncrement
   pos_canonicalCoalescingMarginalSampleIncrement
   pos_rationalRefreshHorizonMarginalSampleIncrement
   pos_canonicalSwapRefresh3MarginalSampleIncrement
   pos_canonicalLazyRefresh3MarginalSampleIncrement
   iteratedConvexMixtureMarginalSampleIncrement_mono
   rationalRefreshHorizonMarginalSampleIncrement_mono
   canonicalSwapRefresh3MarginalSampleIncrement_mono
   canonicalLazyRefresh3MarginalSampleIncrement_mono
   iteratedConvexMixtureMarginalSampleBlockLedger
   canonicalCoalescingMarginalSampleBlockLedger
   rationalRefreshHorizonMarginalSampleBlockLedger
   canonicalSwapRefresh3MarginalSampleBlockLedger
   canonicalLazyRefresh3MarginalSampleBlockLedger
   scaleExecutionLedger_iteratedConvexMixture_eq_add_marginalBlock
   scaleExecutionLedger_canonicalCoalescing_eq_add_marginalBlock
   scaleExecutionLedger_rationalRefreshHorizon_eq_add_marginalBlock
   scaleExecutionLedger_canonicalSwapRefresh3_eq_add_marginalBlock
   scaleExecutionLedger_canonicalLazyRefresh3_eq_add_marginalBlock
   iteratedConvexMixtureMarginalSampleBlockLedger_mono
   canonicalCoalescingMarginalSampleBlockLedger_mono
   rationalRefreshHorizonMarginalSampleBlockLedger_mono
   iteratedConvexMixtureMarginalBivariateBlockEnvelope
   canonicalCoalescingMarginalBivariateBlockEnvelope
   rationalRefreshHorizonMarginalBivariateBlockEnvelope
   canonicalSwapRefresh3MarginalBivariateBlockEnvelope
   canonicalLazyRefresh3MarginalBivariateBlockEnvelope
   iteratedConvexMixtureCesaroCumulativeBivariateEnvelope_succ_K_eq
   iteratedConvexMixtureCesaroCumulativeBivariateEnvelope_le_reweighted_succ_K
   iteratedConvexMixtureMarginalBivariateBlockEnvelope_le_succ_K
   canonicalCoalescingCesaroCumulativeBivariateEnvelope_succ_K_eq
   canonicalCoalescingCesaroCumulativeBivariateEnvelope_le_reweighted_succ_K
   canonicalCoalescingMarginalBivariateBlockEnvelope_le_succ_K
   rationalRefreshHorizonCesaroCumulativeBivariateEnvelope_succ_K_eq
   rationalRefreshHorizonCesaroCumulativeBivariateEnvelope_le_reweighted_succ_K
   rationalRefreshHorizonMarginalBivariateBlockEnvelope_le_succ_K
   canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope_succ_K_eq
   canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope_succ_K_eq
   iteratedConvexMixtureMixingSteps_le_bivariateScale
   cesaroCumulativePureDegreeEnvelope
   cesaroCumulativePureDegreeEnvelope_mono
   iteratedConvexMixtureCesaroCumulativeBivariate_le_pureDegreeEnvelope
   iteratedConvexMixtureCesaroCumulativeBivariate_descriptor_and_hostScale_eq
   iteratedConvexMixtureCesaroCumulativeBivariate_layoutWidth_degree_bound
   iteratedConvexMixtureCesaroCumulativeBivariate_wordGates_degree_bound
   iteratedConvexMixtureCesaroCumulativeBivariate_controllerSteps_degree_bound
   iteratedConvexMixtureCesaroCumulativeBivariate_driverBudgetBits_degree_bound
   iteratedConvexMixtureCesaroCumulativeBivariate_quantumGates_degree_bound
   iteratedConvexMixtureCesaroCumulativeBivariate_quantumMeasurements_degree_bound
   grandDAG_cesaro_marginal_increment_and_degree_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCesaroMarginalIncrementAndDegreeBridge
  (iteratedConvexMixtureMarginalSampleIncrement
   canonicalCoalescingMarginalSampleIncrement
   rationalRefreshHorizonMarginalSampleIncrement
   canonicalSwapRefresh3MarginalSampleIncrement
   canonicalLazyRefresh3MarginalSampleIncrement
   iteratedConvexMixtureCesaroSampleCount_eq_add_marginal
   canonicalCoalescingCesaroSampleCount_eq_add_marginal
   rationalRefreshHorizonCesaroSampleCount_eq_add_marginal
   canonicalSwapRefresh3CesaroSampleCount_eq_add_marginal
   canonicalLazyRefresh3CesaroSampleCount_eq_add_marginal
   pos_iteratedConvexMixtureMarginalSampleIncrement
   pos_canonicalCoalescingMarginalSampleIncrement
   pos_rationalRefreshHorizonMarginalSampleIncrement
   pos_canonicalSwapRefresh3MarginalSampleIncrement
   pos_canonicalLazyRefresh3MarginalSampleIncrement
   iteratedConvexMixtureMarginalSampleIncrement_mono
   rationalRefreshHorizonMarginalSampleIncrement_mono
   canonicalSwapRefresh3MarginalSampleIncrement_mono
   canonicalLazyRefresh3MarginalSampleIncrement_mono
   iteratedConvexMixtureMarginalSampleBlockLedger
   canonicalCoalescingMarginalSampleBlockLedger
   rationalRefreshHorizonMarginalSampleBlockLedger
   canonicalSwapRefresh3MarginalSampleBlockLedger
   canonicalLazyRefresh3MarginalSampleBlockLedger
   scaleExecutionLedger_iteratedConvexMixture_eq_add_marginalBlock
   scaleExecutionLedger_canonicalCoalescing_eq_add_marginalBlock
   scaleExecutionLedger_rationalRefreshHorizon_eq_add_marginalBlock
   scaleExecutionLedger_canonicalSwapRefresh3_eq_add_marginalBlock
   scaleExecutionLedger_canonicalLazyRefresh3_eq_add_marginalBlock
   iteratedConvexMixtureMarginalSampleBlockLedger_mono
   canonicalCoalescingMarginalSampleBlockLedger_mono
   rationalRefreshHorizonMarginalSampleBlockLedger_mono
   iteratedConvexMixtureMarginalBivariateBlockEnvelope
   canonicalCoalescingMarginalBivariateBlockEnvelope
   rationalRefreshHorizonMarginalBivariateBlockEnvelope
   canonicalSwapRefresh3MarginalBivariateBlockEnvelope
   canonicalLazyRefresh3MarginalBivariateBlockEnvelope
   iteratedConvexMixtureCesaroCumulativeBivariateEnvelope_succ_K_eq
   iteratedConvexMixtureCesaroCumulativeBivariateEnvelope_le_reweighted_succ_K
   iteratedConvexMixtureMarginalBivariateBlockEnvelope_le_succ_K
   canonicalCoalescingCesaroCumulativeBivariateEnvelope_succ_K_eq
   canonicalCoalescingCesaroCumulativeBivariateEnvelope_le_reweighted_succ_K
   canonicalCoalescingMarginalBivariateBlockEnvelope_le_succ_K
   rationalRefreshHorizonCesaroCumulativeBivariateEnvelope_succ_K_eq
   rationalRefreshHorizonCesaroCumulativeBivariateEnvelope_le_reweighted_succ_K
   rationalRefreshHorizonMarginalBivariateBlockEnvelope_le_succ_K
   canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope_succ_K_eq
   canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope_succ_K_eq
   iteratedConvexMixtureMixingSteps_le_bivariateScale
   cesaroCumulativePureDegreeEnvelope
   cesaroCumulativePureDegreeEnvelope_mono
   iteratedConvexMixtureCesaroCumulativeBivariate_le_pureDegreeEnvelope
   iteratedConvexMixtureCesaroCumulativeBivariate_descriptor_and_hostScale_eq
   iteratedConvexMixtureCesaroCumulativeBivariate_layoutWidth_degree_bound
   iteratedConvexMixtureCesaroCumulativeBivariate_wordGates_degree_bound
   iteratedConvexMixtureCesaroCumulativeBivariate_controllerSteps_degree_bound
   iteratedConvexMixtureCesaroCumulativeBivariate_driverBudgetBits_degree_bound
   iteratedConvexMixtureCesaroCumulativeBivariate_quantumGates_degree_bound
   iteratedConvexMixtureCesaroCumulativeBivariate_quantumMeasurements_degree_bound
   grandDAG_cesaro_marginal_increment_and_degree_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
