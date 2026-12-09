import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGLazyRefreshAndMultiRegimeLedger
set_option backward.isDefEq.respectTransparency false
/-!
# Target Precision (`K`) to Gate and Bit-Cost Scaling Bridge

This module establishes the explicit quantitative scaling bridge from the target binary precision
exponent `K` (corresponding to trace-distance accuracy `(1 / 2 : ℝ) ^ K`) to mixing horizons,
dyadic count-precision bit-widths `k`, rotation-angle bit-widths `b`, host scales
`U_log` / `U_bivar`, and the five-level `TotalExecutionLedger` envelope hierarchy across both
general source tuples and the four canonical Doeblin regimes:

1. **Part 1 — Explicit Target-Precision (`K`) Monotonicity & Cross-Precision Five-Level Chains**:
   - Proves dedicated `*_mono_K` (`K₁ ≤ K₂`) monotonicity theorems for
     `positiveHeightMixingSchedule`, `multiStepTrajectoryCompilationPrecision`,
     `registeredScanLogCountPrecision`, `registeredScanLogAngleBits`,
     `logarithmicHostScalePoly`, `bivariateLogHostScaleBound`, and all five execution envelopes
     (`logarithmicPrimitiveEnvelope`, `logarithmicUniversalEnvelope`,
     `logarithmicExecutionPolyEnvelope`, `asymptoticLogHostScaleEnvelope`,
     `bivariateLogDegreeEnvelope`).
   - Proves strict marginal per-bit bit-width growth: each additional target accuracy bit
     (`K ↦ K + 1`) increases `registeredScanLogCountPrecision` by at least `3` bits and
     `registeredScanLogAngleBits` by at least `1` bit.
   - Proves `logarithmic_five_level_cross_precision_chain`: for any `K₁ ≤ K₂`, the five-level
     envelope hierarchy at `K₁` is componentwise dominated by the hierarchy at `K₂`, bridging
     `logarithmicPrimitiveEnvelope ... K₁` to `bivariateLogDegreeEnvelope ... K₂`.

2. **Part 2 — Exact Closed-Form Horizon Identities and Marginal `K`-Increment Formulas**:
   - Proves exact affine-linear horizon formulas in `K` and marginal step increments (`K ↦ K + 1`)
     for general positive-height schedules, rational refresh-horizon schedules (`den = N_ε`),
     1-step coalescing (`m + 2 * (K + 1)` with marginal increment `+ 2` and base `2` at `(0, 0)`),
     and the 3-state refresh-swap and lazy-refresh families (`2 * N_ε * (K + 2)` with marginal
     per-bit increment `+ 2 * N_ε`).

3. **Part 3 — Dedicated `K`-Monotonicity & Joint `(B, N_ε, K)` Cross-Regime Dominance**:
   - Proves dedicated `*_mono_K` theorems across all 10 schedule, host-scale, and 5-level
     envelope functions for each of the four parameterized/canonical regimes:
     `canonicalCoalescing*`, `canonicalSwapRefresh3*`, `canonicalLazyRefresh3*`, and
     `rationalRefreshHorizon*`.
   - Proves `canonicalSwapRefresh3_le_lazyRefresh3_of_le`: joint cross-regime dominance from
     `SwapRefresh3` (`R = 2, p = 1`) at `(B₁, N₁, K₁)` to `LazyRefresh3` (`R = 3, p = 2`) at
     `(B₂, N₂, K₂)` whenever `B₁ ≤ B₂`, `N₁ ≤ N₂`, and `K₁ ≤ K₂`.

4. **Part 4 — Master Synthesis Theorem
   (`grandDAG_precision_to_gate_and_bit_cost_master_synthesis`)**:
   - Packages the closed-form horizon identities, marginal per-bit step increments and bit-width
     lower bounds, five-level cross-precision envelope domination, and joint `(B, N_ε, K)`
     cross-regime dominance into a single self-contained synthesis theorem.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGPrecisionToGateAndBitCostBridge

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
open DyadicPattern
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Explicit Target-Precision (`K`) Monotonicity & Marginal Bit-Width Growth -/

/-- Target-precision (`K₁ ≤ K₂`) monotonicity of `positiveHeightMixingSchedule`. -/
theorem positiveHeightMixingSchedule_mono_K
    {r_step N_ε B_c K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    positiveHeightMixingSchedule r_step N_ε B_c K₁ ≤
      positiveHeightMixingSchedule r_step N_ε B_c K₂ :=
  positiveHeightMixingSchedule_mono le_rfl le_rfl le_rfl hK

/-- Target-precision (`K₁ ≤ K₂`) monotonicity of `multiStepTrajectoryCompilationPrecision`. -/
theorem multiStepTrajectoryCompilationPrecision_mono_K
    {r_step N_ε B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    multiStepTrajectoryCompilationPrecision r_step N_ε B_c B_M K₁ ≤
      multiStepTrajectoryCompilationPrecision r_step N_ε B_c B_M K₂ :=
  multiStepTrajectoryCompilationPrecision_mono le_rfl le_rfl le_rfl le_rfl hK

/-- Target-precision (`K₁ ≤ K₂`) monotonicity of `registeredScanLogCountPrecision`. -/
theorem registeredScanLogCountPrecision_mono_K
    {p r_step N_ε B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    registeredScanLogCountPrecision p r_step N_ε B_c B_M K₁ ≤
      registeredScanLogCountPrecision p r_step N_ε B_c B_M K₂ :=
  registeredScanLogCountPrecision_mono le_rfl le_rfl le_rfl le_rfl le_rfl hK

/-- Target-precision (`K₁ ≤ K₂`) monotonicity of `registeredScanLogAngleBits`. -/
theorem registeredScanLogAngleBits_mono_K
    {p r_step N_ε B_c K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    registeredScanLogAngleBits p r_step N_ε B_c K₁ ≤
      registeredScanLogAngleBits p r_step N_ε B_c K₂ :=
  registeredScanLogAngleBits_mono le_rfl le_rfl le_rfl le_rfl hK

/-- Strict marginal per-bit growth of `registeredScanLogCountPrecision`: increasing target
precision from `K` to `K + 1` increases the dyadic count precision schedule by at least `3` bits. -/
theorem registeredScanLogCountPrecision_add_three_le_succ_K
    (p r_step N_ε B_c B_M K : ℕ) :
    registeredScanLogCountPrecision p r_step N_ε B_c B_M K + 3 ≤
      registeredScanLogCountPrecision p r_step N_ε B_c B_M (K + 1) := by
  have hj :
      Nat.size (positiveHeightMixingSchedule r_step N_ε B_c K) ≤
        Nat.size (positiveHeightMixingSchedule r_step N_ε B_c (K + 1)) :=
    Nat.size_le_size (positiveHeightMixingSchedule_mono_K (Nat.le_succ K))
  dsimp only [registeredScanLogCountPrecision, multiStepTrajectoryCompilationPrecision,
    trajectoryCompilationPrecision, positiveHeightMixingSchedule] at hj ⊢
  omega

/-- Strict marginal per-bit growth of `registeredScanLogAngleBits`: increasing target
precision from `K` to `K + 1` increases the rotation-angle bit-width schedule by at least `1` bit. -/
theorem registeredScanLogAngleBits_add_one_le_succ_K
    (p r_step N_ε B_c K : ℕ) :
    registeredScanLogAngleBits p r_step N_ε B_c K + 1 ≤
      registeredScanLogAngleBits p r_step N_ε B_c (K + 1) := by
  have hj :
      Nat.size (positiveHeightMixingSchedule r_step N_ε B_c K) ≤
        Nat.size (positiveHeightMixingSchedule r_step N_ε B_c (K + 1)) :=
    Nat.size_le_size (positiveHeightMixingSchedule_mono_K (Nat.le_succ K))
  dsimp only [registeredScanLogAngleBits]
  omega

/-- Target-precision (`K₁ ≤ K₂`) monotonicity of `logarithmicHostScalePoly`. -/
theorem logarithmicHostScalePoly_mono_K
    {m B R J p r_step N_ε B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    logarithmicHostScalePoly m B R J p r_step N_ε B_c B_M K₁ ≤
      logarithmicHostScalePoly m B R J p r_step N_ε B_c B_M K₂ :=
  logarithmicHostScalePoly_mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hK

/-- Target-precision (`K₁ ≤ K₂`) monotonicity of `bivariateLogHostScaleBound`. -/
theorem bivariateLogHostScaleBound_mono_K
    {m B R J p r_step N_ε B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    bivariateLogHostScaleBound m B R J p r_step N_ε B_c B_M K₁ ≤
      bivariateLogHostScaleBound m B R J p r_step N_ε B_c B_M K₂ :=
  bivariateLogHostScaleBound_mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hK

/-- Target-precision (`K₁ ≤ K₂`) monotonicity of `logarithmicPrimitiveEnvelope`. -/
theorem logarithmicPrimitiveEnvelope_mono_K
    {n κ m B R J : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    {C_init C_loop p r_step N_ε B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (logarithmicPrimitiveEnvelope m B R J G lookup D C_init C_loop p r_step N_ε B_c B_M K₁).Le
      (logarithmicPrimitiveEnvelope m B R J G lookup D C_init C_loop p r_step N_ε B_c B_M K₂) :=
  logarithmicPrimitiveEnvelope_mono G lookup D le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hK

/-- Target-precision (`K₁ ≤ K₂`) monotonicity of `logarithmicUniversalEnvelope`. -/
theorem logarithmicUniversalEnvelope_mono_K
    {m B R J C_init C_loop p r_step N_ε B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (logarithmicUniversalEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K₁).Le
      (logarithmicUniversalEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K₂) :=
  logarithmicUniversalEnvelope_mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    le_rfl le_rfl le_rfl le_rfl le_rfl hK

/-- Target-precision (`K₁ ≤ K₂`) monotonicity of `logarithmicExecutionPolyEnvelope`. -/
theorem logarithmicExecutionPolyEnvelope_mono_K
    {m B R J C_init C_loop p r_step N_ε B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (logarithmicExecutionPolyEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K₁).Le
      (logarithmicExecutionPolyEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K₂) :=
  logarithmicExecutionPolyEnvelope_mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    le_rfl le_rfl le_rfl le_rfl le_rfl hK

/-- Target-precision (`K₁ ≤ K₂`) monotonicity of `asymptoticLogHostScaleEnvelope`. -/
theorem asymptoticLogHostScaleEnvelope_mono_K
    {m B R J C_init C_loop p r_step N_ε B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (asymptoticLogHostScaleEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K₁).Le
      (asymptoticLogHostScaleEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K₂) :=
  asymptoticLogHostScaleEnvelope_mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    le_rfl le_rfl le_rfl le_rfl le_rfl hK

/-- Target-precision (`K₁ ≤ K₂`) monotonicity of `bivariateLogDegreeEnvelope`. -/
theorem bivariateLogDegreeEnvelope_mono_K
    {m B R J C_init C_loop p r_step N_ε B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (bivariateLogDegreeEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K₁).Le
      (bivariateLogDegreeEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K₂) :=
  bivariateLogDegreeEnvelope_mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    le_rfl le_rfl le_rfl le_rfl le_rfl hK

/-- Five-level cross-precision (`K₁ ≤ K₂`) execution envelope chain:
for any `K₁ ≤ K₂` and `R + J = p + 1`, the five-level envelope chain at precision `K₁` is
componentwise dominated by the five-level envelope chain at precision `K₂`, bridging
`logarithmicPrimitiveEnvelope ... K₁` to `bivariateLogDegreeEnvelope ... K₂`. -/
theorem logarithmic_five_level_cross_precision_chain
    {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop p r_step N_ε B_c B_M : ℕ)
    {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (hcap : R + J = p + 1) :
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
    prim₁.Le bivar₂ := by
  have h1 := logarithmic_envelope_five_level_chain (m := m) (B := B) (R := R) (J := J) (p := p)
    G lookup D C_init C_loop r_step N_ε B_c B_M K₁ hcap
  have h2 := logarithmic_envelope_five_level_chain (m := m) (B := B) (R := R) (J := J) (p := p)
    G lookup D C_init C_loop r_step N_ε B_c B_M K₂ hcap
  have hbiv :
      (bivariateLogDegreeEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K₁).Le
        (bivariateLogDegreeEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K₂) :=
    bivariateLogDegreeEnvelope_mono_K hK
  exact ⟨logarithmicPrimitiveEnvelope_mono_K G lookup D hK,
    logarithmicUniversalEnvelope_mono_K hK,
    logarithmicExecutionPolyEnvelope_mono_K hK,
    asymptoticLogHostScaleEnvelope_mono_K hK,
    hbiv,
    h1.2.2.2.2.2.2,
    h2.2.2.2.2.2.2,
    h1.2.2.2.2.2.2.trans hbiv⟩

/-! ## Part 2: Closed-Form Horizon Identities and Marginal `K`-Scaling for Canonical Regimes -/

/-- Exact closed-form formula for the general positive-height mixing schedule:
`positiveHeightMixingSchedule r_step N_ε B_c K = r_step * N_ε * (B_c + 2 * (K + 1))`. -/
theorem positiveHeightMixingSchedule_eq (r_step N_ε B_c K : ℕ) :
    positiveHeightMixingSchedule r_step N_ε B_c K = r_step * N_ε * (B_c + 2 * (K + 1)) := by
  unfold positiveHeightMixingSchedule multiStepQuantitativeMixingSteps quantitativeMixingSteps
  ring

/-- Marginal per-bit step increment of `positiveHeightMixingSchedule`: increasing `K` to `K + 1`
adds exactly `2 * r_step * N_ε` steps. -/
theorem positiveHeightMixingSchedule_succ_K (r_step N_ε B_c K : ℕ) :
    positiveHeightMixingSchedule r_step N_ε B_c (K + 1) =
      positiveHeightMixingSchedule r_step N_ε B_c K + 2 * r_step * N_ε := by
  rw [positiveHeightMixingSchedule_eq, positiveHeightMixingSchedule_eq]
  ring

/-- Exact closed-form formula for the canonical coalescing mixing schedule (`r_step = 1`, `N_ε = 1`,
`B_c = m`): `canonicalCoalescingMixingSteps m K = m + 2 * (K + 1)`. -/
theorem canonicalCoalescingMixingSteps_eq (m K : ℕ) :
    canonicalCoalescingMixingSteps m K = m + 2 * (K + 1) := by
  unfold canonicalCoalescingMixingSteps positiveHeightMixingSchedule
    multiStepQuantitativeMixingSteps quantitativeMixingSteps
  ring

/-- Base-point identity for `canonicalCoalescingMixingSteps`: at `(m = 0, K = 0)`, the mixing
schedule equals `2`. -/
theorem canonicalCoalescingMixingSteps_zero_eq_two :
    canonicalCoalescingMixingSteps 0 0 = 2 :=
  rfl

/-- Unconditional lower bound `2 ≤ canonicalCoalescingMixingSteps m K` for all `(m, K)`. -/
theorem two_le_canonicalCoalescingMixingSteps (m K : ℕ) :
    2 ≤ canonicalCoalescingMixingSteps m K := by
  rw [canonicalCoalescingMixingSteps_eq]
  omega

/-- Strict positivity `0 < canonicalCoalescingMixingSteps m K` for all `(m, K)`. -/
theorem pos_canonicalCoalescingMixingSteps (m K : ℕ) :
    0 < canonicalCoalescingMixingSteps m K := by
  have h := two_le_canonicalCoalescingMixingSteps m K
  omega

/-- Marginal per-bit step increment for `canonicalCoalescingMixingSteps`: each additional bit of
target accuracy (`K ↦ K + 1`) adds exactly `2` mixing steps. -/
theorem canonicalCoalescingMixingSteps_succ_K (m K : ℕ) :
    canonicalCoalescingMixingSteps m (K + 1) = canonicalCoalescingMixingSteps m K + 2 := by
  rw [canonicalCoalescingMixingSteps_eq, canonicalCoalescingMixingSteps_eq]
  ring

/-- Exact affine-linear formula for `canonicalSwapRefresh3MixingSteps` (`r_step = 1`, `B_c = 2`):
`canonicalSwapRefresh3MixingSteps N_ε K = 2 * N_ε * (K + 2)`. -/
theorem canonicalSwapRefresh3MixingSteps_eq (N_ε K : ℕ) :
    canonicalSwapRefresh3MixingSteps N_ε K = 2 * N_ε * (K + 2) := by
  unfold canonicalSwapRefresh3MixingSteps positiveHeightMixingSchedule
    multiStepQuantitativeMixingSteps quantitativeMixingSteps
  ring

/-- Exact affine-linear formula for `canonicalLazyRefresh3MixingSteps` (`r_step = 1`, `B_c = 2`):
`canonicalLazyRefresh3MixingSteps N_ε K = 2 * N_ε * (K + 2)`. -/
theorem canonicalLazyRefresh3MixingSteps_eq (N_ε K : ℕ) :
    canonicalLazyRefresh3MixingSteps N_ε K = 2 * N_ε * (K + 2) := by
  unfold canonicalLazyRefresh3MixingSteps positiveHeightMixingSchedule
    multiStepQuantitativeMixingSteps quantitativeMixingSteps
  ring

/-- Strict positivity of `canonicalSwapRefresh3MixingSteps N_ε K` whenever `0 < N_ε`. -/
theorem pos_canonicalSwapRefresh3MixingSteps {N_ε : ℕ} (hN : 0 < N_ε) (K : ℕ) :
    0 < canonicalSwapRefresh3MixingSteps N_ε K := by
  rw [canonicalSwapRefresh3MixingSteps_eq]
  positivity

/-- Strict positivity of `canonicalLazyRefresh3MixingSteps N_ε K` whenever `0 < N_ε`. -/
theorem pos_canonicalLazyRefresh3MixingSteps {N_ε : ℕ} (hN : 0 < N_ε) (K : ℕ) :
    0 < canonicalLazyRefresh3MixingSteps N_ε K := by
  rw [canonicalLazyRefresh3MixingSteps_eq]
  positivity

/-- Marginal per-bit step increment for `canonicalSwapRefresh3MixingSteps`: each additional bit of
target accuracy (`K ↦ K + 1`) adds `2 * N_ε` steps. -/
theorem canonicalSwapRefresh3MixingSteps_succ_K (N_ε K : ℕ) :
    canonicalSwapRefresh3MixingSteps N_ε (K + 1) =
      canonicalSwapRefresh3MixingSteps N_ε K + 2 * N_ε := by
  rw [canonicalSwapRefresh3MixingSteps_eq, canonicalSwapRefresh3MixingSteps_eq]
  ring

/-- Marginal per-bit step increment for `canonicalLazyRefresh3MixingSteps`: each additional bit of
target accuracy (`K ↦ K + 1`) adds `2 * N_ε` steps. -/
theorem canonicalLazyRefresh3MixingSteps_succ_K (N_ε K : ℕ) :
    canonicalLazyRefresh3MixingSteps N_ε (K + 1) =
      canonicalLazyRefresh3MixingSteps N_ε K + 2 * N_ε := by
  rw [canonicalLazyRefresh3MixingSteps_eq, canonicalLazyRefresh3MixingSteps_eq]
  ring

/-- Exact closed-form formula for `rationalRefreshHorizonMixingSteps`:
`rationalRefreshHorizonMixingSteps r_step den B_c K = r_step * den * (B_c + 2 * (K + 1))`. -/
theorem rationalRefreshHorizonMixingSteps_eq (r_step den B_c K : ℕ) :
    rationalRefreshHorizonMixingSteps r_step den B_c K =
      r_step * den * (B_c + 2 * (K + 1)) := by
  unfold rationalRefreshHorizonMixingSteps
  exact positiveHeightMixingSchedule_eq r_step den B_c K

/-- Marginal per-bit step increment for `rationalRefreshHorizonMixingSteps`: increasing `K` to
`K + 1` adds `2 * r_step * den` steps. -/
theorem rationalRefreshHorizonMixingSteps_succ_K (r_step den B_c K : ℕ) :
    rationalRefreshHorizonMixingSteps r_step den B_c (K + 1) =
      rationalRefreshHorizonMixingSteps r_step den B_c K + 2 * r_step * den := by
  unfold rationalRefreshHorizonMixingSteps
  exact positiveHeightMixingSchedule_succ_K r_step den B_c K

/-- Strict positivity of `rationalRefreshHorizonMixingSteps r_step den B_c K` whenever
`0 < r_step` and `0 < den`. -/
theorem pos_rationalRefreshHorizonMixingSteps
    {r_step den : ℕ} (hr : 0 < r_step) (hden : 0 < den) (B_c K : ℕ) :
    0 < rationalRefreshHorizonMixingSteps r_step den B_c K := by
  rw [rationalRefreshHorizonMixingSteps_eq]
  have hBc : 0 < B_c + 2 * (K + 1) := by omega
  exact Nat.mul_pos (Nat.mul_pos hr hden) hBc

/-! ## Part 3: Dedicated `K`-Monotonicity and Joint `(B, N_ε, K)` Cross-Regime Dominance -/

/-! ### 3.1 Canonical Coalescing (`m, K`) Target-Precision Monotonicity -/

theorem canonicalCoalescingMixingSteps_mono_K {m K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    canonicalCoalescingMixingSteps m K₁ ≤ canonicalCoalescingMixingSteps m K₂ :=
  canonicalCoalescingMixingSteps_mono le_rfl hK

theorem canonicalCoalescingCountPrecision_mono_K {m K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    canonicalCoalescingCountPrecision m K₁ ≤ canonicalCoalescingCountPrecision m K₂ :=
  canonicalCoalescingCountPrecision_mono le_rfl hK

theorem canonicalCoalescingAngleBits_mono_K {m K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    canonicalCoalescingAngleBits m K₁ ≤ canonicalCoalescingAngleBits m K₂ :=
  canonicalCoalescingAngleBits_mono le_rfl hK

theorem canonicalCoalescingLogHostScale_mono_K {m K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    canonicalCoalescingLogHostScale m K₁ ≤ canonicalCoalescingLogHostScale m K₂ :=
  canonicalCoalescingLogHostScale_mono le_rfl hK

theorem canonicalCoalescingBivariateScale_mono_K {m K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    canonicalCoalescingBivariateScale m K₁ ≤ canonicalCoalescingBivariateScale m K₂ :=
  canonicalCoalescingBivariateScale_mono le_rfl hK

theorem canonicalCoalescingPrimitiveEnvelope_mono_K
    {n κ m : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    {C_init C_loop K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (canonicalCoalescingPrimitiveEnvelope G lookup D C_init C_loop m K₁).Le
      (canonicalCoalescingPrimitiveEnvelope G lookup D C_init C_loop m K₂) :=
  logarithmicPrimitiveEnvelope_mono_K G lookup D hK

theorem canonicalCoalescingUniversalEnvelope_mono_K
    {C_init C_loop m K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (canonicalCoalescingUniversalEnvelope C_init C_loop m K₁).Le
      (canonicalCoalescingUniversalEnvelope C_init C_loop m K₂) :=
  logarithmicUniversalEnvelope_mono_K hK

theorem canonicalCoalescingPolyEnvelope_mono_K
    {C_init C_loop m K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (canonicalCoalescingPolyEnvelope C_init C_loop m K₁).Le
      (canonicalCoalescingPolyEnvelope C_init C_loop m K₂) :=
  canonicalCoalescingPolyEnvelope_mono le_rfl le_rfl le_rfl hK

theorem canonicalCoalescingAsymptoticEnvelope_mono_K
    {C_init C_loop m K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (canonicalCoalescingAsymptoticEnvelope C_init C_loop m K₁).Le
      (canonicalCoalescingAsymptoticEnvelope C_init C_loop m K₂) :=
  canonicalCoalescingAsymptoticEnvelope_mono le_rfl le_rfl le_rfl hK

theorem canonicalCoalescingBivariateEnvelope_mono_K
    {C_init C_loop m K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (canonicalCoalescingBivariateEnvelope C_init C_loop m K₁).Le
      (canonicalCoalescingBivariateEnvelope C_init C_loop m K₂) :=
  canonicalCoalescingBivariateEnvelope_mono le_rfl le_rfl le_rfl hK

/-! ### 3.2 Canonical 3-State Refresh-Swap (`B, N_ε, K`) Target-Precision Monotonicity -/

theorem canonicalSwapRefresh3MixingSteps_mono_K {N_ε K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    canonicalSwapRefresh3MixingSteps N_ε K₁ ≤ canonicalSwapRefresh3MixingSteps N_ε K₂ :=
  canonicalSwapRefresh3MixingSteps_mono le_rfl hK

theorem canonicalSwapRefresh3CountPrecision_mono_K {N_ε K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    canonicalSwapRefresh3CountPrecision N_ε K₁ ≤ canonicalSwapRefresh3CountPrecision N_ε K₂ :=
  canonicalSwapRefresh3CountPrecision_mono le_rfl hK

theorem canonicalSwapRefresh3AngleBits_mono_K {N_ε K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    canonicalSwapRefresh3AngleBits N_ε K₁ ≤ canonicalSwapRefresh3AngleBits N_ε K₂ :=
  canonicalSwapRefresh3AngleBits_mono le_rfl hK

theorem canonicalSwapRefresh3LogHostScale_mono_K {B N_ε K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    canonicalSwapRefresh3LogHostScale B N_ε K₁ ≤ canonicalSwapRefresh3LogHostScale B N_ε K₂ :=
  canonicalSwapRefresh3LogHostScale_mono le_rfl le_rfl hK

theorem canonicalSwapRefresh3BivariateScale_mono_K {B N_ε K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    canonicalSwapRefresh3BivariateScale B N_ε K₁ ≤ canonicalSwapRefresh3BivariateScale B N_ε K₂ :=
  canonicalSwapRefresh3BivariateScale_mono le_rfl le_rfl hK

theorem canonicalSwapRefresh3PrimitiveEnvelope_mono_K
    {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    {C_init C_loop B N_ε K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (canonicalSwapRefresh3PrimitiveEnvelope G lookup D C_init C_loop B N_ε K₁).Le
      (canonicalSwapRefresh3PrimitiveEnvelope G lookup D C_init C_loop B N_ε K₂) :=
  logarithmicPrimitiveEnvelope_mono_K G lookup D hK

theorem canonicalSwapRefresh3UniversalEnvelope_mono_K
    {C_init C_loop B N_ε K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (canonicalSwapRefresh3UniversalEnvelope C_init C_loop B N_ε K₁).Le
      (canonicalSwapRefresh3UniversalEnvelope C_init C_loop B N_ε K₂) :=
  logarithmicUniversalEnvelope_mono_K hK

theorem canonicalSwapRefresh3PolyEnvelope_mono_K
    {C_init C_loop B N_ε K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (canonicalSwapRefresh3PolyEnvelope C_init C_loop B N_ε K₁).Le
      (canonicalSwapRefresh3PolyEnvelope C_init C_loop B N_ε K₂) :=
  canonicalSwapRefresh3PolyEnvelope_mono le_rfl le_rfl le_rfl le_rfl hK

theorem canonicalSwapRefresh3AsymptoticEnvelope_mono_K
    {C_init C_loop B N_ε K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (canonicalSwapRefresh3AsymptoticEnvelope C_init C_loop B N_ε K₁).Le
      (canonicalSwapRefresh3AsymptoticEnvelope C_init C_loop B N_ε K₂) :=
  canonicalSwapRefresh3AsymptoticEnvelope_mono le_rfl le_rfl le_rfl le_rfl hK

theorem canonicalSwapRefresh3BivariateEnvelope_mono_K
    {C_init C_loop B N_ε K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (canonicalSwapRefresh3BivariateEnvelope C_init C_loop B N_ε K₁).Le
      (canonicalSwapRefresh3BivariateEnvelope C_init C_loop B N_ε K₂) :=
  canonicalSwapRefresh3BivariateEnvelope_mono le_rfl le_rfl le_rfl le_rfl hK

/-! ### 3.3 Canonical 3-State Lazy-Refresh (`B, N_ε, K`) Target-Precision Monotonicity -/

theorem canonicalLazyRefresh3MixingSteps_mono_K {N_ε K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    canonicalLazyRefresh3MixingSteps N_ε K₁ ≤ canonicalLazyRefresh3MixingSteps N_ε K₂ :=
  canonicalLazyRefresh3MixingSteps_mono le_rfl hK

theorem canonicalLazyRefresh3CountPrecision_mono_K {N_ε K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    canonicalLazyRefresh3CountPrecision N_ε K₁ ≤ canonicalLazyRefresh3CountPrecision N_ε K₂ :=
  canonicalLazyRefresh3CountPrecision_mono le_rfl hK

theorem canonicalLazyRefresh3AngleBits_mono_K {N_ε K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    canonicalLazyRefresh3AngleBits N_ε K₁ ≤ canonicalLazyRefresh3AngleBits N_ε K₂ :=
  canonicalLazyRefresh3AngleBits_mono le_rfl hK

theorem canonicalLazyRefresh3LogHostScale_mono_K {B N_ε K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    canonicalLazyRefresh3LogHostScale B N_ε K₁ ≤ canonicalLazyRefresh3LogHostScale B N_ε K₂ :=
  canonicalLazyRefresh3LogHostScale_mono le_rfl le_rfl hK

theorem canonicalLazyRefresh3BivariateScale_mono_K {B N_ε K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    canonicalLazyRefresh3BivariateScale B N_ε K₁ ≤ canonicalLazyRefresh3BivariateScale B N_ε K₂ :=
  canonicalLazyRefresh3BivariateScale_mono le_rfl le_rfl hK

theorem canonicalLazyRefresh3PrimitiveEnvelope_mono_K
    {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    {C_init C_loop B N_ε K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (canonicalLazyRefresh3PrimitiveEnvelope G lookup D C_init C_loop B N_ε K₁).Le
      (canonicalLazyRefresh3PrimitiveEnvelope G lookup D C_init C_loop B N_ε K₂) :=
  canonicalLazyRefresh3PrimitiveEnvelope_mono G lookup D le_rfl le_rfl le_rfl hK

theorem canonicalLazyRefresh3UniversalEnvelope_mono_K
    {C_init C_loop B N_ε K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (canonicalLazyRefresh3UniversalEnvelope C_init C_loop B N_ε K₁).Le
      (canonicalLazyRefresh3UniversalEnvelope C_init C_loop B N_ε K₂) :=
  canonicalLazyRefresh3UniversalEnvelope_mono le_rfl le_rfl le_rfl le_rfl hK

theorem canonicalLazyRefresh3PolyEnvelope_mono_K
    {C_init C_loop B N_ε K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (canonicalLazyRefresh3PolyEnvelope C_init C_loop B N_ε K₁).Le
      (canonicalLazyRefresh3PolyEnvelope C_init C_loop B N_ε K₂) :=
  canonicalLazyRefresh3PolyEnvelope_mono le_rfl le_rfl le_rfl le_rfl hK

theorem canonicalLazyRefresh3AsymptoticEnvelope_mono_K
    {C_init C_loop B N_ε K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (canonicalLazyRefresh3AsymptoticEnvelope C_init C_loop B N_ε K₁).Le
      (canonicalLazyRefresh3AsymptoticEnvelope C_init C_loop B N_ε K₂) :=
  canonicalLazyRefresh3AsymptoticEnvelope_mono le_rfl le_rfl le_rfl le_rfl hK

theorem canonicalLazyRefresh3BivariateEnvelope_mono_K
    {C_init C_loop B N_ε K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (canonicalLazyRefresh3BivariateEnvelope C_init C_loop B N_ε K₁).Le
      (canonicalLazyRefresh3BivariateEnvelope C_init C_loop B N_ε K₂) :=
  canonicalLazyRefresh3BivariateEnvelope_mono le_rfl le_rfl le_rfl le_rfl hK

/-! ### 3.4 Rational Refresh-Horizon (`den = N_ε`) Target-Precision Monotonicity -/

theorem rationalRefreshHorizonMixingSteps_mono_K
    {r_step den B_c K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    rationalRefreshHorizonMixingSteps r_step den B_c K₁ ≤
      rationalRefreshHorizonMixingSteps r_step den B_c K₂ :=
  positiveHeightMixingSchedule_mono_K hK

theorem rationalRefreshHorizonCountPrecision_mono_K
    {p r_step den B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    rationalRefreshHorizonCountPrecision p r_step den B_c B_M K₁ ≤
      rationalRefreshHorizonCountPrecision p r_step den B_c B_M K₂ :=
  registeredScanLogCountPrecision_mono_K hK

theorem rationalRefreshHorizonAngleBits_mono_K
    {p r_step den B_c K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    rationalRefreshHorizonAngleBits p r_step den B_c K₁ ≤
      rationalRefreshHorizonAngleBits p r_step den B_c K₂ :=
  registeredScanLogAngleBits_mono_K hK

theorem rationalRefreshHorizonLogHostScale_mono_K
    {m B R J p r_step den B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    rationalRefreshHorizonLogHostScale m B R J p r_step den B_c B_M K₁ ≤
      rationalRefreshHorizonLogHostScale m B R J p r_step den B_c B_M K₂ :=
  logarithmicHostScalePoly_mono_K hK

theorem rationalRefreshHorizonBivariateScale_mono_K
    {m B R J p r_step den B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    rationalRefreshHorizonBivariateScale m B R J p r_step den B_c B_M K₁ ≤
      rationalRefreshHorizonBivariateScale m B R J p r_step den B_c B_M K₂ :=
  bivariateLogHostScaleBound_mono_K hK

theorem rationalRefreshHorizonPrimitiveEnvelope_mono_K
    {n κ m B R J : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    {C_init C_loop p r_step den B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (rationalRefreshHorizonPrimitiveEnvelope m B R J G lookup D
        C_init C_loop p r_step den B_c B_M K₁).Le
      (rationalRefreshHorizonPrimitiveEnvelope m B R J G lookup D
        C_init C_loop p r_step den B_c B_M K₂) :=
  logarithmicPrimitiveEnvelope_mono_K G lookup D hK

theorem rationalRefreshHorizonUniversalEnvelope_mono_K
    {m B R J C_init C_loop p r_step den B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (rationalRefreshHorizonUniversalEnvelope m B R J C_init C_loop p r_step den B_c B_M K₁).Le
      (rationalRefreshHorizonUniversalEnvelope m B R J C_init C_loop p r_step den B_c B_M K₂) :=
  logarithmicUniversalEnvelope_mono_K hK

theorem rationalRefreshHorizonPolyEnvelope_mono_K
    {m B R J C_init C_loop p r_step den B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (rationalRefreshHorizonPolyEnvelope m B R J C_init C_loop p r_step den B_c B_M K₁).Le
      (rationalRefreshHorizonPolyEnvelope m B R J C_init C_loop p r_step den B_c B_M K₂) :=
  logarithmicExecutionPolyEnvelope_mono_K hK

theorem rationalRefreshHorizonAsymptoticEnvelope_mono_K
    {m B R J C_init C_loop p r_step den B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (rationalRefreshHorizonAsymptoticEnvelope m B R J C_init C_loop p r_step den B_c B_M K₁).Le
      (rationalRefreshHorizonAsymptoticEnvelope m B R J C_init C_loop p r_step den B_c B_M K₂) :=
  asymptoticLogHostScaleEnvelope_mono_K hK

theorem rationalRefreshHorizonBivariateEnvelope_mono_K
    {m B R J C_init C_loop p r_step den B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (rationalRefreshHorizonBivariateEnvelope m B R J C_init C_loop p r_step den B_c B_M K₁).Le
      (rationalRefreshHorizonBivariateEnvelope m B R J C_init C_loop p r_step den B_c B_M K₂) :=
  bivariateLogDegreeEnvelope_mono_K hK

/-! ### 3.5 Joint `(B, N_ε, K)` Cross-Regime Dominance (`SwapRefresh3 ≤ LazyRefresh3`) -/

/-- Joint cross-regime dominance from the 3-state refresh-swap family (`R = 2, p = 1`) at
`(C_init₁, C_loop₁, B₁, N₁, K₁)` to the 3-state lazy-refresh family (`R = 3, p = 2`) at
`(C_init₂, C_loop₂, B₂, N₂, K₂)` whenever `C_init₁ ≤ C_init₂`, `C_loop₁ ≤ C_loop₂`, `B₁ ≤ B₂`,
`N₁ ≤ N₂`, and `K₁ ≤ K₂`. -/
theorem canonicalSwapRefresh3_le_lazyRefresh3_of_le
    {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G_swap : GrandRepresentation S κ)
    (lookup_swap : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
    (D_swap : GrandNumericalFields n κ)
    {C_init₁ C_init₂ C_loop₁ C_loop₂ B₁ B₂ N₁ N₂ K₁ K₂ : ℕ}
    (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂)
    (hB : B₁ ≤ B₂) (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂) :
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
      (canonicalLazyRefresh3BivariateEnvelope C_init₂ C_loop₂ B₂ N₂ K₂) := by
  have hUniv :
      (canonicalSwapRefresh3UniversalEnvelope C_init₁ C_loop₁ B₁ N₁ K₁).Le
        (canonicalLazyRefresh3UniversalEnvelope C_init₂ C_loop₂ B₂ N₂ K₂) :=
    (canonicalSwapRefresh3UniversalEnvelope_le_lazyRefresh3 C_init₁ C_loop₁ B₁ N₁ K₁).trans
      (canonicalLazyRefresh3UniversalEnvelope_mono hCi hCl hB hN hK)
  have hPrimUniv :
      (canonicalSwapRefresh3PrimitiveEnvelope G_swap lookup_swap D_swap C_init₁ C_loop₁ B₁ N₁ K₁).Le
        (canonicalLazyRefresh3UniversalEnvelope C_init₂ C_loop₂ B₂ N₂ K₂) :=
    (canonicalSwapRefresh3PrimitiveEnvelope_le_lazyRefresh3Universal
      G_swap lookup_swap D_swap C_init₁ C_loop₁ B₁ N₁ K₁).trans
      (canonicalLazyRefresh3UniversalEnvelope_mono hCi hCl hB hN hK)
  exact ⟨(canonicalSwapRefresh3MixingSteps_le_lazyRefresh3 N₁ K₁).trans
      (canonicalLazyRefresh3MixingSteps_mono hN hK),
    (canonicalSwapRefresh3CountPrecision_le_lazyRefresh3 N₁ K₁).trans
      (canonicalLazyRefresh3CountPrecision_mono hN hK),
    (canonicalSwapRefresh3AngleBits_le_lazyRefresh3 N₁ K₁).trans
      (canonicalLazyRefresh3AngleBits_mono hN hK),
    (canonicalSwapRefresh3LogHostScale_le_lazyRefresh3 B₁ N₁ K₁).trans
      (canonicalLazyRefresh3LogHostScale_mono hB hN hK),
    (canonicalSwapRefresh3BivariateScale_le_lazyRefresh3 B₁ N₁ K₁).trans
      (canonicalLazyRefresh3BivariateScale_mono hB hN hK),
    hUniv,
    hPrimUniv,
    (canonicalSwapRefresh3PolyEnvelope_le_lazyRefresh3 C_init₁ C_loop₁ B₁ N₁ K₁).trans
      (canonicalLazyRefresh3PolyEnvelope_mono hCi hCl hB hN hK),
    (canonicalSwapRefresh3AsymptoticEnvelope_le_lazyRefresh3 C_init₁ C_loop₁ B₁ N₁ K₁).trans
      (canonicalLazyRefresh3AsymptoticEnvelope_mono hCi hCl hB hN hK),
    (canonicalSwapRefresh3BivariateEnvelope_le_lazyRefresh3 C_init₁ C_loop₁ B₁ N₁ K₁).trans
      (canonicalLazyRefresh3BivariateEnvelope_mono hCi hCl hB hN hK)⟩

/-! ## Part 4: Master Precision-to-Gate-and-Bit-Cost Scaling Synthesis -/

/-- Master synthesis theorem uniting:
1. Exact affine-linear mixing-horizon formulas and marginal per-bit step increments (`K ↦ K + 1`)
   for `canonicalCoalescingMixingSteps`, `canonicalSwapRefresh3MixingSteps`,
   `canonicalLazyRefresh3MixingSteps`, and `rationalRefreshHorizonMixingSteps`,
2. Strict marginal per-bit growth of dyadic count precision (`+ 3` bits per target bit `K`) and
   rotation-angle bit-width (`+ 1` bit per target bit `K`),
3. The five-level cross-precision envelope domination chain (`K₁ ≤ K₂`), and
4. Joint `(C_init, C_loop, B, N_ε, K)` cross-regime dominance from `SwapRefresh3` (`R = 2, p = 1`)
   to `LazyRefresh3` (`R = 3, p = 2`). -/
theorem grandDAG_precision_to_gate_and_bit_cost_master_synthesis :
    -- (I) Closed-form horizon identities and marginal per-bit step increments
    (∀ (m N_ε r_step den B_c K : ℕ),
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
    -- (II) Strict marginal per-bit growth of count precision (+3 bits) and angle bits (+1 bit)
    (∀ (p r_step N_ε B_c B_M K : ℕ),
      registeredScanLogCountPrecision p r_step N_ε B_c B_M K + 3 ≤
        registeredScanLogCountPrecision p r_step N_ε B_c B_M (K + 1) ∧
      registeredScanLogAngleBits p r_step N_ε B_c K + 1 ≤
        registeredScanLogAngleBits p r_step N_ε B_c (K + 1)) ∧
    -- (III) Five-level cross-precision (K₁ ≤ K₂) domination chain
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
    -- (IV) Joint (C_init, C_loop, B, N_ε, K) cross-regime dominance SwapRefresh3 ≤ LazyRefresh3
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
        (canonicalLazyRefresh3BivariateEnvelope C_init₂ C_loop₂ B₂ N₂ K₂)) := by
  refine ⟨fun m N_ε r_step den B_c K =>
      ⟨canonicalCoalescingMixingSteps_eq m K,
       canonicalCoalescingMixingSteps_succ_K m K,
       canonicalSwapRefresh3MixingSteps_eq N_ε K,
       canonicalSwapRefresh3MixingSteps_succ_K N_ε K,
       canonicalLazyRefresh3MixingSteps_eq N_ε K,
       canonicalLazyRefresh3MixingSteps_succ_K N_ε K,
       rationalRefreshHorizonMixingSteps_eq r_step den B_c K,
       rationalRefreshHorizonMixingSteps_succ_K r_step den B_c K⟩,
    fun p r_step N_ε B_c B_M K =>
      ⟨registeredScanLogCountPrecision_add_three_le_succ_K p r_step N_ε B_c B_M K,
       registeredScanLogAngleBits_add_one_le_succ_K p r_step N_ε B_c K⟩,
    fun m B R J G lookup D C_init C_loop p r_step N_ε B_c B_M K₁ K₂ hK hcap => ?_,
    fun G_swap lookup_swap D_swap C_init₁ C_init₂ C_loop₁ C_loop₂ B₁ B₂ N₁ N₂ K₁ K₂
        hCi hCl hB hN hK => ?_⟩
  · have hChain := logarithmic_five_level_cross_precision_chain
      m B R J G lookup D C_init C_loop p r_step N_ε B_c B_M hK hcap
    exact ⟨hChain.1, hChain.2.2.2.2.1, hChain.2.2.2.2.2.2.2⟩
  · have hCross := canonicalSwapRefresh3_le_lazyRefresh3_of_le
      G_swap lookup_swap D_swap hCi hCl hB hN hK
    exact ⟨hCross.2.2.2.2.2.2.1, hCross.2.2.2.2.2.2.2.2.2⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGPrecisionToGateAndBitCostBridge

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGPrecisionToGateAndBitCostBridge
  (positiveHeightMixingSchedule_mono_K
   multiStepTrajectoryCompilationPrecision_mono_K
   registeredScanLogCountPrecision_mono_K
   registeredScanLogAngleBits_mono_K
   registeredScanLogCountPrecision_add_three_le_succ_K
   registeredScanLogAngleBits_add_one_le_succ_K
   logarithmicHostScalePoly_mono_K
   bivariateLogHostScaleBound_mono_K
   logarithmicPrimitiveEnvelope_mono_K
   logarithmicUniversalEnvelope_mono_K
   logarithmicExecutionPolyEnvelope_mono_K
   asymptoticLogHostScaleEnvelope_mono_K
   bivariateLogDegreeEnvelope_mono_K
   logarithmic_five_level_cross_precision_chain
   positiveHeightMixingSchedule_eq
   positiveHeightMixingSchedule_succ_K
   canonicalCoalescingMixingSteps_eq
   canonicalCoalescingMixingSteps_zero_eq_two
   two_le_canonicalCoalescingMixingSteps
   pos_canonicalCoalescingMixingSteps
   canonicalCoalescingMixingSteps_succ_K
   canonicalSwapRefresh3MixingSteps_eq
   canonicalLazyRefresh3MixingSteps_eq
   pos_canonicalSwapRefresh3MixingSteps
   pos_canonicalLazyRefresh3MixingSteps
   canonicalSwapRefresh3MixingSteps_succ_K
   canonicalLazyRefresh3MixingSteps_succ_K
   rationalRefreshHorizonMixingSteps_eq
   rationalRefreshHorizonMixingSteps_succ_K
   pos_rationalRefreshHorizonMixingSteps
   canonicalCoalescingMixingSteps_mono_K
   canonicalCoalescingCountPrecision_mono_K
   canonicalCoalescingAngleBits_mono_K
   canonicalCoalescingLogHostScale_mono_K
   canonicalCoalescingBivariateScale_mono_K
   canonicalCoalescingPrimitiveEnvelope_mono_K
   canonicalCoalescingUniversalEnvelope_mono_K
   canonicalCoalescingPolyEnvelope_mono_K
   canonicalCoalescingAsymptoticEnvelope_mono_K
   canonicalCoalescingBivariateEnvelope_mono_K
   canonicalSwapRefresh3MixingSteps_mono_K
   canonicalSwapRefresh3CountPrecision_mono_K
   canonicalSwapRefresh3AngleBits_mono_K
   canonicalSwapRefresh3LogHostScale_mono_K
   canonicalSwapRefresh3BivariateScale_mono_K
   canonicalSwapRefresh3PrimitiveEnvelope_mono_K
   canonicalSwapRefresh3UniversalEnvelope_mono_K
   canonicalSwapRefresh3PolyEnvelope_mono_K
   canonicalSwapRefresh3AsymptoticEnvelope_mono_K
   canonicalSwapRefresh3BivariateEnvelope_mono_K
   canonicalLazyRefresh3MixingSteps_mono_K
   canonicalLazyRefresh3CountPrecision_mono_K
   canonicalLazyRefresh3AngleBits_mono_K
   canonicalLazyRefresh3LogHostScale_mono_K
   canonicalLazyRefresh3BivariateScale_mono_K
   canonicalLazyRefresh3PrimitiveEnvelope_mono_K
   canonicalLazyRefresh3UniversalEnvelope_mono_K
   canonicalLazyRefresh3PolyEnvelope_mono_K
   canonicalLazyRefresh3AsymptoticEnvelope_mono_K
   canonicalLazyRefresh3BivariateEnvelope_mono_K
   rationalRefreshHorizonMixingSteps_mono_K
   rationalRefreshHorizonCountPrecision_mono_K
   rationalRefreshHorizonAngleBits_mono_K
   rationalRefreshHorizonLogHostScale_mono_K
   rationalRefreshHorizonBivariateScale_mono_K
   rationalRefreshHorizonPrimitiveEnvelope_mono_K
   rationalRefreshHorizonUniversalEnvelope_mono_K
   rationalRefreshHorizonPolyEnvelope_mono_K
   rationalRefreshHorizonAsymptoticEnvelope_mono_K
   rationalRefreshHorizonBivariateEnvelope_mono_K
   canonicalSwapRefresh3_le_lazyRefresh3_of_le
   grandDAG_precision_to_gate_and_bit_cost_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGPrecisionToGateAndBitCostBridge
  (positiveHeightMixingSchedule_mono_K
   multiStepTrajectoryCompilationPrecision_mono_K
   registeredScanLogCountPrecision_mono_K
   registeredScanLogAngleBits_mono_K
   registeredScanLogCountPrecision_add_three_le_succ_K
   registeredScanLogAngleBits_add_one_le_succ_K
   logarithmicHostScalePoly_mono_K
   bivariateLogHostScaleBound_mono_K
   logarithmicPrimitiveEnvelope_mono_K
   logarithmicUniversalEnvelope_mono_K
   logarithmicExecutionPolyEnvelope_mono_K
   asymptoticLogHostScaleEnvelope_mono_K
   bivariateLogDegreeEnvelope_mono_K
   logarithmic_five_level_cross_precision_chain
   positiveHeightMixingSchedule_eq
   positiveHeightMixingSchedule_succ_K
   canonicalCoalescingMixingSteps_eq
   canonicalCoalescingMixingSteps_zero_eq_two
   two_le_canonicalCoalescingMixingSteps
   pos_canonicalCoalescingMixingSteps
   canonicalCoalescingMixingSteps_succ_K
   canonicalSwapRefresh3MixingSteps_eq
   canonicalLazyRefresh3MixingSteps_eq
   pos_canonicalSwapRefresh3MixingSteps
   pos_canonicalLazyRefresh3MixingSteps
   canonicalSwapRefresh3MixingSteps_succ_K
   canonicalLazyRefresh3MixingSteps_succ_K
   rationalRefreshHorizonMixingSteps_eq
   rationalRefreshHorizonMixingSteps_succ_K
   pos_rationalRefreshHorizonMixingSteps
   canonicalCoalescingMixingSteps_mono_K
   canonicalCoalescingCountPrecision_mono_K
   canonicalCoalescingAngleBits_mono_K
   canonicalCoalescingLogHostScale_mono_K
   canonicalCoalescingBivariateScale_mono_K
   canonicalCoalescingPrimitiveEnvelope_mono_K
   canonicalCoalescingUniversalEnvelope_mono_K
   canonicalCoalescingPolyEnvelope_mono_K
   canonicalCoalescingAsymptoticEnvelope_mono_K
   canonicalCoalescingBivariateEnvelope_mono_K
   canonicalSwapRefresh3MixingSteps_mono_K
   canonicalSwapRefresh3CountPrecision_mono_K
   canonicalSwapRefresh3AngleBits_mono_K
   canonicalSwapRefresh3LogHostScale_mono_K
   canonicalSwapRefresh3BivariateScale_mono_K
   canonicalSwapRefresh3PrimitiveEnvelope_mono_K
   canonicalSwapRefresh3UniversalEnvelope_mono_K
   canonicalSwapRefresh3PolyEnvelope_mono_K
   canonicalSwapRefresh3AsymptoticEnvelope_mono_K
   canonicalSwapRefresh3BivariateEnvelope_mono_K
   canonicalLazyRefresh3MixingSteps_mono_K
   canonicalLazyRefresh3CountPrecision_mono_K
   canonicalLazyRefresh3AngleBits_mono_K
   canonicalLazyRefresh3LogHostScale_mono_K
   canonicalLazyRefresh3BivariateScale_mono_K
   canonicalLazyRefresh3PrimitiveEnvelope_mono_K
   canonicalLazyRefresh3UniversalEnvelope_mono_K
   canonicalLazyRefresh3PolyEnvelope_mono_K
   canonicalLazyRefresh3AsymptoticEnvelope_mono_K
   canonicalLazyRefresh3BivariateEnvelope_mono_K
   rationalRefreshHorizonMixingSteps_mono_K
   rationalRefreshHorizonCountPrecision_mono_K
   rationalRefreshHorizonAngleBits_mono_K
   rationalRefreshHorizonLogHostScale_mono_K
   rationalRefreshHorizonBivariateScale_mono_K
   rationalRefreshHorizonPrimitiveEnvelope_mono_K
   rationalRefreshHorizonUniversalEnvelope_mono_K
   rationalRefreshHorizonPolyEnvelope_mono_K
   rationalRefreshHorizonAsymptoticEnvelope_mono_K
   rationalRefreshHorizonBivariateEnvelope_mono_K
   canonicalSwapRefresh3_le_lazyRefresh3_of_le
   grandDAG_precision_to_gate_and_bit_cost_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGPrecisionToGateAndBitCostBridge
  (positiveHeightMixingSchedule_mono_K
   multiStepTrajectoryCompilationPrecision_mono_K
   registeredScanLogCountPrecision_mono_K
   registeredScanLogAngleBits_mono_K
   registeredScanLogCountPrecision_add_three_le_succ_K
   registeredScanLogAngleBits_add_one_le_succ_K
   logarithmicHostScalePoly_mono_K
   bivariateLogHostScaleBound_mono_K
   logarithmicPrimitiveEnvelope_mono_K
   logarithmicUniversalEnvelope_mono_K
   logarithmicExecutionPolyEnvelope_mono_K
   asymptoticLogHostScaleEnvelope_mono_K
   bivariateLogDegreeEnvelope_mono_K
   logarithmic_five_level_cross_precision_chain
   positiveHeightMixingSchedule_eq
   positiveHeightMixingSchedule_succ_K
   canonicalCoalescingMixingSteps_eq
   canonicalCoalescingMixingSteps_zero_eq_two
   two_le_canonicalCoalescingMixingSteps
   pos_canonicalCoalescingMixingSteps
   canonicalCoalescingMixingSteps_succ_K
   canonicalSwapRefresh3MixingSteps_eq
   canonicalLazyRefresh3MixingSteps_eq
   pos_canonicalSwapRefresh3MixingSteps
   pos_canonicalLazyRefresh3MixingSteps
   canonicalSwapRefresh3MixingSteps_succ_K
   canonicalLazyRefresh3MixingSteps_succ_K
   rationalRefreshHorizonMixingSteps_eq
   rationalRefreshHorizonMixingSteps_succ_K
   pos_rationalRefreshHorizonMixingSteps
   canonicalCoalescingMixingSteps_mono_K
   canonicalCoalescingCountPrecision_mono_K
   canonicalCoalescingAngleBits_mono_K
   canonicalCoalescingLogHostScale_mono_K
   canonicalCoalescingBivariateScale_mono_K
   canonicalCoalescingPrimitiveEnvelope_mono_K
   canonicalCoalescingUniversalEnvelope_mono_K
   canonicalCoalescingPolyEnvelope_mono_K
   canonicalCoalescingAsymptoticEnvelope_mono_K
   canonicalCoalescingBivariateEnvelope_mono_K
   canonicalSwapRefresh3MixingSteps_mono_K
   canonicalSwapRefresh3CountPrecision_mono_K
   canonicalSwapRefresh3AngleBits_mono_K
   canonicalSwapRefresh3LogHostScale_mono_K
   canonicalSwapRefresh3BivariateScale_mono_K
   canonicalSwapRefresh3PrimitiveEnvelope_mono_K
   canonicalSwapRefresh3UniversalEnvelope_mono_K
   canonicalSwapRefresh3PolyEnvelope_mono_K
   canonicalSwapRefresh3AsymptoticEnvelope_mono_K
   canonicalSwapRefresh3BivariateEnvelope_mono_K
   canonicalLazyRefresh3MixingSteps_mono_K
   canonicalLazyRefresh3CountPrecision_mono_K
   canonicalLazyRefresh3AngleBits_mono_K
   canonicalLazyRefresh3LogHostScale_mono_K
   canonicalLazyRefresh3BivariateScale_mono_K
   canonicalLazyRefresh3PrimitiveEnvelope_mono_K
   canonicalLazyRefresh3UniversalEnvelope_mono_K
   canonicalLazyRefresh3PolyEnvelope_mono_K
   canonicalLazyRefresh3AsymptoticEnvelope_mono_K
   canonicalLazyRefresh3BivariateEnvelope_mono_K
   rationalRefreshHorizonMixingSteps_mono_K
   rationalRefreshHorizonCountPrecision_mono_K
   rationalRefreshHorizonAngleBits_mono_K
   rationalRefreshHorizonLogHostScale_mono_K
   rationalRefreshHorizonBivariateScale_mono_K
   rationalRefreshHorizonPrimitiveEnvelope_mono_K
   rationalRefreshHorizonUniversalEnvelope_mono_K
   rationalRefreshHorizonPolyEnvelope_mono_K
   rationalRefreshHorizonAsymptoticEnvelope_mono_K
   rationalRefreshHorizonBivariateEnvelope_mono_K
   canonicalSwapRefresh3_le_lazyRefresh3_of_le
   grandDAG_precision_to_gate_and_bit_cost_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
