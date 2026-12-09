import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGTwoWayMixtureAndConvexScheduleLedger
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGPrecisionToGateAndBitCostBridge
set_option backward.isDefEq.respectTransparency false
/-!
# Cesàro Horizon Sample Counts, Total Per-Slot Bit-Width Budgets, and Subtrajectory Uniform Horizon Dominance

This module establishes:

1. **Part 1 — Closed-Form `d`-Fold Convex-Mixture Horizon & Cesàro Sample Count Identities**:
   - Proves `iteratedConvexMixtureMixingSteps_eq` (`r_step * N_ε * (B_c + 2 * (K + 1))`) and
     `iteratedConvexMixtureMixingSteps_succ_K` (`+ 2 * r_step * N_ε`).
   - Defines `iteratedConvexMixtureCesaroSampleCount (r_step N_ε B_c K : ℕ) :=
     iteratedConvexMixtureMixingSteps r_step N_ε B_c K + 1`, the exact number of trajectory
     lengths `s ∈ {0, ..., j_mix}` averaged by `cesaroLift` / `compiledCesaroChannel`.
   - Proves `iteratedConvexMixtureCesaroSampleCount_eq`,
     `iteratedConvexMixtureCesaroSampleCount_succ_K`,
     `pos_iteratedConvexMixtureCesaroSampleCount`,
     `iteratedConvexMixtureCesaroSampleCount_mono_K`, and
     `iteratedConvexMixtureCesaroSampleCount_mono_N_ε`.

2. **Part 2 — Total Per-Slot Bit-Width Budget (`iteratedConvexMixtureTotalBitWidth`) & Two-Sided
   Marginal Sandwich Bounds**:
   - Proves `nat_size_succ_le : Nat.size (n + 1) ≤ Nat.size n + 1` and
     `iteratedConvexMixtureAngleBits_le_succ_d_add_one : b(d + 1) ≤ b(d) + 1`.
   - Defines `iteratedConvexMixtureTotalBitWidth (p d r_step N_ε B_c B_M K : ℕ) :=
     iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K +
     iteratedConvexMixtureAngleBits p d r_step N_ε B_c K`.
   - Proves the two-sided marginal per-mixture-bit sandwich
     `W(d) + 1 ≤ W(d + 1) ≤ W(d) + 2`
     (`iteratedConvexMixtureTotalBitWidth_add_one_le_succ_d` and
      `iteratedConvexMixtureTotalBitWidth_le_succ_d_add_two`), the per-accuracy-bit growth bound
     `W(d, K) + 4 ≤ W(d, K + 1)` (`iteratedConvexMixtureTotalBitWidth_add_four_le_succ_K`), and
     monotonicity in `d` and `K`.
   - Defines `canonicalCoalescingTotalBitWidth`, `canonicalSwapRefresh3TotalBitWidth`, and
     `canonicalLazyRefresh3TotalBitWidth`, proving `d = 1` / `d = 2` unification (`rfl`) and the
     two-sided sandwich `canonicalSwapRefresh3TotalBitWidth + 1 ≤ canonicalLazyRefresh3TotalBitWidth ≤
     canonicalSwapRefresh3TotalBitWidth + 2`.

3. **Part 3 — Cesàro Subtrajectory Uniform Horizon Dominance Across All 5 Complexity Levels**:
   - Defines the five step-`s` subtrajectory envelopes (`iteratedConvexMixtureSubtrajectory*Envelope`)
     compiled at the horizon precision `(k_mix, b_mix)` for any intermediate trajectory length
     `s ≤ iteratedConvexMixtureMixingSteps r_step N_ε B_c K` in a Cesàro average.
   - Proves that for every `s ≤ iteratedConvexMixtureMixingSteps r_step N_ε B_c K`, each of the
     five subtrajectory envelopes is componentwise dominated by the corresponding horizon envelope
     (`subtrajectory_le_iteratedConvexMixturePrimitiveEnvelope`,
      `subtrajectory_le_iteratedConvexMixtureUniversalEnvelope`,
      `subtrajectory_le_iteratedConvexMixturePolyEnvelope`,
      `subtrajectory_le_iteratedConvexMixtureAsymptoticEnvelope`,
      `subtrajectory_le_iteratedConvexMixtureBivariateEnvelope`), and combines them with the
     five-level horizon chain into `subtrajectory_five_level_horizon_dominance`.

4. **Part 4 — Master Synthesis Theorem
   (`grandDAG_cesaro_horizon_and_total_bit_budget_master_synthesis`)**:
   - Unites the closed-form Cesàro sample-count identities, the two-sided per-mixture-bit and
     per-accuracy-bit total bit-width bounds, the canonical 3-state refresh vs. lazy-refresh
     total bit-width sandwich, and the five-level Cesàro subtrajectory horizon dominance chain.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCesaroHorizonAndTotalBitBudget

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
open DyadicPattern
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Closed-Form `d`-Fold Convex-Mixture Horizon & Cesàro Sample Count Identities -/

/-- Exact closed-form formula for `iteratedConvexMixtureMixingSteps`:
`iteratedConvexMixtureMixingSteps r_step N_ε B_c K = r_step * N_ε * (B_c + 2 * (K + 1))`. -/
theorem iteratedConvexMixtureMixingSteps_eq (r_step N_ε B_c K : ℕ) :
    iteratedConvexMixtureMixingSteps r_step N_ε B_c K =
      r_step * N_ε * (B_c + 2 * (K + 1)) :=
  positiveHeightMixingSchedule_eq r_step N_ε B_c K

/-- Marginal per-accuracy-bit step increment for `iteratedConvexMixtureMixingSteps`:
increasing `K` to `K + 1` adds `2 * r_step * N_ε` steps. -/
theorem iteratedConvexMixtureMixingSteps_succ_K (r_step N_ε B_c K : ℕ) :
    iteratedConvexMixtureMixingSteps r_step N_ε B_c (K + 1) =
      iteratedConvexMixtureMixingSteps r_step N_ε B_c K + 2 * r_step * N_ε :=
  positiveHeightMixingSchedule_succ_K r_step N_ε B_c K

/-- Monotonicity of `iteratedConvexMixtureMixingSteps` in the inverse contraction rate `N_ε`. -/
theorem iteratedConvexMixtureMixingSteps_mono_N_ε
    {r_step N₁ N₂ B_c K : ℕ} (hN : N₁ ≤ N₂) :
    iteratedConvexMixtureMixingSteps r_step N₁ B_c K ≤
      iteratedConvexMixtureMixingSteps r_step N₂ B_c K :=
  positiveHeightMixingSchedule_mono le_rfl hN le_rfl le_rfl

/-- Number of trajectory lengths `s ∈ {0, ..., j_mix}` averaged by `cesaroLift` /
`compiledCesaroChannel` at mixing horizon `j_mix = iteratedConvexMixtureMixingSteps r_step N_ε B_c K`. -/
def iteratedConvexMixtureCesaroSampleCount (r_step N_ε B_c K : ℕ) : ℕ :=
  iteratedConvexMixtureMixingSteps r_step N_ε B_c K + 1

/-- Exact closed-form formula for `iteratedConvexMixtureCesaroSampleCount`:
`r_step * N_ε * (B_c + 2 * (K + 1)) + 1`. -/
theorem iteratedConvexMixtureCesaroSampleCount_eq (r_step N_ε B_c K : ℕ) :
    iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K =
      r_step * N_ε * (B_c + 2 * (K + 1)) + 1 := by
  unfold iteratedConvexMixtureCesaroSampleCount
  rw [iteratedConvexMixtureMixingSteps_eq]

/-- Marginal per-accuracy-bit increment of `iteratedConvexMixtureCesaroSampleCount`:
increasing `K` to `K + 1` adds `2 * r_step * N_ε` Cesàro sample trajectories. -/
theorem iteratedConvexMixtureCesaroSampleCount_succ_K (r_step N_ε B_c K : ℕ) :
    iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c (K + 1) =
      iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K + 2 * r_step * N_ε := by
  unfold iteratedConvexMixtureCesaroSampleCount
  rw [iteratedConvexMixtureMixingSteps_succ_K]
  omega

/-- Strict positivity of `iteratedConvexMixtureCesaroSampleCount` for all parameters. -/
theorem pos_iteratedConvexMixtureCesaroSampleCount (r_step N_ε B_c K : ℕ) :
    0 < iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K :=
  Nat.succ_pos _

/-- Target-precision (`K₁ ≤ K₂`) monotonicity of `iteratedConvexMixtureCesaroSampleCount`. -/
theorem iteratedConvexMixtureCesaroSampleCount_mono_K
    {r_step N_ε B_c K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K₁ ≤
      iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K₂ :=
  Nat.add_le_add_right (iteratedConvexMixtureMixingSteps_mono_K hK) 1

/-- Inverse-rate (`N₁ ≤ N₂`) monotonicity of `iteratedConvexMixtureCesaroSampleCount`. -/
theorem iteratedConvexMixtureCesaroSampleCount_mono_N_ε
    {r_step N₁ N₂ B_c K : ℕ} (hN : N₁ ≤ N₂) :
    iteratedConvexMixtureCesaroSampleCount r_step N₁ B_c K ≤
      iteratedConvexMixtureCesaroSampleCount r_step N₂ B_c K :=
  Nat.add_le_add_right (iteratedConvexMixtureMixingSteps_mono_N_ε hN) 1

/-! ## Part 2: Total Per-Slot Bit-Width Budget (`iteratedConvexMixtureTotalBitWidth`) -/

/-- For any natural number `n`, incrementing `n` by `1` increases `Nat.size` by at most `1`. -/
theorem nat_size_succ_le (n : ℕ) : Nat.size (n + 1) ≤ Nat.size n + 1 := by
  rw [Nat.size_le]
  have hlt : n < 2 ^ Nat.size n := Nat.lt_size_self n
  have h1 : 1 ≤ 2 ^ Nat.size n := Nat.one_le_two_pow
  rw [Nat.pow_succ]
  omega

/-- Adding one binary convex-mixture bit (`d ↦ d + 1`) increases `iteratedConvexMixtureAngleBits`
by at most `1` bit. -/
theorem iteratedConvexMixtureAngleBits_le_succ_d_add_one
    (p d r_step N_ε B_c K : ℕ) :
    iteratedConvexMixtureAngleBits p (d + 1) r_step N_ε B_c K ≤
      iteratedConvexMixtureAngleBits p d r_step N_ε B_c K + 1 := by
  have heq : p + (d + 1) + 1 = (p + d + 1) + 1 := by omega
  have hsize : Nat.size (p + (d + 1) + 1) ≤ Nat.size (p + d + 1) + 1 := by
    rw [heq]
    exact nat_size_succ_le (p + d + 1)
  dsimp only [iteratedConvexMixtureAngleBits, registeredScanLogAngleBits]
  omega

/-- Total per-slot precision + angle bit-width `k(d, K) + b(d, K)` for a `d`-fold convex-mixture
seed extension. -/
def iteratedConvexMixtureTotalBitWidth (p d r_step N_ε B_c B_M K : ℕ) : ℕ :=
  iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K +
    iteratedConvexMixtureAngleBits p d r_step N_ε B_c K

/-- Strict positivity of `iteratedConvexMixtureTotalBitWidth`. -/
theorem pos_iteratedConvexMixtureTotalBitWidth (p d r_step N_ε B_c B_M K : ℕ) :
    0 < iteratedConvexMixtureTotalBitWidth p d r_step N_ε B_c B_M K := by
  have hb := pos_iteratedConvexMixtureAngleBits p d r_step N_ε B_c K
  dsimp only [iteratedConvexMixtureTotalBitWidth]
  omega

/-- Zero-extension (`d = 0`) identity for `iteratedConvexMixtureTotalBitWidth`. -/
theorem iteratedConvexMixtureTotalBitWidth_zero (p r_step N_ε B_c B_M K : ℕ) :
    iteratedConvexMixtureTotalBitWidth p 0 r_step N_ε B_c B_M K =
      registeredScanLogCountPrecision p r_step N_ε B_c B_M K +
        registeredScanLogAngleBits p r_step N_ε B_c K :=
  rfl

/-- Lower marginal bound per convex-mixture bit (`d ↦ d + 1`): adding one mixture bit increases
`iteratedConvexMixtureTotalBitWidth` by at least `1` bit. -/
theorem iteratedConvexMixtureTotalBitWidth_add_one_le_succ_d
    (p d r_step N_ε B_c B_M K : ℕ) :
    iteratedConvexMixtureTotalBitWidth p d r_step N_ε B_c B_M K + 1 ≤
      iteratedConvexMixtureTotalBitWidth p (d + 1) r_step N_ε B_c B_M K := by
  have hk := iteratedConvexMixtureCountPrecision_succ_d p d r_step N_ε B_c B_M K
  have hb := iteratedConvexMixtureAngleBits_le_succ_d p d r_step N_ε B_c K
  dsimp only [iteratedConvexMixtureTotalBitWidth]
  omega

/-- Upper marginal bound per convex-mixture bit (`d ↦ d + 1`): adding one mixture bit increases
`iteratedConvexMixtureTotalBitWidth` by at most `2` bits. -/
theorem iteratedConvexMixtureTotalBitWidth_le_succ_d_add_two
    (p d r_step N_ε B_c B_M K : ℕ) :
    iteratedConvexMixtureTotalBitWidth p (d + 1) r_step N_ε B_c B_M K ≤
      iteratedConvexMixtureTotalBitWidth p d r_step N_ε B_c B_M K + 2 := by
  have hk := iteratedConvexMixtureCountPrecision_succ_d p d r_step N_ε B_c B_M K
  have hb := iteratedConvexMixtureAngleBits_le_succ_d_add_one p d r_step N_ε B_c K
  dsimp only [iteratedConvexMixtureTotalBitWidth]
  omega

/-- Strict marginal per-accuracy-bit growth (`K ↦ K + 1`): each additional bit of target accuracy
increases `iteratedConvexMixtureTotalBitWidth` by at least `4` bits (`+ 3` count bits and `+ 1`
angle bit). -/
theorem iteratedConvexMixtureTotalBitWidth_add_four_le_succ_K
    (p d r_step N_ε B_c B_M K : ℕ) :
    iteratedConvexMixtureTotalBitWidth p d r_step N_ε B_c B_M K + 4 ≤
      iteratedConvexMixtureTotalBitWidth p d r_step N_ε B_c B_M (K + 1) := by
  have hk := iteratedConvexMixtureCountPrecision_add_three_le_succ_K p d r_step N_ε B_c B_M K
  have hb := iteratedConvexMixtureAngleBits_add_one_le_succ_K p d r_step N_ε B_c K
  dsimp only [iteratedConvexMixtureTotalBitWidth]
  omega

/-- Monotonicity of `iteratedConvexMixtureTotalBitWidth` in extension depth `d₁ ≤ d₂`. -/
theorem iteratedConvexMixtureTotalBitWidth_mono_d
    {p d₁ d₂ r_step N_ε B_c B_M K : ℕ} (hd : d₁ ≤ d₂) :
    iteratedConvexMixtureTotalBitWidth p d₁ r_step N_ε B_c B_M K ≤
      iteratedConvexMixtureTotalBitWidth p d₂ r_step N_ε B_c B_M K :=
  Nat.add_le_add
    (iteratedConvexMixtureCountPrecision_mono_d hd)
    (iteratedConvexMixtureAngleBits_mono_d hd)

/-- Monotonicity of `iteratedConvexMixtureTotalBitWidth` in target precision `K₁ ≤ K₂`. -/
theorem iteratedConvexMixtureTotalBitWidth_mono_K
    {p d r_step N_ε B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    iteratedConvexMixtureTotalBitWidth p d r_step N_ε B_c B_M K₁ ≤
      iteratedConvexMixtureTotalBitWidth p d r_step N_ε B_c B_M K₂ :=
  Nat.add_le_add
    (iteratedConvexMixtureCountPrecision_mono_K hK)
    (iteratedConvexMixtureAngleBits_mono_K hK)

/-- Canonical per-slot total bit-width `k(m, K) + b(m, K)` for the 1-step coalescing regime. -/
def canonicalCoalescingTotalBitWidth (m K : ℕ) : ℕ :=
  canonicalCoalescingCountPrecision m K + canonicalCoalescingAngleBits m K

/-- Canonical per-slot total bit-width `k(N_ε, K) + b(N_ε, K)` for the 3-state refresh-swap
regime (`R = 2, p = 1, d = 1`). -/
def canonicalSwapRefresh3TotalBitWidth (N_ε K : ℕ) : ℕ :=
  canonicalSwapRefresh3CountPrecision N_ε K + canonicalSwapRefresh3AngleBits N_ε K

/-- Canonical per-slot total bit-width `k(N_ε, K) + b(N_ε, K)` for the 3-state lazy-refresh
regime (`R = 3, p = 2, d = 2`). -/
def canonicalLazyRefresh3TotalBitWidth (N_ε K : ℕ) : ℕ :=
  canonicalLazyRefresh3CountPrecision N_ε K + canonicalLazyRefresh3AngleBits N_ε K

theorem canonicalCoalescingTotalBitWidth_mono {m₁ m₂ K₁ K₂ : ℕ}
    (hm : m₁ ≤ m₂) (hK : K₁ ≤ K₂) :
    canonicalCoalescingTotalBitWidth m₁ K₁ ≤ canonicalCoalescingTotalBitWidth m₂ K₂ :=
  Nat.add_le_add
    (canonicalCoalescingCountPrecision_mono hm hK)
    (canonicalCoalescingAngleBits_mono hm hK)

theorem canonicalSwapRefresh3TotalBitWidth_mono {N₁ N₂ K₁ K₂ : ℕ}
    (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂) :
    canonicalSwapRefresh3TotalBitWidth N₁ K₁ ≤ canonicalSwapRefresh3TotalBitWidth N₂ K₂ :=
  Nat.add_le_add
    (canonicalSwapRefresh3CountPrecision_mono hN hK)
    (canonicalSwapRefresh3AngleBits_mono hN hK)

theorem canonicalLazyRefresh3TotalBitWidth_mono {N₁ N₂ K₁ K₂ : ℕ}
    (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂) :
    canonicalLazyRefresh3TotalBitWidth N₁ K₁ ≤ canonicalLazyRefresh3TotalBitWidth N₂ K₂ :=
  Nat.add_le_add
    (canonicalLazyRefresh3CountPrecision_mono hN hK)
    (canonicalLazyRefresh3AngleBits_mono hN hK)

theorem iteratedConvexMixture_d1_totalBitWidth_eq_canonicalSwapRefresh3 (N_ε K : ℕ) :
    iteratedConvexMixtureTotalBitWidth 0 1 1 N_ε 2 4 K =
      canonicalSwapRefresh3TotalBitWidth N_ε K :=
  rfl

theorem iteratedConvexMixture_d2_totalBitWidth_eq_canonicalLazyRefresh3 (N_ε K : ℕ) :
    iteratedConvexMixtureTotalBitWidth 0 2 1 N_ε 2 4 K =
      canonicalLazyRefresh3TotalBitWidth N_ε K :=
  rfl

/-- Lower sandwich bound between `canonicalSwapRefresh3TotalBitWidth` (`d = 1`) and
`canonicalLazyRefresh3TotalBitWidth` (`d = 2`). -/
theorem canonicalSwapRefresh3TotalBitWidth_add_one_le_lazyRefresh3 (N_ε K : ℕ) :
    canonicalSwapRefresh3TotalBitWidth N_ε K + 1 ≤
      canonicalLazyRefresh3TotalBitWidth N_ε K :=
  iteratedConvexMixtureTotalBitWidth_add_one_le_succ_d 0 1 1 N_ε 2 4 K

/-- Upper sandwich bound between `canonicalLazyRefresh3TotalBitWidth` (`d = 2`) and
`canonicalSwapRefresh3TotalBitWidth` (`d = 1`). -/
theorem canonicalLazyRefresh3TotalBitWidth_le_swapRefresh3_add_two (N_ε K : ℕ) :
    canonicalLazyRefresh3TotalBitWidth N_ε K ≤
      canonicalSwapRefresh3TotalBitWidth N_ε K + 2 :=
  iteratedConvexMixtureTotalBitWidth_le_succ_d_add_two 0 1 1 N_ε 2 4 K

/-! ## Part 3: Cesàro Subtrajectory Uniform Horizon Dominance Across All 5 Complexity Levels -/

/-- Subtrajectory primitive-table execution envelope at intermediate trajectory length `s`
compiled at the horizon precision schedules `(k_mix, b_mix)`. -/
def iteratedConvexMixtureSubtrajectoryPrimitiveEnvelope {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J p d : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop r_step N_ε B_c B_M K s : ℕ) : TotalExecutionLedger :=
  primitiveExecutionEnvelope
    (synthImageTable G m (R + d))
    (synthPreimageTable m (R + d) J lookup)
    (synthProbTable D (R + d) B)
    (synthRatioTable D m B)
    C_init C_loop (p + d)
    (iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K)
    (iteratedConvexMixtureAngleBits p d r_step N_ε B_c K)
    s

/-- Subtrajectory universal execution envelope at intermediate trajectory length `s`
compiled at the horizon precision schedules `(k_mix, b_mix)`. -/
def iteratedConvexMixtureSubtrajectoryUniversalEnvelope
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K s : ℕ) : TotalExecutionLedger :=
  universalExecutionEnvelope m B (R + d) J C_init C_loop (p + d)
    (iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K)
    (iteratedConvexMixtureAngleBits p d r_step N_ε B_c K)
    s

/-- Subtrajectory cardinality-polynomial execution envelope at intermediate trajectory length `s`
compiled at the horizon precision schedules `(k_mix, b_mix)`. -/
def iteratedConvexMixtureSubtrajectoryPolyEnvelope
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K s : ℕ) : TotalExecutionLedger :=
  cardinalityExecutionPolyEnvelope m B (R + d) J C_init C_loop (p + d)
    (iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K)
    (iteratedConvexMixtureAngleBits p d r_step N_ε B_c K)
    s

/-- Subtrajectory single-parameter asymptotic host-scale execution envelope at intermediate
trajectory length `s` compiled at the horizon precision schedules `(k_mix, b_mix)`. -/
def iteratedConvexMixtureSubtrajectoryAsymptoticEnvelope
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K s : ℕ) : TotalExecutionLedger :=
  asymptoticHostScaleEnvelope
    (cardinalityHostScalePoly m B (R + d) J
      (iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K)
      (iteratedConvexMixtureAngleBits p d r_step N_ε B_c K)
      s)
    C_init C_loop s

/-- Subtrajectory bivariate degree execution envelope at intermediate trajectory length `s`
compiled at the horizon precision schedules `(k_mix, b_mix)`. -/
def iteratedConvexMixtureSubtrajectoryBivariateEnvelope
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K s : ℕ) : TotalExecutionLedger :=
  bivariateExecutionDegreeEnvelope m B (R + d) J C_init C_loop
    (iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K)
    (iteratedConvexMixtureAngleBits p d r_step N_ε B_c K)
    s

/-- Every Cesàro subtrajectory (`s ≤ iteratedConvexMixtureMixingSteps r_step N_ε B_c K`) has
primitive execution envelope componentwise bounded by `iteratedConvexMixturePrimitiveEnvelope`. -/
theorem subtrajectory_le_iteratedConvexMixturePrimitiveEnvelope
    {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J p d : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop r_step N_ε B_c B_M K : ℕ)
    {s : ℕ} (hs : s ≤ iteratedConvexMixtureMixingSteps r_step N_ε B_c K) :
    (iteratedConvexMixtureSubtrajectoryPrimitiveEnvelope m B R J p d G lookup D
        C_init C_loop r_step N_ε B_c B_M K s).Le
      (iteratedConvexMixturePrimitiveEnvelope m B R J p d G lookup D
        C_init C_loop r_step N_ε B_c B_M K) :=
  primitiveExecutionEnvelope_mono
    (synthImageTable G m (R + d))
    (synthPreimageTable m (R + d) J lookup)
    (synthProbTable D (R + d) B)
    (synthRatioTable D m B)
    le_rfl le_rfl le_rfl le_rfl le_rfl hs

/-- Every Cesàro subtrajectory (`s ≤ iteratedConvexMixtureMixingSteps r_step N_ε B_c K`) has
universal execution envelope componentwise bounded by `iteratedConvexMixtureUniversalEnvelope`. -/
theorem subtrajectory_le_iteratedConvexMixtureUniversalEnvelope
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ)
    {s : ℕ} (hs : s ≤ iteratedConvexMixtureMixingSteps r_step N_ε B_c K) :
    (iteratedConvexMixtureSubtrajectoryUniversalEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K s).Le
      (iteratedConvexMixtureUniversalEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K) :=
  universalExecutionEnvelope_mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hs

/-- Every Cesàro subtrajectory (`s ≤ iteratedConvexMixtureMixingSteps r_step N_ε B_c K`) has
cardinality-polynomial execution envelope componentwise bounded by
`iteratedConvexMixturePolyEnvelope`. -/
theorem subtrajectory_le_iteratedConvexMixturePolyEnvelope
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ)
    {s : ℕ} (hs : s ≤ iteratedConvexMixtureMixingSteps r_step N_ε B_c K) :
    (iteratedConvexMixtureSubtrajectoryPolyEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K s).Le
      (iteratedConvexMixturePolyEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K) :=
  cardinalityExecutionPolyEnvelope_mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    le_rfl le_rfl hs

/-- Every Cesàro subtrajectory (`s ≤ iteratedConvexMixtureMixingSteps r_step N_ε B_c K`) has
asymptotic host-scale execution envelope componentwise bounded by
`iteratedConvexMixtureAsymptoticEnvelope`. -/
theorem subtrajectory_le_iteratedConvexMixtureAsymptoticEnvelope
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ)
    {s : ℕ} (hs : s ≤ iteratedConvexMixtureMixingSteps r_step N_ε B_c K) :
    (iteratedConvexMixtureSubtrajectoryAsymptoticEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K s).Le
      (iteratedConvexMixtureAsymptoticEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K) :=
  asymptoticHostScaleEnvelope_mono
    (cardinalityHostScalePoly_mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hs)
    le_rfl le_rfl hs

/-- Every Cesàro subtrajectory (`s ≤ iteratedConvexMixtureMixingSteps r_step N_ε B_c K`) has
bivariate degree execution envelope componentwise bounded by
`iteratedConvexMixtureBivariateEnvelope`. -/
theorem subtrajectory_le_iteratedConvexMixtureBivariateEnvelope
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ)
    {s : ℕ} (hs : s ≤ iteratedConvexMixtureMixingSteps r_step N_ε B_c K) :
    (iteratedConvexMixtureSubtrajectoryBivariateEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K s).Le
      (iteratedConvexMixtureBivariateEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K) :=
  bivariateExecutionDegreeEnvelope_mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hs

/-- Five-level uniform horizon dominance for every Cesàro subtrajectory
`s ≤ iteratedConvexMixtureMixingSteps r_step N_ε B_c K`:
each step-`s` subtrajectory envelope is bounded by its corresponding horizon envelope, and the
step-`s` primitive envelope is dominated by all five horizon envelopes up to
`iteratedConvexMixtureBivariateEnvelope`. -/
theorem subtrajectory_five_level_horizon_dominance
    {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J p d : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop r_step N_ε B_c B_M K : ℕ)
    (hcap : R + J = p + 1)
    {s : ℕ} (hs : s ≤ iteratedConvexMixtureMixingSteps r_step N_ε B_c K) :
    let sub_prim := iteratedConvexMixtureSubtrajectoryPrimitiveEnvelope m B R J p d G lookup D
      C_init C_loop r_step N_ε B_c B_M K s
    let sub_univ := iteratedConvexMixtureSubtrajectoryUniversalEnvelope m B R J p d
      C_init C_loop r_step N_ε B_c B_M K s
    let sub_poly := iteratedConvexMixtureSubtrajectoryPolyEnvelope m B R J p d
      C_init C_loop r_step N_ε B_c B_M K s
    let sub_asymp := iteratedConvexMixtureSubtrajectoryAsymptoticEnvelope m B R J p d
      C_init C_loop r_step N_ε B_c B_M K s
    let sub_bivar := iteratedConvexMixtureSubtrajectoryBivariateEnvelope m B R J p d
      C_init C_loop r_step N_ε B_c B_M K s
    let hor_prim := iteratedConvexMixturePrimitiveEnvelope m B R J p d G lookup D
      C_init C_loop r_step N_ε B_c B_M K
    let hor_univ := iteratedConvexMixtureUniversalEnvelope m B R J p d
      C_init C_loop r_step N_ε B_c B_M K
    let hor_poly := iteratedConvexMixturePolyEnvelope m B R J p d
      C_init C_loop r_step N_ε B_c B_M K
    let hor_asymp := iteratedConvexMixtureAsymptoticEnvelope m B R J p d
      C_init C_loop r_step N_ε B_c B_M K
    let hor_bivar := iteratedConvexMixtureBivariateEnvelope m B R J p d
      C_init C_loop r_step N_ε B_c B_M K
    sub_prim.Le hor_prim ∧
    sub_univ.Le hor_univ ∧
    sub_poly.Le hor_poly ∧
    sub_asymp.Le hor_asymp ∧
    sub_bivar.Le hor_bivar ∧
    sub_prim.Le hor_univ ∧
    sub_prim.Le hor_poly ∧
    sub_prim.Le hor_asymp ∧
    sub_prim.Le hor_bivar := by
  have hSubPrim := subtrajectory_le_iteratedConvexMixturePrimitiveEnvelope
    m B R J p d G lookup D C_init C_loop r_step N_ε B_c B_M K hs
  have hHor := iteratedConvexMixture_envelope_five_level_chain
    m B R J p d G lookup D C_init C_loop r_step N_ε B_c B_M K hcap
  exact ⟨hSubPrim,
    subtrajectory_le_iteratedConvexMixtureUniversalEnvelope
      m B R J p d C_init C_loop r_step N_ε B_c B_M K hs,
    subtrajectory_le_iteratedConvexMixturePolyEnvelope
      m B R J p d C_init C_loop r_step N_ε B_c B_M K hs,
    subtrajectory_le_iteratedConvexMixtureAsymptoticEnvelope
      m B R J p d C_init C_loop r_step N_ε B_c B_M K hs,
    subtrajectory_le_iteratedConvexMixtureBivariateEnvelope
      m B R J p d C_init C_loop r_step N_ε B_c B_M K hs,
    hSubPrim.trans hHor.1,
    hSubPrim.trans hHor.2.2.2.2.1,
    hSubPrim.trans hHor.2.2.2.2.2.1,
    hSubPrim.trans hHor.2.2.2.2.2.2⟩

/-! ## Part 4: Master Cesàro Horizon & Total Bit-Width Budget Synthesis -/

/-- Master synthesis theorem uniting:
1. Closed-form Cesàro sample-count formulas and marginal per-accuracy-bit sample increments
   (`+ 2 * r_step * N_ε`),
2. The two-sided marginal per-mixture-bit sandwich
   `W(d, K) + 1 ≤ W(d + 1, K) ≤ W(d, K) + 2` and per-accuracy-bit growth bound
   `W(d, K) + 4 ≤ W(d, K + 1)` for `iteratedConvexMixtureTotalBitWidth`,
3. The canonical 3-state refresh vs. lazy-refresh total bit-width sandwich
   `canonicalSwapRefresh3TotalBitWidth N_ε K + 1 ≤ canonicalLazyRefresh3TotalBitWidth N_ε K ≤
   canonicalSwapRefresh3TotalBitWidth N_ε K + 2`, and
4. Uniform five-level horizon dominance for every Cesàro subtrajectory
   `s ≤ iteratedConvexMixtureMixingSteps r_step N_ε B_c K`. -/
theorem grandDAG_cesaro_horizon_and_total_bit_budget_master_synthesis :
    -- (I) Closed-form Cesàro sample count & marginal K-increment
    (∀ (r_step N_ε B_c K : ℕ),
      iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K =
        r_step * N_ε * (B_c + 2 * (K + 1)) + 1 ∧
      iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c (K + 1) =
        iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K + 2 * r_step * N_ε ∧
      0 < iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K) ∧
    -- (II) Two-sided per-mixture-bit sandwich and per-accuracy-bit growth for total bit-width
    (∀ (p d r_step N_ε B_c B_M K : ℕ),
      iteratedConvexMixtureTotalBitWidth p d r_step N_ε B_c B_M K + 1 ≤
        iteratedConvexMixtureTotalBitWidth p (d + 1) r_step N_ε B_c B_M K ∧
      iteratedConvexMixtureTotalBitWidth p (d + 1) r_step N_ε B_c B_M K ≤
        iteratedConvexMixtureTotalBitWidth p d r_step N_ε B_c B_M K + 2 ∧
      iteratedConvexMixtureTotalBitWidth p d r_step N_ε B_c B_M K + 4 ≤
        iteratedConvexMixtureTotalBitWidth p d r_step N_ε B_c B_M (K + 1)) ∧
    -- (III) Canonical SwapRefresh3 (d = 1) vs. LazyRefresh3 (d = 2) total bit-width sandwich
    (∀ (N_ε K : ℕ),
      iteratedConvexMixtureTotalBitWidth 0 1 1 N_ε 2 4 K =
        canonicalSwapRefresh3TotalBitWidth N_ε K ∧
      iteratedConvexMixtureTotalBitWidth 0 2 1 N_ε 2 4 K =
        canonicalLazyRefresh3TotalBitWidth N_ε K ∧
      canonicalSwapRefresh3TotalBitWidth N_ε K + 1 ≤
        canonicalLazyRefresh3TotalBitWidth N_ε K ∧
      canonicalLazyRefresh3TotalBitWidth N_ε K ≤
        canonicalSwapRefresh3TotalBitWidth N_ε K + 2) ∧
    -- (IV) Five-level Cesàro subtrajectory horizon dominance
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
          C_init C_loop r_step N_ε B_c B_M K)) := by
  refine ⟨fun r_step N_ε B_c K =>
      ⟨iteratedConvexMixtureCesaroSampleCount_eq r_step N_ε B_c K,
       iteratedConvexMixtureCesaroSampleCount_succ_K r_step N_ε B_c K,
       pos_iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K⟩,
    fun p d r_step N_ε B_c B_M K =>
      ⟨iteratedConvexMixtureTotalBitWidth_add_one_le_succ_d p d r_step N_ε B_c B_M K,
       iteratedConvexMixtureTotalBitWidth_le_succ_d_add_two p d r_step N_ε B_c B_M K,
       iteratedConvexMixtureTotalBitWidth_add_four_le_succ_K p d r_step N_ε B_c B_M K⟩,
    fun N_ε K =>
      ⟨rfl, rfl,
       canonicalSwapRefresh3TotalBitWidth_add_one_le_lazyRefresh3 N_ε K,
       canonicalLazyRefresh3TotalBitWidth_le_swapRefresh3_add_two N_ε K⟩,
    fun m B R J p d G lookup D C_init C_loop r_step N_ε B_c B_M K s hcap hs => ?_⟩
  have hDom := subtrajectory_five_level_horizon_dominance
    m B R J p d G lookup D C_init C_loop r_step N_ε B_c B_M K hcap hs
  exact ⟨hDom.1, hDom.2.2.2.2.2.2.2.2⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCesaroHorizonAndTotalBitBudget

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCesaroHorizonAndTotalBitBudget
  (iteratedConvexMixtureMixingSteps_eq
   iteratedConvexMixtureMixingSteps_succ_K
   iteratedConvexMixtureMixingSteps_mono_N_ε
   iteratedConvexMixtureCesaroSampleCount
   iteratedConvexMixtureCesaroSampleCount_eq
   iteratedConvexMixtureCesaroSampleCount_succ_K
   pos_iteratedConvexMixtureCesaroSampleCount
   iteratedConvexMixtureCesaroSampleCount_mono_K
   iteratedConvexMixtureCesaroSampleCount_mono_N_ε
   nat_size_succ_le
   iteratedConvexMixtureAngleBits_le_succ_d_add_one
   iteratedConvexMixtureTotalBitWidth
   pos_iteratedConvexMixtureTotalBitWidth
   iteratedConvexMixtureTotalBitWidth_zero
   iteratedConvexMixtureTotalBitWidth_add_one_le_succ_d
   iteratedConvexMixtureTotalBitWidth_le_succ_d_add_two
   iteratedConvexMixtureTotalBitWidth_add_four_le_succ_K
   iteratedConvexMixtureTotalBitWidth_mono_d
   iteratedConvexMixtureTotalBitWidth_mono_K
   canonicalCoalescingTotalBitWidth
   canonicalSwapRefresh3TotalBitWidth
   canonicalLazyRefresh3TotalBitWidth
   canonicalCoalescingTotalBitWidth_mono
   canonicalSwapRefresh3TotalBitWidth_mono
   canonicalLazyRefresh3TotalBitWidth_mono
   iteratedConvexMixture_d1_totalBitWidth_eq_canonicalSwapRefresh3
   iteratedConvexMixture_d2_totalBitWidth_eq_canonicalLazyRefresh3
   canonicalSwapRefresh3TotalBitWidth_add_one_le_lazyRefresh3
   canonicalLazyRefresh3TotalBitWidth_le_swapRefresh3_add_two
   iteratedConvexMixtureSubtrajectoryPrimitiveEnvelope
   iteratedConvexMixtureSubtrajectoryUniversalEnvelope
   iteratedConvexMixtureSubtrajectoryPolyEnvelope
   iteratedConvexMixtureSubtrajectoryAsymptoticEnvelope
   iteratedConvexMixtureSubtrajectoryBivariateEnvelope
   subtrajectory_le_iteratedConvexMixturePrimitiveEnvelope
   subtrajectory_le_iteratedConvexMixtureUniversalEnvelope
   subtrajectory_le_iteratedConvexMixturePolyEnvelope
   subtrajectory_le_iteratedConvexMixtureAsymptoticEnvelope
   subtrajectory_le_iteratedConvexMixtureBivariateEnvelope
   subtrajectory_five_level_horizon_dominance
   grandDAG_cesaro_horizon_and_total_bit_budget_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCesaroHorizonAndTotalBitBudget
  (iteratedConvexMixtureMixingSteps_eq
   iteratedConvexMixtureMixingSteps_succ_K
   iteratedConvexMixtureMixingSteps_mono_N_ε
   iteratedConvexMixtureCesaroSampleCount
   iteratedConvexMixtureCesaroSampleCount_eq
   iteratedConvexMixtureCesaroSampleCount_succ_K
   pos_iteratedConvexMixtureCesaroSampleCount
   iteratedConvexMixtureCesaroSampleCount_mono_K
   iteratedConvexMixtureCesaroSampleCount_mono_N_ε
   nat_size_succ_le
   iteratedConvexMixtureAngleBits_le_succ_d_add_one
   iteratedConvexMixtureTotalBitWidth
   pos_iteratedConvexMixtureTotalBitWidth
   iteratedConvexMixtureTotalBitWidth_zero
   iteratedConvexMixtureTotalBitWidth_add_one_le_succ_d
   iteratedConvexMixtureTotalBitWidth_le_succ_d_add_two
   iteratedConvexMixtureTotalBitWidth_add_four_le_succ_K
   iteratedConvexMixtureTotalBitWidth_mono_d
   iteratedConvexMixtureTotalBitWidth_mono_K
   canonicalCoalescingTotalBitWidth
   canonicalSwapRefresh3TotalBitWidth
   canonicalLazyRefresh3TotalBitWidth
   canonicalCoalescingTotalBitWidth_mono
   canonicalSwapRefresh3TotalBitWidth_mono
   canonicalLazyRefresh3TotalBitWidth_mono
   iteratedConvexMixture_d1_totalBitWidth_eq_canonicalSwapRefresh3
   iteratedConvexMixture_d2_totalBitWidth_eq_canonicalLazyRefresh3
   canonicalSwapRefresh3TotalBitWidth_add_one_le_lazyRefresh3
   canonicalLazyRefresh3TotalBitWidth_le_swapRefresh3_add_two
   iteratedConvexMixtureSubtrajectoryPrimitiveEnvelope
   iteratedConvexMixtureSubtrajectoryUniversalEnvelope
   iteratedConvexMixtureSubtrajectoryPolyEnvelope
   iteratedConvexMixtureSubtrajectoryAsymptoticEnvelope
   iteratedConvexMixtureSubtrajectoryBivariateEnvelope
   subtrajectory_le_iteratedConvexMixturePrimitiveEnvelope
   subtrajectory_le_iteratedConvexMixtureUniversalEnvelope
   subtrajectory_le_iteratedConvexMixturePolyEnvelope
   subtrajectory_le_iteratedConvexMixtureAsymptoticEnvelope
   subtrajectory_le_iteratedConvexMixtureBivariateEnvelope
   subtrajectory_five_level_horizon_dominance
   grandDAG_cesaro_horizon_and_total_bit_budget_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCesaroHorizonAndTotalBitBudget
  (iteratedConvexMixtureMixingSteps_eq
   iteratedConvexMixtureMixingSteps_succ_K
   iteratedConvexMixtureMixingSteps_mono_N_ε
   iteratedConvexMixtureCesaroSampleCount
   iteratedConvexMixtureCesaroSampleCount_eq
   iteratedConvexMixtureCesaroSampleCount_succ_K
   pos_iteratedConvexMixtureCesaroSampleCount
   iteratedConvexMixtureCesaroSampleCount_mono_K
   iteratedConvexMixtureCesaroSampleCount_mono_N_ε
   nat_size_succ_le
   iteratedConvexMixtureAngleBits_le_succ_d_add_one
   iteratedConvexMixtureTotalBitWidth
   pos_iteratedConvexMixtureTotalBitWidth
   iteratedConvexMixtureTotalBitWidth_zero
   iteratedConvexMixtureTotalBitWidth_add_one_le_succ_d
   iteratedConvexMixtureTotalBitWidth_le_succ_d_add_two
   iteratedConvexMixtureTotalBitWidth_add_four_le_succ_K
   iteratedConvexMixtureTotalBitWidth_mono_d
   iteratedConvexMixtureTotalBitWidth_mono_K
   canonicalCoalescingTotalBitWidth
   canonicalSwapRefresh3TotalBitWidth
   canonicalLazyRefresh3TotalBitWidth
   canonicalCoalescingTotalBitWidth_mono
   canonicalSwapRefresh3TotalBitWidth_mono
   canonicalLazyRefresh3TotalBitWidth_mono
   iteratedConvexMixture_d1_totalBitWidth_eq_canonicalSwapRefresh3
   iteratedConvexMixture_d2_totalBitWidth_eq_canonicalLazyRefresh3
   canonicalSwapRefresh3TotalBitWidth_add_one_le_lazyRefresh3
   canonicalLazyRefresh3TotalBitWidth_le_swapRefresh3_add_two
   iteratedConvexMixtureSubtrajectoryPrimitiveEnvelope
   iteratedConvexMixtureSubtrajectoryUniversalEnvelope
   iteratedConvexMixtureSubtrajectoryPolyEnvelope
   iteratedConvexMixtureSubtrajectoryAsymptoticEnvelope
   iteratedConvexMixtureSubtrajectoryBivariateEnvelope
   subtrajectory_le_iteratedConvexMixturePrimitiveEnvelope
   subtrajectory_le_iteratedConvexMixtureUniversalEnvelope
   subtrajectory_le_iteratedConvexMixturePolyEnvelope
   subtrajectory_le_iteratedConvexMixtureAsymptoticEnvelope
   subtrajectory_le_iteratedConvexMixtureBivariateEnvelope
   subtrajectory_five_level_horizon_dominance
   grandDAG_cesaro_horizon_and_total_bit_budget_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
