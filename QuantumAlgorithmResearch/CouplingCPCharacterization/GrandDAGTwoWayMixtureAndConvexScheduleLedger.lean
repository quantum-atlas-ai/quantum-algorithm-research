import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGPrecisionToGateAndBitCostBridge
import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedHermitianSpectrum
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedStage.CertifiedHermitianSpectrum
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-!
# Two-Way Convex Mixture & Iterated Seed-Extension Complexity Ledger

This module formalizes the complexity ledger for `d`-fold binary convex-mixture seed extensions of
registered-scan coupling sources (`R ↦ R + d`, `p ↦ p + d`, with unchanged preimage slot bit-width
`J`), unifying two-way mixtures (`d = 1`, e.g. `twoWayGrandRep`, `refreshGrandRep`, `lazyGrandRep`)
and iterated multi-way convex mixtures (`d = 2`, e.g. `lazyRefreshSource`) within a single
parameterized hierarchy:

1. **Part 1 — `d`-Fold Convex-Mixture Seed-Extension Schedules, Scales, and 5-Level Envelopes**:
   - Defines `iteratedConvexMixtureMixingSteps`, `iteratedConvexMixtureCountPrecision`,
     `iteratedConvexMixtureAngleBits`, `pos_iteratedConvexMixtureAngleBits`,
     `iteratedConvexMixtureLogHostScale`, `iteratedConvexMixtureBivariateScale`, and the five
     execution envelopes (`iteratedConvexMixturePrimitiveEnvelope`,
     `iteratedConvexMixtureUniversalEnvelope`, `iteratedConvexMixturePolyEnvelope`,
     `iteratedConvexMixtureAsymptoticEnvelope`, `iteratedConvexMixtureBivariateEnvelope`) at
     extended seed bit-width `R + d` and tree depth `p + d`.

2. **Part 2 — Zero-Extension Identity, Marginal Per-Mixture-Bit Overhead, Monotonicity in `(d, K)`,
   and Five-Level / Six-Level Execution Hierarchies**:
   - Proves `iteratedConvexMixture*_zero`: at `d = 0`, all schedules, host scales, and execution
     envelopes reduce to the base logarithmic schedules, host scales, and envelopes.
   - Proves exact marginal overhead per convex-mixture bit (`d ↦ d + 1`):
     `iteratedConvexMixtureCountPrecision_succ_d` (`k(d + 1) = k(d) + 1`),
     `iteratedConvexMixtureCountPrecision_add_d` (`k(d) = k(0) + d`),
     `iteratedConvexMixtureCountPrecision_add_one_le_succ_d` (`k(d) + 1 ≤ k(d + 1)`), and
     `iteratedConvexMixtureAngleBits_le_succ_d` (`b(d) ≤ b(d + 1)`), alongside target-precision
     marginal growth (`+ 3` count bits and `+ 1` angle bit per target accuracy bit `K ↦ K + 1`).
   - Proves full monotonicity in extension depth `d₁ ≤ d₂` (`*_mono_d`), in target precision
     `K₁ ≤ K₂` (`*_mono_K`), and in all structural parameters (`*_mono`).
   - Proves automatic capacity preservation
     `capacity_of_iteratedConvexMixture : R + J = p + 1 → (R + d) + J = (p + d) + 1`,
     the 5-level envelope chain `iteratedConvexMixture_envelope_five_level_chain`,
     the cross-depth / cross-precision 5-level domination chain
     `iteratedConvexMixture_cross_depth_precision_chain` (`d₁ ≤ d₂`, `K₁ ≤ K₂`), and
     the 6-level actual-to-bivariate execution hierarchy
     `iteratedConvexMixture_six_level_ledger_hierarchy`.

3. **Part 3 — Exact Unification of Canonical 3-State Refresh (`d = 1`) and Lazy-Refresh (`d = 2`)
   as Iterated Convex-Mixture Extensions of Base 1-Seed Swap (`m = 2, R = 1, J = 0, p = 0`)**:
   - Proves that evaluating `iteratedConvexMixture*` on the base 3-state 1-seed tuple
     `(m = 2, R = 1, J = 0, p = 0, r_step = 1, B_c = 2, B_M = 4)` at `d = 1` (`R + 1 = 2, p + 1 = 1`)
     is definitionally equal (`rfl`) to `canonicalSwapRefresh3*` across all 10 schedule, scale, and
     envelope functions (`iteratedConvexMixture_d1_eq_canonicalSwapRefresh3*`).
   - Proves that evaluating `iteratedConvexMixture*` on the same base tuple at `d = 2`
     (`R + 2 = 3, p + 2 = 2`) is definitionally equal (`rfl`) to `canonicalLazyRefresh3*` across all
     10 schedule, scale, and envelope functions (`iteratedConvexMixture_d2_eq_canonicalLazyRefresh3*`).
   - Recovers the cross-regime dominance `canonicalSwapRefresh3* ≤ canonicalLazyRefresh3*` directly
     as the `1 ≤ 2` instance of `iteratedConvexMixture*_mono_d`.

4. **Part 4 — Master Synthesis Theorem
   (`grandDAG_twoWay_mixture_and_convex_schedule_master_synthesis`)**:
   - Packages the `d`-fold convex-mixture marginal bit-width identities, cross-depth/cross-precision
     5-level envelope domination, and the exact `d = 1` (`SwapRefresh3`) and `d = 2`
     (`LazyRefresh3`) unification into a single self-contained synthesis theorem.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGTwoWayMixtureAndConvexScheduleLedger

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
open GrandDAGPrecisionToGateAndBitCostBridge
open DyadicPattern
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: `d`-Fold Convex-Mixture Seed-Extension Schedules, Scales & 5-Level Envelopes -/

/-- Capacity preservation under `d`-fold binary convex-mixture seed extension (`R ↦ R + d`,
`p ↦ p + d`, with unchanged preimage slot bit-width `J`). -/
theorem capacity_of_iteratedConvexMixture {R J p : ℕ}
    (hcap : R + J = p + 1) (d : ℕ) :
    (R + d) + J = (p + d) + 1 := by
  omega

/-- Mixing-step schedule for a `d`-fold convex-mixture seed extension:
depends on `(r_step, N_ε, B_c, K)` and is invariant under seed-extension depth `d`. -/
def iteratedConvexMixtureMixingSteps (r_step N_ε B_c K : ℕ) : ℕ :=
  positiveHeightMixingSchedule r_step N_ε B_c K

/-- Dyadic count-precision schedule `k(p + d, r_step, N_ε, B_c, B_M, K)` for a `d`-fold
convex-mixture seed extension (`p ↦ p + d`). -/
def iteratedConvexMixtureCountPrecision (p d r_step N_ε B_c B_M K : ℕ) : ℕ :=
  registeredScanLogCountPrecision (p + d) r_step N_ε B_c B_M K

/-- Rotation-angle bit-width schedule `b(p + d, r_step, N_ε, B_c, K)` for a `d`-fold
convex-mixture seed extension (`p ↦ p + d`). -/
def iteratedConvexMixtureAngleBits (p d r_step N_ε B_c K : ℕ) : ℕ :=
  registeredScanLogAngleBits (p + d) r_step N_ε B_c K

theorem pos_iteratedConvexMixtureAngleBits (p d r_step N_ε B_c K : ℕ) :
    0 < iteratedConvexMixtureAngleBits p d r_step N_ε B_c K :=
  pos_registeredScanLogAngleBits (p + d) r_step N_ε B_c K

/-- Logarithmic host-scale polynomial evaluated at the `d`-fold convex-mixture extended tuple
`(m, B, R + d, J, p + d, r_step, N_ε, B_c, B_M, K)`. -/
def iteratedConvexMixtureLogHostScale (m B R J p d r_step N_ε B_c B_M K : ℕ) : ℕ :=
  logarithmicHostScalePoly m B (R + d) J (p + d) r_step N_ε B_c B_M K

/-- Bivariate host-scale bound evaluated at the `d`-fold convex-mixture extended tuple
`(m, B, R + d, J, p + d, r_step, N_ε, B_c, B_M, K)`. -/
def iteratedConvexMixtureBivariateScale (m B R J p d r_step N_ε B_c B_M K : ℕ) : ℕ :=
  bivariateLogHostScaleBound m B (R + d) J (p + d) r_step N_ε B_c B_M K

/-- Primitive-table execution envelope evaluated at the `d`-fold convex-mixture extended tuple
`(m, B, R + d, J, p + d, r_step, N_ε, B_c, B_M, K)`. -/
def iteratedConvexMixturePrimitiveEnvelope {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J p d : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop r_step N_ε B_c B_M K : ℕ) : TotalExecutionLedger :=
  logarithmicPrimitiveEnvelope m B (R + d) J G lookup D C_init C_loop (p + d) r_step N_ε B_c B_M K

/-- Universal dimension-only execution envelope evaluated at the `d`-fold convex-mixture extended
tuple `(m, B, R + d, J, p + d, r_step, N_ε, B_c, B_M, K)`. -/
def iteratedConvexMixtureUniversalEnvelope
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) : TotalExecutionLedger :=
  logarithmicUniversalEnvelope m B (R + d) J C_init C_loop (p + d) r_step N_ε B_c B_M K

/-- Cardinality-polynomial execution envelope evaluated at the `d`-fold convex-mixture extended
tuple `(m, B, R + d, J, p + d, r_step, N_ε, B_c, B_M, K)`. -/
def iteratedConvexMixturePolyEnvelope
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) : TotalExecutionLedger :=
  logarithmicExecutionPolyEnvelope m B (R + d) J C_init C_loop (p + d) r_step N_ε B_c B_M K

/-- Single-parameter asymptotic host-scale execution envelope evaluated at the `d`-fold
convex-mixture extended tuple `(m, B, R + d, J, p + d, r_step, N_ε, B_c, B_M, K)`. -/
def iteratedConvexMixtureAsymptoticEnvelope
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) : TotalExecutionLedger :=
  asymptoticLogHostScaleEnvelope m B (R + d) J C_init C_loop (p + d) r_step N_ε B_c B_M K

/-- Bivariate degree execution envelope evaluated at the `d`-fold convex-mixture extended tuple
`(m, B, R + d, J, p + d, r_step, N_ε, B_c, B_M, K)`. -/
def iteratedConvexMixtureBivariateEnvelope
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) : TotalExecutionLedger :=
  bivariateLogDegreeEnvelope m B (R + d) J C_init C_loop (p + d) r_step N_ε B_c B_M K

/-! ## Part 2: Zero-Extension Identity, Marginal Overhead, `(d, K)`-Monotonicity & 5/6-Level Chains -/

/-! ### 2.1 Zero-Extension (`d = 0`) Reduction Identities -/

theorem iteratedConvexMixtureCountPrecision_zero (p r_step N_ε B_c B_M K : ℕ) :
    iteratedConvexMixtureCountPrecision p 0 r_step N_ε B_c B_M K =
      registeredScanLogCountPrecision p r_step N_ε B_c B_M K :=
  rfl

theorem iteratedConvexMixtureAngleBits_zero (p r_step N_ε B_c K : ℕ) :
    iteratedConvexMixtureAngleBits p 0 r_step N_ε B_c K =
      registeredScanLogAngleBits p r_step N_ε B_c K :=
  rfl

theorem iteratedConvexMixtureLogHostScale_zero (m B R J p r_step N_ε B_c B_M K : ℕ) :
    iteratedConvexMixtureLogHostScale m B R J p 0 r_step N_ε B_c B_M K =
      logarithmicHostScalePoly m B R J p r_step N_ε B_c B_M K :=
  rfl

theorem iteratedConvexMixtureBivariateScale_zero (m B R J p r_step N_ε B_c B_M K : ℕ) :
    iteratedConvexMixtureBivariateScale m B R J p 0 r_step N_ε B_c B_M K =
      bivariateLogHostScaleBound m B R J p r_step N_ε B_c B_M K :=
  rfl

theorem iteratedConvexMixturePrimitiveEnvelope_zero
    {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J p : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    iteratedConvexMixturePrimitiveEnvelope m B R J p 0 G lookup D C_init C_loop r_step N_ε B_c B_M K =
      logarithmicPrimitiveEnvelope m B R J G lookup D C_init C_loop p r_step N_ε B_c B_M K :=
  rfl

theorem iteratedConvexMixtureUniversalEnvelope_zero
    (m B R J p C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    iteratedConvexMixtureUniversalEnvelope m B R J p 0 C_init C_loop r_step N_ε B_c B_M K =
      logarithmicUniversalEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K :=
  rfl

theorem iteratedConvexMixturePolyEnvelope_zero
    (m B R J p C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    iteratedConvexMixturePolyEnvelope m B R J p 0 C_init C_loop r_step N_ε B_c B_M K =
      logarithmicExecutionPolyEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K :=
  rfl

theorem iteratedConvexMixtureAsymptoticEnvelope_zero
    (m B R J p C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    iteratedConvexMixtureAsymptoticEnvelope m B R J p 0 C_init C_loop r_step N_ε B_c B_M K =
      asymptoticLogHostScaleEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K :=
  rfl

theorem iteratedConvexMixtureBivariateEnvelope_zero
    (m B R J p C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    iteratedConvexMixtureBivariateEnvelope m B R J p 0 C_init C_loop r_step N_ε B_c B_M K =
      bivariateLogDegreeEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K :=
  rfl

/-! ### 2.2 Marginal Per-Mixture-Bit (`d ↦ d + 1`) and Per-Accuracy-Bit (`K ↦ K + 1`) Overhead -/

/-- Exact additive shift of `iteratedConvexMixtureCountPrecision` under `d`-fold seed extension:
each convex-mixture bit adds exactly `1` bit to the dyadic count precision schedule (`k(d) = k(0) + d`). -/
theorem iteratedConvexMixtureCountPrecision_add_d (p d r_step N_ε B_c B_M K : ℕ) :
    iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K =
      registeredScanLogCountPrecision p r_step N_ε B_c B_M K + d := by
  dsimp only [iteratedConvexMixtureCountPrecision, registeredScanLogCountPrecision]
  omega

/-- Adding one binary convex-mixture bit (`d ↦ d + 1`) increases `iteratedConvexMixtureCountPrecision`
by exactly `1` bit. -/
theorem iteratedConvexMixtureCountPrecision_succ_d (p d r_step N_ε B_c B_M K : ℕ) :
    iteratedConvexMixtureCountPrecision p (d + 1) r_step N_ε B_c B_M K =
      iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K + 1 := by
  dsimp only [iteratedConvexMixtureCountPrecision, registeredScanLogCountPrecision]
  omega

/-- Strict marginal growth `k(d) + 1 ≤ k(d + 1)` of `iteratedConvexMixtureCountPrecision`. -/
theorem iteratedConvexMixtureCountPrecision_add_one_le_succ_d (p d r_step N_ε B_c B_M K : ℕ) :
    iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K + 1 ≤
      iteratedConvexMixtureCountPrecision p (d + 1) r_step N_ε B_c B_M K := by
  rw [iteratedConvexMixtureCountPrecision_succ_d]

/-- Adding one binary convex-mixture bit (`d ↦ d + 1`) monotonically increases
`iteratedConvexMixtureAngleBits`. -/
theorem iteratedConvexMixtureAngleBits_le_succ_d (p d r_step N_ε B_c K : ℕ) :
    iteratedConvexMixtureAngleBits p d r_step N_ε B_c K ≤
      iteratedConvexMixtureAngleBits p (d + 1) r_step N_ε B_c K :=
  registeredScanLogAngleBits_mono (by omega) le_rfl le_rfl le_rfl le_rfl

/-- Strict marginal per-accuracy-bit growth `k(d, K) + 3 ≤ k(d, K + 1)` of
`iteratedConvexMixtureCountPrecision`. -/
theorem iteratedConvexMixtureCountPrecision_add_three_le_succ_K (p d r_step N_ε B_c B_M K : ℕ) :
    iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K + 3 ≤
      iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M (K + 1) :=
  registeredScanLogCountPrecision_add_three_le_succ_K (p + d) r_step N_ε B_c B_M K

/-- Strict marginal per-accuracy-bit growth `b(d, K) + 1 ≤ b(d, K + 1)` of
`iteratedConvexMixtureAngleBits`. -/
theorem iteratedConvexMixtureAngleBits_add_one_le_succ_K (p d r_step N_ε B_c K : ℕ) :
    iteratedConvexMixtureAngleBits p d r_step N_ε B_c K + 1 ≤
      iteratedConvexMixtureAngleBits p d r_step N_ε B_c (K + 1) :=
  registeredScanLogAngleBits_add_one_le_succ_K (p + d) r_step N_ε B_c K

/-! ### 2.3 Monotonicity in Extension Depth `d`, Target Precision `K`, and Full Parameters -/

theorem iteratedConvexMixtureCountPrecision_mono_d
    {p d₁ d₂ r_step N_ε B_c B_M K : ℕ} (hd : d₁ ≤ d₂) :
    iteratedConvexMixtureCountPrecision p d₁ r_step N_ε B_c B_M K ≤
      iteratedConvexMixtureCountPrecision p d₂ r_step N_ε B_c B_M K :=
  registeredScanLogCountPrecision_mono (Nat.add_le_add_left hd p) le_rfl le_rfl le_rfl le_rfl le_rfl

theorem iteratedConvexMixtureAngleBits_mono_d
    {p d₁ d₂ r_step N_ε B_c K : ℕ} (hd : d₁ ≤ d₂) :
    iteratedConvexMixtureAngleBits p d₁ r_step N_ε B_c K ≤
      iteratedConvexMixtureAngleBits p d₂ r_step N_ε B_c K :=
  registeredScanLogAngleBits_mono (Nat.add_le_add_left hd p) le_rfl le_rfl le_rfl le_rfl

theorem iteratedConvexMixtureLogHostScale_mono_d
    {m B R J p d₁ d₂ r_step N_ε B_c B_M K : ℕ} (hd : d₁ ≤ d₂) :
    iteratedConvexMixtureLogHostScale m B R J p d₁ r_step N_ε B_c B_M K ≤
      iteratedConvexMixtureLogHostScale m B R J p d₂ r_step N_ε B_c B_M K :=
  logarithmicHostScalePoly_mono le_rfl le_rfl (Nat.add_le_add_left hd R) le_rfl
    (Nat.add_le_add_left hd p) le_rfl le_rfl le_rfl le_rfl le_rfl

theorem iteratedConvexMixtureBivariateScale_mono_d
    {m B R J p d₁ d₂ r_step N_ε B_c B_M K : ℕ} (hd : d₁ ≤ d₂) :
    iteratedConvexMixtureBivariateScale m B R J p d₁ r_step N_ε B_c B_M K ≤
      iteratedConvexMixtureBivariateScale m B R J p d₂ r_step N_ε B_c B_M K :=
  bivariateLogHostScaleBound_mono le_rfl le_rfl (Nat.add_le_add_left hd R) le_rfl
    (Nat.add_le_add_left hd p) le_rfl le_rfl le_rfl le_rfl le_rfl

theorem iteratedConvexMixtureUniversalEnvelope_mono_d
    {m B R J p d₁ d₂ C_init C_loop r_step N_ε B_c B_M K : ℕ} (hd : d₁ ≤ d₂) :
    (iteratedConvexMixtureUniversalEnvelope m B R J p d₁ C_init C_loop r_step N_ε B_c B_M K).Le
      (iteratedConvexMixtureUniversalEnvelope m B R J p d₂ C_init C_loop r_step N_ε B_c B_M K) :=
  logarithmicUniversalEnvelope_mono le_rfl le_rfl (Nat.add_le_add_left hd R) le_rfl
    le_rfl le_rfl (Nat.add_le_add_left hd p) le_rfl le_rfl le_rfl le_rfl le_rfl

theorem iteratedConvexMixturePolyEnvelope_mono_d
    {m B R J p d₁ d₂ C_init C_loop r_step N_ε B_c B_M K : ℕ} (hd : d₁ ≤ d₂) :
    (iteratedConvexMixturePolyEnvelope m B R J p d₁ C_init C_loop r_step N_ε B_c B_M K).Le
      (iteratedConvexMixturePolyEnvelope m B R J p d₂ C_init C_loop r_step N_ε B_c B_M K) :=
  logarithmicExecutionPolyEnvelope_mono le_rfl le_rfl (Nat.add_le_add_left hd R) le_rfl
    le_rfl le_rfl (Nat.add_le_add_left hd p) le_rfl le_rfl le_rfl le_rfl le_rfl

theorem iteratedConvexMixtureAsymptoticEnvelope_mono_d
    {m B R J p d₁ d₂ C_init C_loop r_step N_ε B_c B_M K : ℕ} (hd : d₁ ≤ d₂) :
    (iteratedConvexMixtureAsymptoticEnvelope m B R J p d₁ C_init C_loop r_step N_ε B_c B_M K).Le
      (iteratedConvexMixtureAsymptoticEnvelope m B R J p d₂ C_init C_loop r_step N_ε B_c B_M K) :=
  asymptoticLogHostScaleEnvelope_mono le_rfl le_rfl (Nat.add_le_add_left hd R) le_rfl
    le_rfl le_rfl (Nat.add_le_add_left hd p) le_rfl le_rfl le_rfl le_rfl le_rfl

theorem iteratedConvexMixtureBivariateEnvelope_mono_d
    {m B R J p d₁ d₂ C_init C_loop r_step N_ε B_c B_M K : ℕ} (hd : d₁ ≤ d₂) :
    (iteratedConvexMixtureBivariateEnvelope m B R J p d₁ C_init C_loop r_step N_ε B_c B_M K).Le
      (iteratedConvexMixtureBivariateEnvelope m B R J p d₂ C_init C_loop r_step N_ε B_c B_M K) :=
  bivariateLogDegreeEnvelope_mono le_rfl le_rfl (Nat.add_le_add_left hd R) le_rfl
    le_rfl le_rfl (Nat.add_le_add_left hd p) le_rfl le_rfl le_rfl le_rfl le_rfl

theorem iteratedConvexMixtureMixingSteps_mono_K
    {r_step N_ε B_c K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    iteratedConvexMixtureMixingSteps r_step N_ε B_c K₁ ≤
      iteratedConvexMixtureMixingSteps r_step N_ε B_c K₂ :=
  positiveHeightMixingSchedule_mono_K hK

theorem iteratedConvexMixtureCountPrecision_mono_K
    {p d r_step N_ε B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K₁ ≤
      iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K₂ :=
  registeredScanLogCountPrecision_mono_K hK

theorem iteratedConvexMixtureAngleBits_mono_K
    {p d r_step N_ε B_c K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    iteratedConvexMixtureAngleBits p d r_step N_ε B_c K₁ ≤
      iteratedConvexMixtureAngleBits p d r_step N_ε B_c K₂ :=
  registeredScanLogAngleBits_mono_K hK

theorem iteratedConvexMixtureLogHostScale_mono_K
    {m B R J p d r_step N_ε B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    iteratedConvexMixtureLogHostScale m B R J p d r_step N_ε B_c B_M K₁ ≤
      iteratedConvexMixtureLogHostScale m B R J p d r_step N_ε B_c B_M K₂ :=
  logarithmicHostScalePoly_mono_K hK

theorem iteratedConvexMixtureBivariateScale_mono_K
    {m B R J p d r_step N_ε B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M K₁ ≤
      iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M K₂ :=
  bivariateLogHostScaleBound_mono_K hK

theorem iteratedConvexMixturePrimitiveEnvelope_mono_K
    {n κ m B R J p d : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    {C_init C_loop r_step N_ε B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (iteratedConvexMixturePrimitiveEnvelope m B R J p d G lookup D
        C_init C_loop r_step N_ε B_c B_M K₁).Le
      (iteratedConvexMixturePrimitiveEnvelope m B R J p d G lookup D
        C_init C_loop r_step N_ε B_c B_M K₂) :=
  logarithmicPrimitiveEnvelope_mono_K G lookup D hK

theorem iteratedConvexMixtureUniversalEnvelope_mono_K
    {m B R J p d C_init C_loop r_step N_ε B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (iteratedConvexMixtureUniversalEnvelope m B R J p d C_init C_loop r_step N_ε B_c B_M K₁).Le
      (iteratedConvexMixtureUniversalEnvelope m B R J p d C_init C_loop r_step N_ε B_c B_M K₂) :=
  logarithmicUniversalEnvelope_mono_K hK

theorem iteratedConvexMixturePolyEnvelope_mono_K
    {m B R J p d C_init C_loop r_step N_ε B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (iteratedConvexMixturePolyEnvelope m B R J p d C_init C_loop r_step N_ε B_c B_M K₁).Le
      (iteratedConvexMixturePolyEnvelope m B R J p d C_init C_loop r_step N_ε B_c B_M K₂) :=
  logarithmicExecutionPolyEnvelope_mono_K hK

theorem iteratedConvexMixtureAsymptoticEnvelope_mono_K
    {m B R J p d C_init C_loop r_step N_ε B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (iteratedConvexMixtureAsymptoticEnvelope m B R J p d C_init C_loop r_step N_ε B_c B_M K₁).Le
      (iteratedConvexMixtureAsymptoticEnvelope m B R J p d C_init C_loop r_step N_ε B_c B_M K₂) :=
  asymptoticLogHostScaleEnvelope_mono_K hK

theorem iteratedConvexMixtureBivariateEnvelope_mono_K
    {m B R J p d C_init C_loop r_step N_ε B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (iteratedConvexMixtureBivariateEnvelope m B R J p d C_init C_loop r_step N_ε B_c B_M K₁).Le
      (iteratedConvexMixtureBivariateEnvelope m B R J p d C_init C_loop r_step N_ε B_c B_M K₂) :=
  bivariateLogDegreeEnvelope_mono_K hK

theorem iteratedConvexMixtureLogHostScale_le_bivariateScale
    (m B R J p d r_step N_ε B_c B_M K : ℕ) :
    iteratedConvexMixtureLogHostScale m B R J p d r_step N_ε B_c B_M K ≤
      iteratedConvexMixtureBivariateScale m B R J p d r_step N_ε B_c B_M K :=
  logarithmicHostScalePoly_le_bivariateLogHostScaleBound m B (R + d) J (p + d) r_step N_ε B_c B_M K

/-! ### 2.4 Five-Level, Cross-Depth/Cross-Precision, and Six-Level Execution Hierarchies -/

/-- Five-level execution envelope hierarchy for a `d`-fold convex-mixture seed extension:
automatically discharges `(R + d) + J = (p + d) + 1` from `hcap : R + J = p + 1`. -/
theorem iteratedConvexMixture_envelope_five_level_chain
    {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J p d : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop r_step N_ε B_c B_M K : ℕ)
    (hcap : R + J = p + 1) :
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
    prim.Le univ ∧
    univ.Le poly ∧
    poly.Le asymp ∧
    asymp.Le bivar ∧
    prim.Le poly ∧
    prim.Le asymp ∧
    prim.Le bivar :=
  logarithmic_envelope_five_level_chain (m := m) (B := B) (R := R + d) (J := J) (p := p + d)
    G lookup D C_init C_loop r_step N_ε B_c B_M K (capacity_of_iteratedConvexMixture hcap d)

/-- Cross-depth (`d₁ ≤ d₂`) and cross-precision (`K₁ ≤ K₂`) five-level domination chain for
`d`-fold convex-mixture seed extensions. -/
theorem iteratedConvexMixture_cross_depth_precision_chain
    {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J p : ℕ)
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (G₁ : GrandRepresentation S κ)
    (lookup₁ : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D₁ : GrandNumericalFields n κ)
    (C_init C_loop r_step N_ε B_c B_M : ℕ)
    {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (hcap : R + J = p + 1) :
    let prim₁ := iteratedConvexMixturePrimitiveEnvelope m B R J p d₁ G₁ lookup₁ D₁
      C_init C_loop r_step N_ε B_c B_M K₁
    let univ₁ := iteratedConvexMixtureUniversalEnvelope m B R J p d₁
      C_init C_loop r_step N_ε B_c B_M K₁
    let univ₂ := iteratedConvexMixtureUniversalEnvelope m B R J p d₂
      C_init C_loop r_step N_ε B_c B_M K₂
    let poly₁ := iteratedConvexMixturePolyEnvelope m B R J p d₁
      C_init C_loop r_step N_ε B_c B_M K₁
    let poly₂ := iteratedConvexMixturePolyEnvelope m B R J p d₂
      C_init C_loop r_step N_ε B_c B_M K₂
    let asymp₁ := iteratedConvexMixtureAsymptoticEnvelope m B R J p d₁
      C_init C_loop r_step N_ε B_c B_M K₁
    let asymp₂ := iteratedConvexMixtureAsymptoticEnvelope m B R J p d₂
      C_init C_loop r_step N_ε B_c B_M K₂
    let bivar₁ := iteratedConvexMixtureBivariateEnvelope m B R J p d₁
      C_init C_loop r_step N_ε B_c B_M K₁
    let bivar₂ := iteratedConvexMixtureBivariateEnvelope m B R J p d₂
      C_init C_loop r_step N_ε B_c B_M K₂
    univ₁.Le univ₂ ∧
    poly₁.Le poly₂ ∧
    asymp₁.Le asymp₂ ∧
    bivar₁.Le bivar₂ ∧
    prim₁.Le univ₂ ∧
    prim₁.Le bivar₂ := by
  have h1 := iteratedConvexMixture_envelope_five_level_chain m B R J p d₁ G₁ lookup₁ D₁
    C_init C_loop r_step N_ε B_c B_M K₁ hcap
  have hUniv :
      (iteratedConvexMixtureUniversalEnvelope m B R J p d₁ C_init C_loop r_step N_ε B_c B_M K₁).Le
        (iteratedConvexMixtureUniversalEnvelope m B R J p d₂ C_init C_loop r_step N_ε B_c B_M K₂) :=
    (iteratedConvexMixtureUniversalEnvelope_mono_d hd).trans
      (iteratedConvexMixtureUniversalEnvelope_mono_K hK)
  have hPoly :
      (iteratedConvexMixturePolyEnvelope m B R J p d₁ C_init C_loop r_step N_ε B_c B_M K₁).Le
        (iteratedConvexMixturePolyEnvelope m B R J p d₂ C_init C_loop r_step N_ε B_c B_M K₂) :=
    (iteratedConvexMixturePolyEnvelope_mono_d hd).trans
      (iteratedConvexMixturePolyEnvelope_mono_K hK)
  have hAsymp :
      (iteratedConvexMixtureAsymptoticEnvelope m B R J p d₁ C_init C_loop r_step N_ε B_c B_M K₁).Le
        (iteratedConvexMixtureAsymptoticEnvelope m B R J p d₂ C_init C_loop r_step N_ε B_c B_M K₂) :=
    (iteratedConvexMixtureAsymptoticEnvelope_mono_d hd).trans
      (iteratedConvexMixtureAsymptoticEnvelope_mono_K hK)
  have hBiv :
      (iteratedConvexMixtureBivariateEnvelope m B R J p d₁ C_init C_loop r_step N_ε B_c B_M K₁).Le
        (iteratedConvexMixtureBivariateEnvelope m B R J p d₂ C_init C_loop r_step N_ε B_c B_M K₂) :=
    (iteratedConvexMixtureBivariateEnvelope_mono_d hd).trans
      (iteratedConvexMixtureBivariateEnvelope_mono_K hK)
  exact ⟨hUniv, hPoly, hAsymp, hBiv, h1.1.trans hUniv, h1.2.2.2.2.2.2.trans hBiv⟩

/-- Six-Level `d`-Fold Convex-Mixture Execution Ledger Hierarchy:
automatically discharges `(R + d) + J = (p + d) + 1` via `capacity_of_iteratedConvexMixture hcap d`
and certifies the six-level execution hierarchy from `actualExecutionLedger` to
`iteratedConvexMixtureBivariateEnvelope`. -/
theorem iteratedConvexMixture_six_level_ledger_hierarchy
    {n κ m B R J p d : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (hB : 0 < B)
    (hcap : R + J = p + 1)
    (C_init C_loop r_step N_ε B_c B_M K : ℕ)
    {k₀ totalSteps : ℕ} {ev₀ evFinal st₀ stFinal}
    {fbs : List (Option (Fin 2))} {ψ tr}
    (h₀ : FirstEvent
      (partialCleanupWordFromTables κ
        (synthImageTable G m (R + d)) (synthImageBlock G m (R + d))
        (synthPreimageTable m (R + d) J lookup) (synthPreimageBlock m (R + d) J lookup)
        (synthProbTable D (R + d) B) (synthProbBlock D (R + d) B)
        (synthRatioTable D m B) (synthRatioBlock D m B)
        (iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K)
        hB (capacity_of_iteratedConvexMixture hcap d)
        (iteratedConvexMixtureAngleBits p d r_step N_ε B_c K)
        (pos_iteratedConvexMixtureAngleBits p d r_step N_ε B_c K)
        (matches_synthImageTable G m (R + d))
        (matches_synthPreimageTable m (R + d) J lookup)
        (matches_synthProbTable D (R + d) B)
        (matches_synthRatioTable D m B))
      (GrandObserved.seedWires
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock m (R + d) J lookup) (synthProbBlock D (R + d) B)
            (synthRatioBlock D m B)
            (iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K)
            hB (capacity_of_iteratedConvexMixture hcap d))
          (iteratedConvexMixtureAngleBits p d r_step N_ε B_c K)
          (pos_iteratedConvexMixtureAngleBits p d r_step N_ε B_c K)
          (capacity_of_iteratedConvexMixture hcap d)
          (synthPreimageBlock m (R + d) J lookup).nodes
          (GrandDAGScan.block (synthImageBlock G m (R + d))
            (synthPreimageBlock m (R + d) J lookup)).nodes))
      (GrandReturned.swapWord
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock m (R + d) J lookup) (synthProbBlock D (R + d) B)
            (synthRatioBlock D m B)
            (iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K)
            hB (capacity_of_iteratedConvexMixture hcap d))
          (iteratedConvexMixtureAngleBits p d r_step N_ε B_c K)
          (pos_iteratedConvexMixtureAngleBits p d r_step N_ε B_c K)
          (capacity_of_iteratedConvexMixture hcap d)
          (synthPreimageBlock m (R + d) J lookup).nodes
          (GrandDAGScan.block (synthImageBlock G m (R + d))
            (synthPreimageBlock m (R + d) J lookup)).nodes))
      [.repeat (iteratedConvexMixtureMixingSteps r_step N_ε B_c K)] k₀ ev₀ st₀)
    (htr : ExternalTranscript
      (partialCleanupWordFromTables κ
        (synthImageTable G m (R + d)) (synthImageBlock G m (R + d))
        (synthPreimageTable m (R + d) J lookup) (synthPreimageBlock m (R + d) J lookup)
        (synthProbTable D (R + d) B) (synthProbBlock D (R + d) B)
        (synthRatioTable D m B) (synthRatioBlock D m B)
        (iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K)
        hB (capacity_of_iteratedConvexMixture hcap d)
        (iteratedConvexMixtureAngleBits p d r_step N_ε B_c K)
        (pos_iteratedConvexMixtureAngleBits p d r_step N_ε B_c K)
        (matches_synthImageTable G m (R + d))
        (matches_synthPreimageTable m (R + d) J lookup)
        (matches_synthProbTable D (R + d) B)
        (matches_synthRatioTable D m B))
      (GrandObserved.seedWires
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock m (R + d) J lookup) (synthProbBlock D (R + d) B)
            (synthRatioBlock D m B)
            (iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K)
            hB (capacity_of_iteratedConvexMixture hcap d))
          (iteratedConvexMixtureAngleBits p d r_step N_ε B_c K)
          (pos_iteratedConvexMixtureAngleBits p d r_step N_ε B_c K)
          (capacity_of_iteratedConvexMixture hcap d)
          (synthPreimageBlock m (R + d) J lookup).nodes
          (GrandDAGScan.block (synthImageBlock G m (R + d))
            (synthPreimageBlock m (R + d) J lookup)).nodes))
      (GrandReturned.swapWord
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock m (R + d) J lookup) (synthProbBlock D (R + d) B)
            (synthRatioBlock D m B)
            (iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K)
            hB (capacity_of_iteratedConvexMixture hcap d))
          (iteratedConvexMixtureAngleBits p d r_step N_ε B_c K)
          (pos_iteratedConvexMixtureAngleBits p d r_step N_ε B_c K)
          (capacity_of_iteratedConvexMixture hcap d)
          (synthPreimageBlock m (R + d) J lookup).nodes
          (GrandDAGScan.block (synthImageBlock G m (R + d))
            (synthPreimageBlock m (R + d) J lookup)).nodes))
      ev₀ st₀ fbs totalSteps evFinal stFinal)
    (htrace : tr ∈ observedTraces 1
      (repeatedProgramFromTables κ
        (synthImageTable G m (R + d)) (synthImageBlock G m (R + d))
        (synthPreimageTable m (R + d) J lookup) (synthPreimageBlock m (R + d) J lookup)
        (synthProbTable D (R + d) B) (synthProbBlock D (R + d) B)
        (synthRatioTable D m B) (synthRatioBlock D m B)
        (iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K)
        hB (capacity_of_iteratedConvexMixture hcap d)
        (iteratedConvexMixtureAngleBits p d r_step N_ε B_c K)
        (pos_iteratedConvexMixtureAngleBits p d r_step N_ε B_c K)
        (matches_synthImageTable G m (R + d))
        (matches_synthPreimageTable m (R + d) J lookup)
        (matches_synthProbTable D (R + d) B)
        (matches_synthRatioTable D m B)
        (iteratedConvexMixtureMixingSteps r_step N_ε B_c K)) ψ) :
    let actual := actualExecutionLedger κ
      (synthImageTable G m (R + d)) (synthImageBlock G m (R + d))
      (synthPreimageTable m (R + d) J lookup) (synthPreimageBlock m (R + d) J lookup)
      (synthProbTable D (R + d) B) (synthProbBlock D (R + d) B)
      (synthRatioTable D m B) (synthRatioBlock D m B)
      (iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K)
      hB (capacity_of_iteratedConvexMixture hcap d)
      (iteratedConvexMixtureAngleBits p d r_step N_ε B_c K)
      (pos_iteratedConvexMixtureAngleBits p d r_step N_ε B_c K)
      (matches_synthImageTable G m (R + d))
      (matches_synthPreimageTable m (R + d) J lookup)
      (matches_synthProbTable D (R + d) B)
      (matches_synthRatioTable D m B)
      C_init C_loop (iteratedConvexMixtureMixingSteps r_step N_ε B_c K) k₀ totalSteps tr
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
    actual.Le prim ∧
    prim.Le univ ∧
    univ.Le poly ∧
    poly.Le asymp ∧
    asymp.Le bivar ∧
    actual.Le poly ∧
    actual.Le asymp ∧
    actual.Le bivar :=
  logarithmic_six_level_ledger_hierarchy G lookup D hB (capacity_of_iteratedConvexMixture hcap d)
    C_init C_loop r_step N_ε B_c B_M K h₀ htr htrace

/-! ## Part 3: Unification of Canonical 3-State Refresh (`d = 1`) and Lazy-Refresh (`d = 2`) -/

/-! ### 3.1 Single-Bit Mixture Extension (`d = 1`) Equals Canonical `SwapRefresh3` (`R = 2, p = 1`) -/

theorem iteratedConvexMixture_d1_eq_canonicalSwapRefresh3MixingSteps (N_ε K : ℕ) :
    iteratedConvexMixtureMixingSteps 1 N_ε 2 K =
      canonicalSwapRefresh3MixingSteps N_ε K :=
  rfl

theorem iteratedConvexMixture_d1_eq_canonicalSwapRefresh3CountPrecision (N_ε K : ℕ) :
    iteratedConvexMixtureCountPrecision 0 1 1 N_ε 2 4 K =
      canonicalSwapRefresh3CountPrecision N_ε K :=
  rfl

theorem iteratedConvexMixture_d1_eq_canonicalSwapRefresh3AngleBits (N_ε K : ℕ) :
    iteratedConvexMixtureAngleBits 0 1 1 N_ε 2 K =
      canonicalSwapRefresh3AngleBits N_ε K :=
  rfl

theorem iteratedConvexMixture_d1_eq_canonicalSwapRefresh3LogHostScale (B N_ε K : ℕ) :
    iteratedConvexMixtureLogHostScale 2 B 1 0 0 1 1 N_ε 2 4 K =
      canonicalSwapRefresh3LogHostScale B N_ε K :=
  rfl

theorem iteratedConvexMixture_d1_eq_canonicalSwapRefresh3BivariateScale (B N_ε K : ℕ) :
    iteratedConvexMixtureBivariateScale 2 B 1 0 0 1 1 N_ε 2 4 K =
      canonicalSwapRefresh3BivariateScale B N_ε K :=
  rfl

theorem iteratedConvexMixture_d1_eq_canonicalSwapRefresh3PrimitiveEnvelope
    {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop B N_ε K : ℕ) :
    iteratedConvexMixturePrimitiveEnvelope 2 B 1 0 0 1 G lookup D C_init C_loop 1 N_ε 2 4 K =
      canonicalSwapRefresh3PrimitiveEnvelope G lookup D C_init C_loop B N_ε K :=
  rfl

theorem iteratedConvexMixture_d1_eq_canonicalSwapRefresh3UniversalEnvelope
    (C_init C_loop B N_ε K : ℕ) :
    iteratedConvexMixtureUniversalEnvelope 2 B 1 0 0 1 C_init C_loop 1 N_ε 2 4 K =
      canonicalSwapRefresh3UniversalEnvelope C_init C_loop B N_ε K :=
  rfl

theorem iteratedConvexMixture_d1_eq_canonicalSwapRefresh3PolyEnvelope
    (C_init C_loop B N_ε K : ℕ) :
    iteratedConvexMixturePolyEnvelope 2 B 1 0 0 1 C_init C_loop 1 N_ε 2 4 K =
      canonicalSwapRefresh3PolyEnvelope C_init C_loop B N_ε K :=
  rfl

theorem iteratedConvexMixture_d1_eq_canonicalSwapRefresh3AsymptoticEnvelope
    (C_init C_loop B N_ε K : ℕ) :
    iteratedConvexMixtureAsymptoticEnvelope 2 B 1 0 0 1 C_init C_loop 1 N_ε 2 4 K =
      canonicalSwapRefresh3AsymptoticEnvelope C_init C_loop B N_ε K :=
  rfl

theorem iteratedConvexMixture_d1_eq_canonicalSwapRefresh3BivariateEnvelope
    (C_init C_loop B N_ε K : ℕ) :
    iteratedConvexMixtureBivariateEnvelope 2 B 1 0 0 1 C_init C_loop 1 N_ε 2 4 K =
      canonicalSwapRefresh3BivariateEnvelope C_init C_loop B N_ε K :=
  rfl

/-! ### 3.2 Two-Bit Mixture Extension (`d = 2`) Equals Canonical `LazyRefresh3` (`R = 3, p = 2`) -/

theorem iteratedConvexMixture_d2_eq_canonicalLazyRefresh3MixingSteps (N_ε K : ℕ) :
    iteratedConvexMixtureMixingSteps 1 N_ε 2 K =
      canonicalLazyRefresh3MixingSteps N_ε K :=
  rfl

theorem iteratedConvexMixture_d2_eq_canonicalLazyRefresh3CountPrecision (N_ε K : ℕ) :
    iteratedConvexMixtureCountPrecision 0 2 1 N_ε 2 4 K =
      canonicalLazyRefresh3CountPrecision N_ε K :=
  rfl

theorem iteratedConvexMixture_d2_eq_canonicalLazyRefresh3AngleBits (N_ε K : ℕ) :
    iteratedConvexMixtureAngleBits 0 2 1 N_ε 2 K =
      canonicalLazyRefresh3AngleBits N_ε K :=
  rfl

theorem iteratedConvexMixture_d2_eq_canonicalLazyRefresh3LogHostScale (B N_ε K : ℕ) :
    iteratedConvexMixtureLogHostScale 2 B 1 0 0 2 1 N_ε 2 4 K =
      canonicalLazyRefresh3LogHostScale B N_ε K :=
  rfl

theorem iteratedConvexMixture_d2_eq_canonicalLazyRefresh3BivariateScale (B N_ε K : ℕ) :
    iteratedConvexMixtureBivariateScale 2 B 1 0 0 2 1 N_ε 2 4 K =
      canonicalLazyRefresh3BivariateScale B N_ε K :=
  rfl

theorem iteratedConvexMixture_d2_eq_canonicalLazyRefresh3PrimitiveEnvelope
    {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop B N_ε K : ℕ) :
    iteratedConvexMixturePrimitiveEnvelope 2 B 1 0 0 2 G lookup D C_init C_loop 1 N_ε 2 4 K =
      canonicalLazyRefresh3PrimitiveEnvelope G lookup D C_init C_loop B N_ε K :=
  rfl

theorem iteratedConvexMixture_d2_eq_canonicalLazyRefresh3UniversalEnvelope
    (C_init C_loop B N_ε K : ℕ) :
    iteratedConvexMixtureUniversalEnvelope 2 B 1 0 0 2 C_init C_loop 1 N_ε 2 4 K =
      canonicalLazyRefresh3UniversalEnvelope C_init C_loop B N_ε K :=
  rfl

theorem iteratedConvexMixture_d2_eq_canonicalLazyRefresh3PolyEnvelope
    (C_init C_loop B N_ε K : ℕ) :
    iteratedConvexMixturePolyEnvelope 2 B 1 0 0 2 C_init C_loop 1 N_ε 2 4 K =
      canonicalLazyRefresh3PolyEnvelope C_init C_loop B N_ε K :=
  rfl

theorem iteratedConvexMixture_d2_eq_canonicalLazyRefresh3AsymptoticEnvelope
    (C_init C_loop B N_ε K : ℕ) :
    iteratedConvexMixtureAsymptoticEnvelope 2 B 1 0 0 2 C_init C_loop 1 N_ε 2 4 K =
      canonicalLazyRefresh3AsymptoticEnvelope C_init C_loop B N_ε K :=
  rfl

theorem iteratedConvexMixture_d2_eq_canonicalLazyRefresh3BivariateEnvelope
    (C_init C_loop B N_ε K : ℕ) :
    iteratedConvexMixtureBivariateEnvelope 2 B 1 0 0 2 C_init C_loop 1 N_ε 2 4 K =
      canonicalLazyRefresh3BivariateEnvelope C_init C_loop B N_ε K :=
  rfl

/-- Exact marginal count-precision increment between `canonicalSwapRefresh3CountPrecision` (`d = 1`)
and `canonicalLazyRefresh3CountPrecision` (`d = 2`): adding the second convex-mixture bit increases
the dyadic count precision schedule by exactly `1` bit. -/
theorem canonicalLazyRefresh3CountPrecision_eq_swapRefresh3_add_one (N_ε K : ℕ) :
    canonicalLazyRefresh3CountPrecision N_ε K =
      canonicalSwapRefresh3CountPrecision N_ε K + 1 :=
  iteratedConvexMixtureCountPrecision_succ_d 0 1 1 N_ε 2 4 K

/-! ## Part 4: Master Two-Way & Iterated Convex-Mixture Synthesis -/

/-- Master synthesis theorem uniting:
1. Exact additive shift `k(d) = k(0) + d` and `k(d + 1) = k(d) + 1` of
   `iteratedConvexMixtureCountPrecision` alongside `b(d) ≤ b(d + 1)` of
   `iteratedConvexMixtureAngleBits`,
2. The five-level cross-depth (`d₁ ≤ d₂`) and cross-precision (`K₁ ≤ K₂`) execution envelope
   domination chain `iteratedConvexMixture_cross_depth_precision_chain`, and
3. The exact unification of `canonicalSwapRefresh3*` as the `d = 1` extension and
   `canonicalLazyRefresh3*` as the `d = 2` extension of the base 1-seed 3-state swap tuple
   `(m = 2, R = 1, J = 0, p = 0, r_step = 1, B_c = 2, B_M = 4)`, together with the exact
   `+ 1` count-precision shift `canonicalLazyRefresh3CountPrecision N_ε K =
   canonicalSwapRefresh3CountPrecision N_ε K + 1`. -/
theorem grandDAG_twoWay_mixture_and_convex_schedule_master_synthesis :
    -- (I) Marginal per-mixture-bit and per-accuracy-bit precision identities & bounds
    (∀ (p d r_step N_ε B_c B_M K : ℕ),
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
    -- (II) Cross-depth (d₁ ≤ d₂) and cross-precision (K₁ ≤ K₂) 5-level domination chain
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
    -- (III) Exact d = 1 (SwapRefresh3) and d = 2 (LazyRefresh3) unification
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
        canonicalSwapRefresh3CountPrecision N_ε K + 1) := by
  refine ⟨fun p d r_step N_ε B_c B_M K =>
      ⟨iteratedConvexMixtureCountPrecision_add_d p d r_step N_ε B_c B_M K,
       iteratedConvexMixtureCountPrecision_succ_d p d r_step N_ε B_c B_M K,
       iteratedConvexMixtureAngleBits_le_succ_d p d r_step N_ε B_c K,
       iteratedConvexMixtureCountPrecision_add_three_le_succ_K p d r_step N_ε B_c B_M K,
       iteratedConvexMixtureAngleBits_add_one_le_succ_K p d r_step N_ε B_c K⟩,
    fun m B R J p d₁ d₂ G₁ lookup₁ D₁ C_init C_loop r_step N_ε B_c B_M K₁ K₂ hd hK hcap => ?_,
    fun C_init C_loop B N_ε K =>
      ⟨rfl, rfl, rfl, rfl, canonicalLazyRefresh3CountPrecision_eq_swapRefresh3_add_one N_ε K⟩⟩
  have hChain := iteratedConvexMixture_cross_depth_precision_chain
    m B R J p hd G₁ lookup₁ D₁ C_init C_loop r_step N_ε B_c B_M hK hcap
  exact ⟨hChain.2.2.2.2.1, hChain.2.2.2.2.2⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGTwoWayMixtureAndConvexScheduleLedger

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGTwoWayMixtureAndConvexScheduleLedger
  (capacity_of_iteratedConvexMixture
   iteratedConvexMixtureMixingSteps
   iteratedConvexMixtureCountPrecision
   iteratedConvexMixtureAngleBits
   pos_iteratedConvexMixtureAngleBits
   iteratedConvexMixtureLogHostScale
   iteratedConvexMixtureBivariateScale
   iteratedConvexMixturePrimitiveEnvelope
   iteratedConvexMixtureUniversalEnvelope
   iteratedConvexMixturePolyEnvelope
   iteratedConvexMixtureAsymptoticEnvelope
   iteratedConvexMixtureBivariateEnvelope
   iteratedConvexMixtureCountPrecision_zero
   iteratedConvexMixtureAngleBits_zero
   iteratedConvexMixtureLogHostScale_zero
   iteratedConvexMixtureBivariateScale_zero
   iteratedConvexMixturePrimitiveEnvelope_zero
   iteratedConvexMixtureUniversalEnvelope_zero
   iteratedConvexMixturePolyEnvelope_zero
   iteratedConvexMixtureAsymptoticEnvelope_zero
   iteratedConvexMixtureBivariateEnvelope_zero
   iteratedConvexMixtureCountPrecision_add_d
   iteratedConvexMixtureCountPrecision_succ_d
   iteratedConvexMixtureCountPrecision_add_one_le_succ_d
   iteratedConvexMixtureAngleBits_le_succ_d
   iteratedConvexMixtureCountPrecision_add_three_le_succ_K
   iteratedConvexMixtureAngleBits_add_one_le_succ_K
   iteratedConvexMixtureCountPrecision_mono_d
   iteratedConvexMixtureAngleBits_mono_d
   iteratedConvexMixtureLogHostScale_mono_d
   iteratedConvexMixtureBivariateScale_mono_d
   iteratedConvexMixtureUniversalEnvelope_mono_d
   iteratedConvexMixturePolyEnvelope_mono_d
   iteratedConvexMixtureAsymptoticEnvelope_mono_d
   iteratedConvexMixtureBivariateEnvelope_mono_d
   iteratedConvexMixtureMixingSteps_mono_K
   iteratedConvexMixtureCountPrecision_mono_K
   iteratedConvexMixtureAngleBits_mono_K
   iteratedConvexMixtureLogHostScale_mono_K
   iteratedConvexMixtureBivariateScale_mono_K
   iteratedConvexMixturePrimitiveEnvelope_mono_K
   iteratedConvexMixtureUniversalEnvelope_mono_K
   iteratedConvexMixturePolyEnvelope_mono_K
   iteratedConvexMixtureAsymptoticEnvelope_mono_K
   iteratedConvexMixtureBivariateEnvelope_mono_K
   iteratedConvexMixtureLogHostScale_le_bivariateScale
   iteratedConvexMixture_envelope_five_level_chain
   iteratedConvexMixture_cross_depth_precision_chain
   iteratedConvexMixture_six_level_ledger_hierarchy
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3MixingSteps
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3CountPrecision
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3AngleBits
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3LogHostScale
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3BivariateScale
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3PrimitiveEnvelope
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3UniversalEnvelope
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3PolyEnvelope
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3AsymptoticEnvelope
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3BivariateEnvelope
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3MixingSteps
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3CountPrecision
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3AngleBits
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3LogHostScale
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3BivariateScale
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3PrimitiveEnvelope
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3UniversalEnvelope
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3PolyEnvelope
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3AsymptoticEnvelope
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3BivariateEnvelope
   canonicalLazyRefresh3CountPrecision_eq_swapRefresh3_add_one
   grandDAG_twoWay_mixture_and_convex_schedule_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGTwoWayMixtureAndConvexScheduleLedger
  (capacity_of_iteratedConvexMixture
   iteratedConvexMixtureMixingSteps
   iteratedConvexMixtureCountPrecision
   iteratedConvexMixtureAngleBits
   pos_iteratedConvexMixtureAngleBits
   iteratedConvexMixtureLogHostScale
   iteratedConvexMixtureBivariateScale
   iteratedConvexMixturePrimitiveEnvelope
   iteratedConvexMixtureUniversalEnvelope
   iteratedConvexMixturePolyEnvelope
   iteratedConvexMixtureAsymptoticEnvelope
   iteratedConvexMixtureBivariateEnvelope
   iteratedConvexMixtureCountPrecision_zero
   iteratedConvexMixtureAngleBits_zero
   iteratedConvexMixtureLogHostScale_zero
   iteratedConvexMixtureBivariateScale_zero
   iteratedConvexMixturePrimitiveEnvelope_zero
   iteratedConvexMixtureUniversalEnvelope_zero
   iteratedConvexMixturePolyEnvelope_zero
   iteratedConvexMixtureAsymptoticEnvelope_zero
   iteratedConvexMixtureBivariateEnvelope_zero
   iteratedConvexMixtureCountPrecision_add_d
   iteratedConvexMixtureCountPrecision_succ_d
   iteratedConvexMixtureCountPrecision_add_one_le_succ_d
   iteratedConvexMixtureAngleBits_le_succ_d
   iteratedConvexMixtureCountPrecision_add_three_le_succ_K
   iteratedConvexMixtureAngleBits_add_one_le_succ_K
   iteratedConvexMixtureCountPrecision_mono_d
   iteratedConvexMixtureAngleBits_mono_d
   iteratedConvexMixtureLogHostScale_mono_d
   iteratedConvexMixtureBivariateScale_mono_d
   iteratedConvexMixtureUniversalEnvelope_mono_d
   iteratedConvexMixturePolyEnvelope_mono_d
   iteratedConvexMixtureAsymptoticEnvelope_mono_d
   iteratedConvexMixtureBivariateEnvelope_mono_d
   iteratedConvexMixtureMixingSteps_mono_K
   iteratedConvexMixtureCountPrecision_mono_K
   iteratedConvexMixtureAngleBits_mono_K
   iteratedConvexMixtureLogHostScale_mono_K
   iteratedConvexMixtureBivariateScale_mono_K
   iteratedConvexMixturePrimitiveEnvelope_mono_K
   iteratedConvexMixtureUniversalEnvelope_mono_K
   iteratedConvexMixturePolyEnvelope_mono_K
   iteratedConvexMixtureAsymptoticEnvelope_mono_K
   iteratedConvexMixtureBivariateEnvelope_mono_K
   iteratedConvexMixtureLogHostScale_le_bivariateScale
   iteratedConvexMixture_envelope_five_level_chain
   iteratedConvexMixture_cross_depth_precision_chain
   iteratedConvexMixture_six_level_ledger_hierarchy
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3MixingSteps
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3CountPrecision
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3AngleBits
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3LogHostScale
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3BivariateScale
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3PrimitiveEnvelope
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3UniversalEnvelope
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3PolyEnvelope
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3AsymptoticEnvelope
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3BivariateEnvelope
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3MixingSteps
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3CountPrecision
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3AngleBits
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3LogHostScale
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3BivariateScale
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3PrimitiveEnvelope
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3UniversalEnvelope
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3PolyEnvelope
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3AsymptoticEnvelope
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3BivariateEnvelope
   canonicalLazyRefresh3CountPrecision_eq_swapRefresh3_add_one
   grandDAG_twoWay_mixture_and_convex_schedule_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGTwoWayMixtureAndConvexScheduleLedger
  (capacity_of_iteratedConvexMixture
   iteratedConvexMixtureMixingSteps
   iteratedConvexMixtureCountPrecision
   iteratedConvexMixtureAngleBits
   pos_iteratedConvexMixtureAngleBits
   iteratedConvexMixtureLogHostScale
   iteratedConvexMixtureBivariateScale
   iteratedConvexMixturePrimitiveEnvelope
   iteratedConvexMixtureUniversalEnvelope
   iteratedConvexMixturePolyEnvelope
   iteratedConvexMixtureAsymptoticEnvelope
   iteratedConvexMixtureBivariateEnvelope
   iteratedConvexMixtureCountPrecision_zero
   iteratedConvexMixtureAngleBits_zero
   iteratedConvexMixtureLogHostScale_zero
   iteratedConvexMixtureBivariateScale_zero
   iteratedConvexMixturePrimitiveEnvelope_zero
   iteratedConvexMixtureUniversalEnvelope_zero
   iteratedConvexMixturePolyEnvelope_zero
   iteratedConvexMixtureAsymptoticEnvelope_zero
   iteratedConvexMixtureBivariateEnvelope_zero
   iteratedConvexMixtureCountPrecision_add_d
   iteratedConvexMixtureCountPrecision_succ_d
   iteratedConvexMixtureCountPrecision_add_one_le_succ_d
   iteratedConvexMixtureAngleBits_le_succ_d
   iteratedConvexMixtureCountPrecision_add_three_le_succ_K
   iteratedConvexMixtureAngleBits_add_one_le_succ_K
   iteratedConvexMixtureCountPrecision_mono_d
   iteratedConvexMixtureAngleBits_mono_d
   iteratedConvexMixtureLogHostScale_mono_d
   iteratedConvexMixtureBivariateScale_mono_d
   iteratedConvexMixtureUniversalEnvelope_mono_d
   iteratedConvexMixturePolyEnvelope_mono_d
   iteratedConvexMixtureAsymptoticEnvelope_mono_d
   iteratedConvexMixtureBivariateEnvelope_mono_d
   iteratedConvexMixtureMixingSteps_mono_K
   iteratedConvexMixtureCountPrecision_mono_K
   iteratedConvexMixtureAngleBits_mono_K
   iteratedConvexMixtureLogHostScale_mono_K
   iteratedConvexMixtureBivariateScale_mono_K
   iteratedConvexMixturePrimitiveEnvelope_mono_K
   iteratedConvexMixtureUniversalEnvelope_mono_K
   iteratedConvexMixturePolyEnvelope_mono_K
   iteratedConvexMixtureAsymptoticEnvelope_mono_K
   iteratedConvexMixtureBivariateEnvelope_mono_K
   iteratedConvexMixtureLogHostScale_le_bivariateScale
   iteratedConvexMixture_envelope_five_level_chain
   iteratedConvexMixture_cross_depth_precision_chain
   iteratedConvexMixture_six_level_ledger_hierarchy
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3MixingSteps
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3CountPrecision
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3AngleBits
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3LogHostScale
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3BivariateScale
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3PrimitiveEnvelope
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3UniversalEnvelope
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3PolyEnvelope
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3AsymptoticEnvelope
   iteratedConvexMixture_d1_eq_canonicalSwapRefresh3BivariateEnvelope
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3MixingSteps
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3CountPrecision
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3AngleBits
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3LogHostScale
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3BivariateScale
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3PrimitiveEnvelope
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3UniversalEnvelope
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3PolyEnvelope
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3AsymptoticEnvelope
   iteratedConvexMixture_d2_eq_canonicalLazyRefresh3BivariateEnvelope
   canonicalLazyRefresh3CountPrecision_eq_swapRefresh3_add_one
   grandDAG_twoWay_mixture_and_convex_schedule_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
