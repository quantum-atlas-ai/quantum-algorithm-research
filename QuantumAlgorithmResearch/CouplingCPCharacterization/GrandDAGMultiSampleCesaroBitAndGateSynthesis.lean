import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCesaroCumulativeGateAndHostEnvelope
import Qatlib.Concepts.QueryComplexity.DegreeMethod.WorkspaceCleanRelease
open Qatlib.Concepts.QueryComplexity.DegreeMethod.WorkspaceCleanRelease
set_option backward.isDefEq.respectTransparency false
/-!
# Multi-Sample Cesàro Ledger Addition, Four-Regime Cumulative Envelopes, and Marginal Decomposition

This module extends the cumulative Cesàro execution envelope theory of
`GrandDAGCesaroCumulativeGateAndHostEnvelope` along four axes:

1. **Part 1 — Componentwise Ledger Addition & Additive Decomposition of `scaleExecutionLedger`
   and `finsetSumExecutionLedger`**:
   - Defines `zeroExecutionLedger` and `addExecutionLedger (L₁ L₂ : TotalExecutionLedger)`, adding
     all 12 classical and quantum resource fields componentwise.
   - Proves the commutative monoid laws (`addExecutionLedger_zero_left`,
     `addExecutionLedger_zero_right`, `addExecutionLedger_comm`, `addExecutionLedger_assoc`),
     componentwise monotonicity (`addExecutionLedger_mono`), and upper-bound inclusions
     (`le_addExecutionLedger_left`, `le_addExecutionLedger_right`).
   - Proves the exact distributivity of scalar ledger multiplication over addition:
     `scaleExecutionLedger_add : scaleExecutionLedger (S₁ + S₂) L =
       addExecutionLedger (scaleExecutionLedger S₁ L) (scaleExecutionLedger S₂ L)` and
     `scaleExecutionLedger_succ : scaleExecutionLedger (S + 1) L =
       addExecutionLedger (scaleExecutionLedger S L) L`.
   - Proves the step-by-step range-sum recursion
     `finsetSumExecutionLedger_range_succ : finsetSumExecutionLedger (Finset.range (j + 1)) f =
       addExecutionLedger (finsetSumExecutionLedger (Finset.range j) f) (f j)`.

2. **Part 2 — Canonical Coalescing `(m, K)` and Rational Refresh-Horizon `(den, K)` Cumulative
   Cesàro Ensemble Envelopes**:
   - Defines `canonicalCoalescingCesaroSampleCount`, `rationalRefreshHorizonCesaroSampleCount`,
     `canonicalSwapRefresh3CesaroSampleCount`, and `canonicalLazyRefresh3CesaroSampleCount`,
     proving their exact closed-form formulas (`*_eq`), strict positivity (`pos_*`), and
     monotonicity (`*_mono`).
   - Defines the 5-level cumulative Cesàro execution envelopes for the canonical `(m, K)`
     coalescing regime (`canonicalCoalescingCesaroCumulative*Envelope`) and the rational
     refresh-horizon `(den, K)` regime (`rationalRefreshHorizonCesaroCumulative*Envelope`).
   - Proves single-trajectory-to-cumulative domination (`*_le_cesaroCumulative`), the 5-level
     cumulative chains (`canonicalCoalescing_cesaroCumulative_five_level_chain` and
     `rationalRefreshHorizon_cesaroCumulative_five_level_chain`), and parameter monotonicity
     (`*_mono_m`, `*_mono_den`, `*_mono_K`).

3. **Part 3 — Four-Regime Cumulative Cesàro Monotonic Chain & Marginal Sample-Increment
   Decomposition**:
   - Proves `canonicalCoalescingCesaroCumulative_le_rationalRefreshHorizon`: for `1 ≤ den`, the
     unit-horizon coalescing cumulative Cesàro envelopes are componentwise dominated by the
     general rational refresh-horizon cumulative Cesàro envelopes across all 5 complexity levels.
   - Proves the marginal sample-increment ledger decompositions
     `scaleExecutionLedger_iteratedConvexMixtureCesaroSampleCount_succ_K` and
     `scaleExecutionLedger_canonicalCoalescingCesaroSampleCount_succ_K`, splitting the `K ↦ K + 1`
     sample-count multiplier into the base `K` ensemble ledger plus the `2 * r_step * N_ε`
     (resp. `2`) marginal sample block.
   - Proves the four-regime cumulative Cesàro dominance theorem
     `grandDAG_four_canonical_regimes_cesaroCumulative_chain`.

4. **Part 4 — Master Synthesis Theorem
   (`grandDAG_multiSample_cesaro_bit_and_gate_master_synthesis`)**:
   - Packages the additive ledger algebra, range-sum recursion, marginal sample-increment
     decomposition, 5-level cumulative Cesàro chains, and four-regime cumulative dominance into a
     single self-contained theorem.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGMultiSampleCesaroBitAndGateSynthesis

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
open DyadicPattern
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Componentwise Ledger Addition & Additive Decomposition -/

/-- The all-zero `TotalExecutionLedger` (additive identity for `addExecutionLedger`). -/
def zeroExecutionLedger : TotalExecutionLedger where
  descriptorBits := 0
  hostScale := 0
  layoutWidth := 0
  wordGates := 0
  initialEmitBudgetBits := 0
  driverLoopBudgetBits := 0
  initialEmitTM0Steps := 0
  transcriptControllerSteps := 0
  transcriptTM0Steps := 0
  quantumQueries := 0
  quantumGates := 0
  quantumMeasurements := 0

/-- Componentwise addition of two `TotalExecutionLedger` records across all 12 classical and
quantum resource fields. -/
def addExecutionLedger (L₁ L₂ : TotalExecutionLedger) : TotalExecutionLedger where
  descriptorBits := L₁.descriptorBits + L₂.descriptorBits
  hostScale := L₁.hostScale + L₂.hostScale
  layoutWidth := L₁.layoutWidth + L₂.layoutWidth
  wordGates := L₁.wordGates + L₂.wordGates
  initialEmitBudgetBits := L₁.initialEmitBudgetBits + L₂.initialEmitBudgetBits
  driverLoopBudgetBits := L₁.driverLoopBudgetBits + L₂.driverLoopBudgetBits
  initialEmitTM0Steps := L₁.initialEmitTM0Steps + L₂.initialEmitTM0Steps
  transcriptControllerSteps := L₁.transcriptControllerSteps + L₂.transcriptControllerSteps
  transcriptTM0Steps := L₁.transcriptTM0Steps + L₂.transcriptTM0Steps
  quantumQueries := L₁.quantumQueries + L₂.quantumQueries
  quantumGates := L₁.quantumGates + L₂.quantumGates
  quantumMeasurements := L₁.quantumMeasurements + L₂.quantumMeasurements

/-- Left additive identity for `addExecutionLedger`. -/
theorem addExecutionLedger_zero_left (L : TotalExecutionLedger) :
    addExecutionLedger zeroExecutionLedger L = L := by
  cases L
  simp [addExecutionLedger, zeroExecutionLedger]

/-- Right additive identity for `addExecutionLedger`. -/
theorem addExecutionLedger_zero_right (L : TotalExecutionLedger) :
    addExecutionLedger L zeroExecutionLedger = L := by
  cases L
  simp [addExecutionLedger, zeroExecutionLedger]

/-- Commutativity of `addExecutionLedger`. -/
theorem addExecutionLedger_comm (L₁ L₂ : TotalExecutionLedger) :
    addExecutionLedger L₁ L₂ = addExecutionLedger L₂ L₁ := by
  cases L₁; cases L₂
  simp [addExecutionLedger, Nat.add_comm]

/-- Associativity of `addExecutionLedger`. -/
theorem addExecutionLedger_assoc (L₁ L₂ L₃ : TotalExecutionLedger) :
    addExecutionLedger (addExecutionLedger L₁ L₂) L₃ =
      addExecutionLedger L₁ (addExecutionLedger L₂ L₃) := by
  cases L₁; cases L₂; cases L₃
  simp [addExecutionLedger, Nat.add_assoc]

/-- Componentwise monotonicity of `addExecutionLedger` in both ledger arguments. -/
theorem addExecutionLedger_mono {L₁ L₁' L₂ L₂' : TotalExecutionLedger}
    (h₁ : L₁.Le L₁') (h₂ : L₂.Le L₂') :
    (addExecutionLedger L₁ L₂).Le (addExecutionLedger L₁' L₂') :=
  ⟨Nat.add_le_add h₁.1 h₂.1,
   Nat.add_le_add h₁.2.1 h₂.2.1,
   Nat.add_le_add h₁.2.2.1 h₂.2.2.1,
   Nat.add_le_add h₁.2.2.2.1 h₂.2.2.2.1,
   Nat.add_le_add h₁.2.2.2.2.1 h₂.2.2.2.2.1,
   Nat.add_le_add h₁.2.2.2.2.2.1 h₂.2.2.2.2.2.1,
   Nat.add_le_add h₁.2.2.2.2.2.2.1 h₂.2.2.2.2.2.2.1,
   Nat.add_le_add h₁.2.2.2.2.2.2.2.1 h₂.2.2.2.2.2.2.2.1,
   Nat.add_le_add h₁.2.2.2.2.2.2.2.2.1 h₂.2.2.2.2.2.2.2.2.1,
   Nat.add_le_add h₁.2.2.2.2.2.2.2.2.2.1 h₂.2.2.2.2.2.2.2.2.2.1,
   Nat.add_le_add h₁.2.2.2.2.2.2.2.2.2.2.1 h₂.2.2.2.2.2.2.2.2.2.2.1,
   Nat.add_le_add h₁.2.2.2.2.2.2.2.2.2.2.2 h₂.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Every ledger `L₁` is componentwise bounded by `addExecutionLedger L₁ L₂`. -/
theorem le_addExecutionLedger_left (L₁ L₂ : TotalExecutionLedger) :
    L₁.Le (addExecutionLedger L₁ L₂) :=
  ⟨Nat.le_add_right _ _,
   Nat.le_add_right _ _,
   Nat.le_add_right _ _,
   Nat.le_add_right _ _,
   Nat.le_add_right _ _,
   Nat.le_add_right _ _,
   Nat.le_add_right _ _,
   Nat.le_add_right _ _,
   Nat.le_add_right _ _,
   Nat.le_add_right _ _,
   Nat.le_add_right _ _,
   Nat.le_add_right _ _⟩

/-- Every ledger `L₂` is componentwise bounded by `addExecutionLedger L₁ L₂`. -/
theorem le_addExecutionLedger_right (L₁ L₂ : TotalExecutionLedger) :
    L₂.Le (addExecutionLedger L₁ L₂) :=
  ⟨Nat.le_add_left _ _,
   Nat.le_add_left _ _,
   Nat.le_add_left _ _,
   Nat.le_add_left _ _,
   Nat.le_add_left _ _,
   Nat.le_add_left _ _,
   Nat.le_add_left _ _,
   Nat.le_add_left _ _,
   Nat.le_add_left _ _,
   Nat.le_add_left _ _,
   Nat.le_add_left _ _,
   Nat.le_add_left _ _⟩

/-- Distributivity of `scaleExecutionLedger` over scalar addition `S₁ + S₂`. -/
theorem scaleExecutionLedger_add (S₁ S₂ : ℕ) (L : TotalExecutionLedger) :
    scaleExecutionLedger (S₁ + S₂) L =
      addExecutionLedger (scaleExecutionLedger S₁ L) (scaleExecutionLedger S₂ L) := by
  cases L
  simp [scaleExecutionLedger, addExecutionLedger, Nat.add_mul]

/-- Successor decomposition of `scaleExecutionLedger`: scaling by `S + 1` adds one copy of `L`
to `scaleExecutionLedger S L`. -/
theorem scaleExecutionLedger_succ (S : ℕ) (L : TotalExecutionLedger) :
    scaleExecutionLedger (S + 1) L =
      addExecutionLedger (scaleExecutionLedger S L) L := by
  rw [scaleExecutionLedger_add, scaleExecutionLedger_one]

/-- Empty range sum of execution ledgers equals `zeroExecutionLedger`. -/
theorem finsetSumExecutionLedger_range_zero (f : ℕ → TotalExecutionLedger) :
    finsetSumExecutionLedger (Finset.range 0) f = zeroExecutionLedger := by
  simp [finsetSumExecutionLedger, zeroExecutionLedger]

/-- Step-by-step range-sum recursion for `finsetSumExecutionLedger`: summing `f` over
`Finset.range (j + 1)` equals `addExecutionLedger (finsetSumExecutionLedger (Finset.range j) f) (f j)`. -/
theorem finsetSumExecutionLedger_range_succ (j : ℕ) (f : ℕ → TotalExecutionLedger) :
    finsetSumExecutionLedger (Finset.range (j + 1)) f =
      addExecutionLedger (finsetSumExecutionLedger (Finset.range j) f) (f j) := by
  simp [finsetSumExecutionLedger, addExecutionLedger, Finset.sum_range_succ]

/-! ## Part 2: Canonical Coalescing `(m, K)` and Rational Refresh-Horizon `(den, K)` Cumulative Envelopes -/

/-! ### 2.1 Canonical Coalescing `(m, K)` Sample Counts & 5-Level Cumulative Cesàro Envelopes -/

/-- Number of Cesàro sample trajectories `j(m, K) + 1` for the canonical `(m, K)` coalescing
regime (`r_step = 1, N_ε = 1, B_c = m`). -/
def canonicalCoalescingCesaroSampleCount (m K : ℕ) : ℕ :=
  canonicalCoalescingMixingSteps m K + 1

/-- Exact closed-form formula for `canonicalCoalescingCesaroSampleCount`:
`canonicalCoalescingCesaroSampleCount m K = m + 2 * (K + 1) + 1`. -/
theorem canonicalCoalescingCesaroSampleCount_eq (m K : ℕ) :
    canonicalCoalescingCesaroSampleCount m K = m + 2 * (K + 1) + 1 := by
  unfold canonicalCoalescingCesaroSampleCount canonicalCoalescingMixingSteps
  rw [positiveHeightMixingSchedule_eq]
  omega

/-- Marginal per-accuracy-bit increment of `canonicalCoalescingCesaroSampleCount`:
increasing `K` to `K + 1` adds `2` Cesàro sample trajectories. -/
theorem canonicalCoalescingCesaroSampleCount_succ_K (m K : ℕ) :
    canonicalCoalescingCesaroSampleCount m (K + 1) =
      canonicalCoalescingCesaroSampleCount m K + 2 := by
  rw [canonicalCoalescingCesaroSampleCount_eq, canonicalCoalescingCesaroSampleCount_eq]
  omega

/-- Strict positivity of `canonicalCoalescingCesaroSampleCount`. -/
theorem pos_canonicalCoalescingCesaroSampleCount (m K : ℕ) :
    0 < canonicalCoalescingCesaroSampleCount m K :=
  Nat.succ_pos _

/-- Joint `(m, K)`-monotonicity of `canonicalCoalescingCesaroSampleCount`. -/
theorem canonicalCoalescingCesaroSampleCount_mono {m₁ m₂ K₁ K₂ : ℕ}
    (hm : m₁ ≤ m₂) (hK : K₁ ≤ K₂) :
    canonicalCoalescingCesaroSampleCount m₁ K₁ ≤
      canonicalCoalescingCesaroSampleCount m₂ K₂ :=
  Nat.add_le_add_right (canonicalCoalescingMixingSteps_mono hm hK) 1

/-- Canonical `(m, K)` coalescing cumulative Cesàro primitive-table execution envelope. -/
def canonicalCoalescingCesaroCumulativePrimitiveEnvelope
    {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop m K : ℕ) : TotalExecutionLedger :=
  scaleExecutionLedger
    (canonicalCoalescingCesaroSampleCount m K)
    (canonicalCoalescingPrimitiveEnvelope G lookup D C_init C_loop m K)

/-- Canonical `(m, K)` coalescing cumulative Cesàro universal execution envelope. -/
def canonicalCoalescingCesaroCumulativeUniversalEnvelope
    (C_init C_loop m K : ℕ) : TotalExecutionLedger :=
  scaleExecutionLedger
    (canonicalCoalescingCesaroSampleCount m K)
    (canonicalCoalescingUniversalEnvelope C_init C_loop m K)

/-- Canonical `(m, K)` coalescing cumulative Cesàro cardinality-polynomial execution envelope. -/
def canonicalCoalescingCesaroCumulativePolyEnvelope
    (C_init C_loop m K : ℕ) : TotalExecutionLedger :=
  scaleExecutionLedger
    (canonicalCoalescingCesaroSampleCount m K)
    (canonicalCoalescingPolyEnvelope C_init C_loop m K)

/-- Canonical `(m, K)` coalescing cumulative Cesàro asymptotic host-scale execution envelope. -/
def canonicalCoalescingCesaroCumulativeAsymptoticEnvelope
    (C_init C_loop m K : ℕ) : TotalExecutionLedger :=
  scaleExecutionLedger
    (canonicalCoalescingCesaroSampleCount m K)
    (canonicalCoalescingAsymptoticEnvelope C_init C_loop m K)

/-- Canonical `(m, K)` coalescing cumulative Cesàro bivariate degree execution envelope. -/
def canonicalCoalescingCesaroCumulativeBivariateEnvelope
    (C_init C_loop m K : ℕ) : TotalExecutionLedger :=
  scaleExecutionLedger
    (canonicalCoalescingCesaroSampleCount m K)
    (canonicalCoalescingBivariateEnvelope C_init C_loop m K)

theorem canonicalCoalescingPrimitive_le_cesaroCumulative
    {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop m K : ℕ) :
    (canonicalCoalescingPrimitiveEnvelope G lookup D C_init C_loop m K).Le
      (canonicalCoalescingCesaroCumulativePrimitiveEnvelope G lookup D C_init C_loop m K) :=
  le_scaleExecutionLedger_of_pos (pos_canonicalCoalescingCesaroSampleCount m K) _

theorem canonicalCoalescingUniversal_le_cesaroCumulative (C_init C_loop m K : ℕ) :
    (canonicalCoalescingUniversalEnvelope C_init C_loop m K).Le
      (canonicalCoalescingCesaroCumulativeUniversalEnvelope C_init C_loop m K) :=
  le_scaleExecutionLedger_of_pos (pos_canonicalCoalescingCesaroSampleCount m K) _

theorem canonicalCoalescingPoly_le_cesaroCumulative (C_init C_loop m K : ℕ) :
    (canonicalCoalescingPolyEnvelope C_init C_loop m K).Le
      (canonicalCoalescingCesaroCumulativePolyEnvelope C_init C_loop m K) :=
  le_scaleExecutionLedger_of_pos (pos_canonicalCoalescingCesaroSampleCount m K) _

theorem canonicalCoalescingAsymptotic_le_cesaroCumulative (C_init C_loop m K : ℕ) :
    (canonicalCoalescingAsymptoticEnvelope C_init C_loop m K).Le
      (canonicalCoalescingCesaroCumulativeAsymptoticEnvelope C_init C_loop m K) :=
  le_scaleExecutionLedger_of_pos (pos_canonicalCoalescingCesaroSampleCount m K) _

theorem canonicalCoalescingBivariate_le_cesaroCumulative (C_init C_loop m K : ℕ) :
    (canonicalCoalescingBivariateEnvelope C_init C_loop m K).Le
      (canonicalCoalescingCesaroCumulativeBivariateEnvelope C_init C_loop m K) :=
  le_scaleExecutionLedger_of_pos (pos_canonicalCoalescingCesaroSampleCount m K) _

/-- Five-level cumulative Cesàro execution hierarchy for the canonical `(m, K)` coalescing regime
(`0 < m`). -/
theorem canonicalCoalescing_cesaroCumulative_five_level_chain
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
    prim.Le univ ∧
    univ.Le poly ∧
    poly.Le asymp ∧
    asymp.Le bivar ∧
    prim.Le poly ∧
    prim.Le asymp ∧
    prim.Le bivar := by
  have hChain := canonicalCoalescing_envelope_five_level_chain G lookup D hm C_init C_loop K
  let S_Ces := canonicalCoalescingCesaroSampleCount m K
  exact ⟨scaleExecutionLedger_mono_right S_Ces hChain.1,
    scaleExecutionLedger_mono_right S_Ces hChain.2.1,
    scaleExecutionLedger_mono_right S_Ces hChain.2.2.1,
    scaleExecutionLedger_mono_right S_Ces hChain.2.2.2.1,
    scaleExecutionLedger_mono_right S_Ces hChain.2.2.2.2.1,
    scaleExecutionLedger_mono_right S_Ces hChain.2.2.2.2.2.1,
    scaleExecutionLedger_mono_right S_Ces hChain.2.2.2.2.2.2⟩

/-- Joint `(C_init, C_loop, m, K)`-monotonicity of
`canonicalCoalescingCesaroCumulativeBivariateEnvelope`. -/
theorem canonicalCoalescingCesaroCumulativeBivariateEnvelope_mono
    {C_init₁ C_init₂ C_loop₁ C_loop₂ m₁ m₂ K₁ K₂ : ℕ}
    (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂)
    (hm : m₁ ≤ m₂) (hK : K₁ ≤ K₂) :
    (canonicalCoalescingCesaroCumulativeBivariateEnvelope C_init₁ C_loop₁ m₁ K₁).Le
      (canonicalCoalescingCesaroCumulativeBivariateEnvelope C_init₂ C_loop₂ m₂ K₂) :=
  scaleExecutionLedger_mono
    (canonicalCoalescingCesaroSampleCount_mono hm hK)
    (canonicalCoalescingBivariateEnvelope_mono hCi hCl hm hK)

theorem canonicalCoalescingCesaroCumulativeBivariateEnvelope_mono_m
    {C_init C_loop m₁ m₂ K : ℕ} (hm : m₁ ≤ m₂) :
    (canonicalCoalescingCesaroCumulativeBivariateEnvelope C_init C_loop m₁ K).Le
      (canonicalCoalescingCesaroCumulativeBivariateEnvelope C_init C_loop m₂ K) :=
  canonicalCoalescingCesaroCumulativeBivariateEnvelope_mono le_rfl le_rfl hm le_rfl

theorem canonicalCoalescingCesaroCumulativeBivariateEnvelope_mono_K
    {C_init C_loop m K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (canonicalCoalescingCesaroCumulativeBivariateEnvelope C_init C_loop m K₁).Le
      (canonicalCoalescingCesaroCumulativeBivariateEnvelope C_init C_loop m K₂) :=
  canonicalCoalescingCesaroCumulativeBivariateEnvelope_mono le_rfl le_rfl le_rfl hK

/-! ### 2.2 Rational Refresh-Horizon `(den, K)` and 3-State Refresh Sample Counts & Envelopes -/

/-- Number of Cesàro sample trajectories `j(r_step, den, B_c, K) + 1` parameterized by the
rational refresh-rate denominator `den = N_ε`. -/
def rationalRefreshHorizonCesaroSampleCount (r_step den B_c K : ℕ) : ℕ :=
  rationalRefreshHorizonMixingSteps r_step den B_c K + 1

/-- Exact closed-form formula for `rationalRefreshHorizonCesaroSampleCount`:
`rationalRefreshHorizonCesaroSampleCount r_step den B_c K = r_step * den * (B_c + 2 * (K + 1)) + 1`. -/
theorem rationalRefreshHorizonCesaroSampleCount_eq (r_step den B_c K : ℕ) :
    rationalRefreshHorizonCesaroSampleCount r_step den B_c K =
      r_step * den * (B_c + 2 * (K + 1)) + 1 :=
  iteratedConvexMixtureCesaroSampleCount_eq r_step den B_c K

/-- Strict positivity of `rationalRefreshHorizonCesaroSampleCount`. -/
theorem pos_rationalRefreshHorizonCesaroSampleCount (r_step den B_c K : ℕ) :
    0 < rationalRefreshHorizonCesaroSampleCount r_step den B_c K :=
  Nat.succ_pos _

/-- Monotonicity of `rationalRefreshHorizonCesaroSampleCount` in the refresh denominator `den`. -/
theorem rationalRefreshHorizonCesaroSampleCount_mono_den
    {r_step den₁ den₂ B_c K : ℕ} (hden : den₁ ≤ den₂) :
    rationalRefreshHorizonCesaroSampleCount r_step den₁ B_c K ≤
      rationalRefreshHorizonCesaroSampleCount r_step den₂ B_c K :=
  Nat.add_le_add_right (rationalRefreshHorizonMixingSteps_mono_den hden) 1

/-- Monotonicity of `rationalRefreshHorizonCesaroSampleCount` in target accuracy `K`. -/
theorem rationalRefreshHorizonCesaroSampleCount_mono_K
    {r_step den B_c K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    rationalRefreshHorizonCesaroSampleCount r_step den B_c K₁ ≤
      rationalRefreshHorizonCesaroSampleCount r_step den B_c K₂ :=
  iteratedConvexMixtureCesaroSampleCount_mono_K hK

/-- Number of Cesàro sample trajectories for the canonical 3-state refresh-swap family
(`r_step = 1, B_c = 2`). -/
def canonicalSwapRefresh3CesaroSampleCount (N_ε K : ℕ) : ℕ :=
  canonicalSwapRefresh3MixingSteps N_ε K + 1

/-- Exact closed-form formula for `canonicalSwapRefresh3CesaroSampleCount`:
`canonicalSwapRefresh3CesaroSampleCount N_ε K = N_ε * (2 + 2 * (K + 1)) + 1`. -/
theorem canonicalSwapRefresh3CesaroSampleCount_eq (N_ε K : ℕ) :
    canonicalSwapRefresh3CesaroSampleCount N_ε K = N_ε * (2 + 2 * (K + 1)) + 1 := by
  unfold canonicalSwapRefresh3CesaroSampleCount canonicalSwapRefresh3MixingSteps
  rw [positiveHeightMixingSchedule_eq]
  simp

/-- Number of Cesàro sample trajectories for the canonical 3-state lazy-refresh family
(`r_step = 1, B_c = 2`). -/
def canonicalLazyRefresh3CesaroSampleCount (N_ε K : ℕ) : ℕ :=
  canonicalLazyRefresh3MixingSteps N_ε K + 1

/-- Exact closed-form formula for `canonicalLazyRefresh3CesaroSampleCount`:
`canonicalLazyRefresh3CesaroSampleCount N_ε K = N_ε * (2 + 2 * (K + 1)) + 1`. -/
theorem canonicalLazyRefresh3CesaroSampleCount_eq (N_ε K : ℕ) :
    canonicalLazyRefresh3CesaroSampleCount N_ε K = N_ε * (2 + 2 * (K + 1)) + 1 :=
  canonicalSwapRefresh3CesaroSampleCount_eq N_ε K

/-- Cumulative Cesàro primitive-table execution envelope parameterized by the rational
refresh-rate denominator `den = N_ε`. -/
def rationalRefreshHorizonCesaroCumulativePrimitiveEnvelope
    {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop p r_step den B_c B_M K : ℕ) : TotalExecutionLedger :=
  scaleExecutionLedger
    (rationalRefreshHorizonCesaroSampleCount r_step den B_c K)
    (rationalRefreshHorizonPrimitiveEnvelope m B R J G lookup D C_init C_loop p r_step den B_c B_M K)

/-- Cumulative Cesàro universal execution envelope parameterized by the rational refresh-rate
denominator `den = N_ε`. -/
def rationalRefreshHorizonCesaroCumulativeUniversalEnvelope
    (m B R J C_init C_loop p r_step den B_c B_M K : ℕ) : TotalExecutionLedger :=
  scaleExecutionLedger
    (rationalRefreshHorizonCesaroSampleCount r_step den B_c K)
    (rationalRefreshHorizonUniversalEnvelope m B R J C_init C_loop p r_step den B_c B_M K)

/-- Cumulative Cesàro cardinality-polynomial execution envelope parameterized by the rational
refresh-rate denominator `den = N_ε`. -/
def rationalRefreshHorizonCesaroCumulativePolyEnvelope
    (m B R J C_init C_loop p r_step den B_c B_M K : ℕ) : TotalExecutionLedger :=
  scaleExecutionLedger
    (rationalRefreshHorizonCesaroSampleCount r_step den B_c K)
    (rationalRefreshHorizonPolyEnvelope m B R J C_init C_loop p r_step den B_c B_M K)

/-- Cumulative Cesàro asymptotic host-scale execution envelope parameterized by the rational
refresh-rate denominator `den = N_ε`. -/
def rationalRefreshHorizonCesaroCumulativeAsymptoticEnvelope
    (m B R J C_init C_loop p r_step den B_c B_M K : ℕ) : TotalExecutionLedger :=
  scaleExecutionLedger
    (rationalRefreshHorizonCesaroSampleCount r_step den B_c K)
    (rationalRefreshHorizonAsymptoticEnvelope m B R J C_init C_loop p r_step den B_c B_M K)

/-- Cumulative Cesàro bivariate degree execution envelope parameterized by the rational
refresh-rate denominator `den = N_ε`. -/
def rationalRefreshHorizonCesaroCumulativeBivariateEnvelope
    (m B R J C_init C_loop p r_step den B_c B_M K : ℕ) : TotalExecutionLedger :=
  scaleExecutionLedger
    (rationalRefreshHorizonCesaroSampleCount r_step den B_c K)
    (rationalRefreshHorizonBivariateEnvelope m B R J C_init C_loop p r_step den B_c B_M K)

theorem rationalRefreshHorizonPrimitive_le_cesaroCumulative
    {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop p r_step den B_c B_M K : ℕ) :
    (rationalRefreshHorizonPrimitiveEnvelope m B R J G lookup D
        C_init C_loop p r_step den B_c B_M K).Le
      (rationalRefreshHorizonCesaroCumulativePrimitiveEnvelope m B R J G lookup D
        C_init C_loop p r_step den B_c B_M K) :=
  le_scaleExecutionLedger_of_pos
    (pos_rationalRefreshHorizonCesaroSampleCount r_step den B_c K) _

theorem rationalRefreshHorizonUniversal_le_cesaroCumulative
    (m B R J C_init C_loop p r_step den B_c B_M K : ℕ) :
    (rationalRefreshHorizonUniversalEnvelope m B R J C_init C_loop p r_step den B_c B_M K).Le
      (rationalRefreshHorizonCesaroCumulativeUniversalEnvelope
        m B R J C_init C_loop p r_step den B_c B_M K) :=
  le_scaleExecutionLedger_of_pos
    (pos_rationalRefreshHorizonCesaroSampleCount r_step den B_c K) _

theorem rationalRefreshHorizonPoly_le_cesaroCumulative
    (m B R J C_init C_loop p r_step den B_c B_M K : ℕ) :
    (rationalRefreshHorizonPolyEnvelope m B R J C_init C_loop p r_step den B_c B_M K).Le
      (rationalRefreshHorizonCesaroCumulativePolyEnvelope
        m B R J C_init C_loop p r_step den B_c B_M K) :=
  le_scaleExecutionLedger_of_pos
    (pos_rationalRefreshHorizonCesaroSampleCount r_step den B_c K) _

theorem rationalRefreshHorizonAsymptotic_le_cesaroCumulative
    (m B R J C_init C_loop p r_step den B_c B_M K : ℕ) :
    (rationalRefreshHorizonAsymptoticEnvelope m B R J C_init C_loop p r_step den B_c B_M K).Le
      (rationalRefreshHorizonCesaroCumulativeAsymptoticEnvelope
        m B R J C_init C_loop p r_step den B_c B_M K) :=
  le_scaleExecutionLedger_of_pos
    (pos_rationalRefreshHorizonCesaroSampleCount r_step den B_c K) _

theorem rationalRefreshHorizonBivariate_le_cesaroCumulative
    (m B R J C_init C_loop p r_step den B_c B_M K : ℕ) :
    (rationalRefreshHorizonBivariateEnvelope m B R J C_init C_loop p r_step den B_c B_M K).Le
      (rationalRefreshHorizonCesaroCumulativeBivariateEnvelope
        m B R J C_init C_loop p r_step den B_c B_M K) :=
  le_scaleExecutionLedger_of_pos
    (pos_rationalRefreshHorizonCesaroSampleCount r_step den B_c K) _

/-- Five-level cumulative Cesàro execution hierarchy for the rational refresh-horizon family. -/
theorem rationalRefreshHorizon_cesaroCumulative_five_level_chain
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
    prim.Le univ ∧
    univ.Le poly ∧
    poly.Le asymp ∧
    asymp.Le bivar ∧
    prim.Le poly ∧
    prim.Le asymp ∧
    prim.Le bivar := by
  have hChain := rationalRefreshHorizon_envelope_five_level_chain (m := m) (B := B)
    G lookup D C_init C_loop r_step den B_c B_M K hcap
  let S_Ces := rationalRefreshHorizonCesaroSampleCount r_step den B_c K
  exact ⟨scaleExecutionLedger_mono_right S_Ces hChain.1,
    scaleExecutionLedger_mono_right S_Ces hChain.2.1,
    scaleExecutionLedger_mono_right S_Ces hChain.2.2.1,
    scaleExecutionLedger_mono_right S_Ces hChain.2.2.2.1,
    scaleExecutionLedger_mono_right S_Ces hChain.2.2.2.2.1,
    scaleExecutionLedger_mono_right S_Ces hChain.2.2.2.2.2.1,
    scaleExecutionLedger_mono_right S_Ces hChain.2.2.2.2.2.2⟩

/-- Monotonicity of `rationalRefreshHorizonCesaroCumulativeBivariateEnvelope` in `den₁ ≤ den₂`. -/
theorem rationalRefreshHorizonCesaroCumulativeBivariateEnvelope_mono_den
    {m B R J C_init C_loop p r_step den₁ den₂ B_c B_M K : ℕ}
    (hden : den₁ ≤ den₂) :
    (rationalRefreshHorizonCesaroCumulativeBivariateEnvelope
        m B R J C_init C_loop p r_step den₁ B_c B_M K).Le
      (rationalRefreshHorizonCesaroCumulativeBivariateEnvelope
        m B R J C_init C_loop p r_step den₂ B_c B_M K) :=
  scaleExecutionLedger_mono
    (rationalRefreshHorizonCesaroSampleCount_mono_den hden)
    (rationalRefreshHorizonBivariateEnvelope_mono_den hden)

/-- Monotonicity of `rationalRefreshHorizonCesaroCumulativeBivariateEnvelope` in `K₁ ≤ K₂`. -/
theorem rationalRefreshHorizonCesaroCumulativeBivariateEnvelope_mono_K
    {m B R J C_init C_loop p r_step den B_c B_M K₁ K₂ : ℕ}
    (hK : K₁ ≤ K₂) :
    (rationalRefreshHorizonCesaroCumulativeBivariateEnvelope
        m B R J C_init C_loop p r_step den B_c B_M K₁).Le
      (rationalRefreshHorizonCesaroCumulativeBivariateEnvelope
        m B R J C_init C_loop p r_step den B_c B_M K₂) :=
  scaleExecutionLedger_mono
    (rationalRefreshHorizonCesaroSampleCount_mono_K hK)
    (bivariateLogDegreeEnvelope_mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
      le_rfl le_rfl le_rfl le_rfl le_rfl hK)

/-! ## Part 3: Four-Regime Cumulative Cesàro Monotonic Chain & Marginal Sample Decomposition -/

/-- Cross-regime cumulative Cesàro dominance of unit-horizon coalescing (`N_ε = 1`) by any
general rational refresh-horizon (`1 ≤ den`) across sample counts and all five cumulative
Cesàro execution envelopes. -/
theorem canonicalCoalescingCesaroCumulative_le_rationalRefreshHorizon
    {n κ m den : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (hden : 1 ≤ den) (C_init C_loop K : ℕ) :
    canonicalCoalescingCesaroSampleCount m K ≤
      rationalRefreshHorizonCesaroSampleCount 1 den m K ∧
    (canonicalCoalescingCesaroCumulativePrimitiveEnvelope G lookup D C_init C_loop m K).Le
      (rationalRefreshHorizonCesaroCumulativePrimitiveEnvelope m m m 0 G lookup D
        C_init C_loop (m - 1) 1 den m (2 * m) K) ∧
    (canonicalCoalescingCesaroCumulativeUniversalEnvelope C_init C_loop m K).Le
      (rationalRefreshHorizonCesaroCumulativeUniversalEnvelope m m m 0
        C_init C_loop (m - 1) 1 den m (2 * m) K) ∧
    (canonicalCoalescingCesaroCumulativePolyEnvelope C_init C_loop m K).Le
      (rationalRefreshHorizonCesaroCumulativePolyEnvelope m m m 0
        C_init C_loop (m - 1) 1 den m (2 * m) K) ∧
    (canonicalCoalescingCesaroCumulativeAsymptoticEnvelope C_init C_loop m K).Le
      (rationalRefreshHorizonCesaroCumulativeAsymptoticEnvelope m m m 0
        C_init C_loop (m - 1) 1 den m (2 * m) K) ∧
    (canonicalCoalescingCesaroCumulativeBivariateEnvelope C_init C_loop m K).Le
      (rationalRefreshHorizonCesaroCumulativeBivariateEnvelope m m m 0
        C_init C_loop (m - 1) 1 den m (2 * m) K) := by
  have hS : canonicalCoalescingCesaroSampleCount m K ≤
      rationalRefreshHorizonCesaroSampleCount 1 den m K :=
    rationalRefreshHorizonCesaroSampleCount_mono_den hden
  have hBase := canonicalCoalescing_le_rationalRefreshHorizon (m := m) G lookup D hden C_init C_loop K
  exact ⟨hS,
    scaleExecutionLedger_mono hS hBase.2.2.2.2.2.1,
    scaleExecutionLedger_mono hS hBase.2.2.2.2.2.2.1,
    scaleExecutionLedger_mono hS hBase.2.2.2.2.2.2.2.1,
    scaleExecutionLedger_mono hS hBase.2.2.2.2.2.2.2.2.1,
    scaleExecutionLedger_mono hS hBase.2.2.2.2.2.2.2.2.2⟩

/-- Marginal sample-increment additive decomposition for `iteratedConvexMixtureCesaroSampleCount`:
scaling any ledger `L` by `S_Ces(K + 1)` decomposes into `scaleExecutionLedger (S_Ces K) L` plus
the marginal sample block `scaleExecutionLedger (2 * r_step * N_ε) L`. -/
theorem scaleExecutionLedger_iteratedConvexMixtureCesaroSampleCount_succ_K
    (r_step N_ε B_c K : ℕ) (L : TotalExecutionLedger) :
    scaleExecutionLedger (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c (K + 1)) L =
      addExecutionLedger
        (scaleExecutionLedger (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K) L)
        (scaleExecutionLedger (2 * r_step * N_ε) L) := by
  rw [iteratedConvexMixtureCesaroSampleCount_succ_K, scaleExecutionLedger_add]

/-- Marginal sample-increment additive decomposition for `canonicalCoalescingCesaroSampleCount`:
scaling any ledger `L` by `S_coal(m, K + 1)` decomposes into `scaleExecutionLedger (S_coal m K) L`
plus the `2`-trajectory marginal block `scaleExecutionLedger 2 L`. -/
theorem scaleExecutionLedger_canonicalCoalescingCesaroSampleCount_succ_K
    (m K : ℕ) (L : TotalExecutionLedger) :
    scaleExecutionLedger (canonicalCoalescingCesaroSampleCount m (K + 1)) L =
      addExecutionLedger
        (scaleExecutionLedger (canonicalCoalescingCesaroSampleCount m K) L)
        (scaleExecutionLedger 2 L) := by
  rw [canonicalCoalescingCesaroSampleCount_succ_K, scaleExecutionLedger_add]

/-- Four-Regime Cumulative Cesàro Monotonic Comparison Chain uniting:
1. Regime I (`H = 0` singleton gate polynomial bound `cardinalitySingletonGatePoly m`),
2. Regime II (`canonicalCoalescing` at `N_ε = 1` dominated by `rationalRefreshHorizon` at `1 ≤ den`
   across both primitive and bivariate cumulative Cesàro envelopes), and
3. Regime III vs. Regime IV (`canonicalSwapRefresh3` at `d = 1` dominated by
   `canonicalLazyRefresh3` at `d = 2` across all `(C_init₁ ≤ C_init₂, C_loop₁ ≤ C_loop₂,
   B₁ ≤ B₂, N₁ ≤ N₂, K₁ ≤ K₂)`). -/
theorem grandDAG_four_canonical_regimes_cesaroCumulative_chain :
    -- (I) H = 0 singleton gate polynomial bound on identitySource
    (∀ (n m L : ℕ)
      (e : GrandDAGWord.Wires m 0 0
        (synthPreimageBlock m 0 0 (identityWeightedSlots n 1).lookup).nodes
        (GrandDAGScan.block (synthImageBlock (identityGrandRep n) m 0)
          (synthPreimageBlock m 0 0 (identityWeightedSlots n 1).lookup)).nodes ↪ Fin L),
      (universalSingletonWord (identityGrandRep n) (identityWeightedSlots n 1) e).length ≤
        cardinalitySingletonGatePoly m) ∧
    -- (II) Coalescing (N_ε = 1) ≤ Rational Refresh-Horizon (1 ≤ den) cumulative Cesàro envelopes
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
    -- (III) SwapRefresh3 (d = 1) ≤ LazyRefresh3 (d = 2) cumulative Cesàro bivariate dominance
    (∀ {C_init₁ C_init₂ C_loop₁ C_loop₂ B₁ B₂ N₁ N₂ K₁ K₂ : ℕ},
      C_init₁ ≤ C_init₂ →
      C_loop₁ ≤ C_loop₂ →
      B₁ ≤ B₂ →
      N₁ ≤ N₂ →
      K₁ ≤ K₂ →
      (canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope C_init₁ C_loop₁ B₁ N₁ K₁).Le
        (canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope C_init₂ C_loop₂ B₂ N₂ K₂)) := by
  refine ⟨fun n m L e =>
      universalSingletonWord_length_le (identityGrandRep n) (identityWeightedSlots n 1) e,
    fun {n κ m den S} G lookup D hden C_init C_loop K => ?_,
    fun hCi hCl hB hN hK =>
      canonicalSwapRefresh3CesaroCumulative_le_lazyRefresh3 hCi hCl hB hN hK⟩
  have h := canonicalCoalescingCesaroCumulative_le_rationalRefreshHorizon (m := m)
    G lookup D hden C_init C_loop K
  exact ⟨h.1, h.2.1, h.2.2.2.2.2⟩

/-! ## Part 4: Master Multi-Sample Cesàro Bit & Gate Synthesis Theorem -/

/-- Master synthesis theorem uniting:
1. The additive decomposition of `scaleExecutionLedger` (`scaleExecutionLedger_add`), the
   range-sum step recursion (`finsetSumExecutionLedger_range_succ`), and the marginal `K ↦ K + 1`
   sample-increment ledger decomposition
   (`scaleExecutionLedger_iteratedConvexMixtureCesaroSampleCount_succ_K`),
2. The five-level cumulative Cesàro hierarchy for the canonical `(m, K)` coalescing regime
   (`canonicalCoalescing_cesaroCumulative_five_level_chain`) and the rational refresh-horizon
   regime (`rationalRefreshHorizon_cesaroCumulative_five_level_chain`), and
3. The four-regime cumulative Cesàro monotonic dominance chain
   (`grandDAG_four_canonical_regimes_cesaroCumulative_chain`). -/
theorem grandDAG_multiSample_cesaro_bit_and_gate_master_synthesis :
    -- (I) Additive ledger decomposition, Finset.range recursion & marginal K-increment split
    (∀ (S₁ S₂ j r_step N_ε B_c K : ℕ) (L : TotalExecutionLedger) (f : ℕ → TotalExecutionLedger),
      scaleExecutionLedger (S₁ + S₂) L =
        addExecutionLedger (scaleExecutionLedger S₁ L) (scaleExecutionLedger S₂ L) ∧
      finsetSumExecutionLedger (Finset.range (j + 1)) f =
        addExecutionLedger (finsetSumExecutionLedger (Finset.range j) f) (f j) ∧
      scaleExecutionLedger (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c (K + 1)) L =
        addExecutionLedger
          (scaleExecutionLedger (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K) L)
          (scaleExecutionLedger (2 * r_step * N_ε) L)) ∧
    -- (II) Canonical coalescing (m, K) five-level cumulative Cesàro dominance (0 < m)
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
    -- (III) Four-regime cumulative Cesàro dominance (Coalescing ≤ RationalRefresh & SwapRefresh3 ≤ LazyRefresh3)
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
        (canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope C_init C_loop B N₂ K)) := by
  refine ⟨fun S₁ S₂ j r_step N_ε B_c K L f =>
      ⟨scaleExecutionLedger_add S₁ S₂ L,
       finsetSumExecutionLedger_range_succ j f,
       scaleExecutionLedger_iteratedConvexMixtureCesaroSampleCount_succ_K r_step N_ε B_c K L⟩,
    fun G lookup D C_init C_loop K hm =>
      ⟨canonicalCoalescingPrimitive_le_cesaroCumulative G lookup D C_init C_loop _ K,
       (canonicalCoalescing_cesaroCumulative_five_level_chain G lookup D hm C_init C_loop K).2.2.2.2.2.2⟩,
    fun {n κ m den S} G lookup D C_init C_loop B N₁ N₂ K hden hN => ?_⟩
  have hCoal := canonicalCoalescingCesaroCumulative_le_rationalRefreshHorizon (m := m)
    G lookup D hden C_init C_loop K
  exact ⟨hCoal.2.1, hCoal.2.2.2.2.2,
    canonicalSwapRefresh3CesaroCumulative_le_lazyRefresh3 le_rfl le_rfl le_rfl hN le_rfl⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGMultiSampleCesaroBitAndGateSynthesis

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGMultiSampleCesaroBitAndGateSynthesis
  (zeroExecutionLedger
   addExecutionLedger
   addExecutionLedger_zero_left
   addExecutionLedger_zero_right
   addExecutionLedger_comm
   addExecutionLedger_assoc
   addExecutionLedger_mono
   le_addExecutionLedger_left
   le_addExecutionLedger_right
   scaleExecutionLedger_add
   scaleExecutionLedger_succ
   finsetSumExecutionLedger_range_zero
   finsetSumExecutionLedger_range_succ
   canonicalCoalescingCesaroSampleCount
   canonicalCoalescingCesaroSampleCount_eq
   canonicalCoalescingCesaroSampleCount_succ_K
   pos_canonicalCoalescingCesaroSampleCount
   canonicalCoalescingCesaroSampleCount_mono
   canonicalCoalescingCesaroCumulativePrimitiveEnvelope
   canonicalCoalescingCesaroCumulativeUniversalEnvelope
   canonicalCoalescingCesaroCumulativePolyEnvelope
   canonicalCoalescingCesaroCumulativeAsymptoticEnvelope
   canonicalCoalescingCesaroCumulativeBivariateEnvelope
   canonicalCoalescingPrimitive_le_cesaroCumulative
   canonicalCoalescingUniversal_le_cesaroCumulative
   canonicalCoalescingPoly_le_cesaroCumulative
   canonicalCoalescingAsymptotic_le_cesaroCumulative
   canonicalCoalescingBivariate_le_cesaroCumulative
   canonicalCoalescing_cesaroCumulative_five_level_chain
   canonicalCoalescingCesaroCumulativeBivariateEnvelope_mono
   canonicalCoalescingCesaroCumulativeBivariateEnvelope_mono_m
   canonicalCoalescingCesaroCumulativeBivariateEnvelope_mono_K
   rationalRefreshHorizonCesaroSampleCount
   rationalRefreshHorizonCesaroSampleCount_eq
   pos_rationalRefreshHorizonCesaroSampleCount
   rationalRefreshHorizonCesaroSampleCount_mono_den
   rationalRefreshHorizonCesaroSampleCount_mono_K
   canonicalSwapRefresh3CesaroSampleCount
   canonicalSwapRefresh3CesaroSampleCount_eq
   canonicalLazyRefresh3CesaroSampleCount
   canonicalLazyRefresh3CesaroSampleCount_eq
   rationalRefreshHorizonCesaroCumulativePrimitiveEnvelope
   rationalRefreshHorizonCesaroCumulativeUniversalEnvelope
   rationalRefreshHorizonCesaroCumulativePolyEnvelope
   rationalRefreshHorizonCesaroCumulativeAsymptoticEnvelope
   rationalRefreshHorizonCesaroCumulativeBivariateEnvelope
   rationalRefreshHorizonPrimitive_le_cesaroCumulative
   rationalRefreshHorizonUniversal_le_cesaroCumulative
   rationalRefreshHorizonPoly_le_cesaroCumulative
   rationalRefreshHorizonAsymptotic_le_cesaroCumulative
   rationalRefreshHorizonBivariate_le_cesaroCumulative
   rationalRefreshHorizon_cesaroCumulative_five_level_chain
   rationalRefreshHorizonCesaroCumulativeBivariateEnvelope_mono_den
   rationalRefreshHorizonCesaroCumulativeBivariateEnvelope_mono_K
   canonicalCoalescingCesaroCumulative_le_rationalRefreshHorizon
   scaleExecutionLedger_iteratedConvexMixtureCesaroSampleCount_succ_K
   scaleExecutionLedger_canonicalCoalescingCesaroSampleCount_succ_K
   grandDAG_four_canonical_regimes_cesaroCumulative_chain
   grandDAG_multiSample_cesaro_bit_and_gate_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGMultiSampleCesaroBitAndGateSynthesis
  (zeroExecutionLedger
   addExecutionLedger
   addExecutionLedger_zero_left
   addExecutionLedger_zero_right
   addExecutionLedger_comm
   addExecutionLedger_assoc
   addExecutionLedger_mono
   le_addExecutionLedger_left
   le_addExecutionLedger_right
   scaleExecutionLedger_add
   scaleExecutionLedger_succ
   finsetSumExecutionLedger_range_zero
   finsetSumExecutionLedger_range_succ
   canonicalCoalescingCesaroSampleCount
   canonicalCoalescingCesaroSampleCount_eq
   canonicalCoalescingCesaroSampleCount_succ_K
   pos_canonicalCoalescingCesaroSampleCount
   canonicalCoalescingCesaroSampleCount_mono
   canonicalCoalescingCesaroCumulativePrimitiveEnvelope
   canonicalCoalescingCesaroCumulativeUniversalEnvelope
   canonicalCoalescingCesaroCumulativePolyEnvelope
   canonicalCoalescingCesaroCumulativeAsymptoticEnvelope
   canonicalCoalescingCesaroCumulativeBivariateEnvelope
   canonicalCoalescingPrimitive_le_cesaroCumulative
   canonicalCoalescingUniversal_le_cesaroCumulative
   canonicalCoalescingPoly_le_cesaroCumulative
   canonicalCoalescingAsymptotic_le_cesaroCumulative
   canonicalCoalescingBivariate_le_cesaroCumulative
   canonicalCoalescing_cesaroCumulative_five_level_chain
   canonicalCoalescingCesaroCumulativeBivariateEnvelope_mono
   canonicalCoalescingCesaroCumulativeBivariateEnvelope_mono_m
   canonicalCoalescingCesaroCumulativeBivariateEnvelope_mono_K
   rationalRefreshHorizonCesaroSampleCount
   rationalRefreshHorizonCesaroSampleCount_eq
   pos_rationalRefreshHorizonCesaroSampleCount
   rationalRefreshHorizonCesaroSampleCount_mono_den
   rationalRefreshHorizonCesaroSampleCount_mono_K
   canonicalSwapRefresh3CesaroSampleCount
   canonicalSwapRefresh3CesaroSampleCount_eq
   canonicalLazyRefresh3CesaroSampleCount
   canonicalLazyRefresh3CesaroSampleCount_eq
   rationalRefreshHorizonCesaroCumulativePrimitiveEnvelope
   rationalRefreshHorizonCesaroCumulativeUniversalEnvelope
   rationalRefreshHorizonCesaroCumulativePolyEnvelope
   rationalRefreshHorizonCesaroCumulativeAsymptoticEnvelope
   rationalRefreshHorizonCesaroCumulativeBivariateEnvelope
   rationalRefreshHorizonPrimitive_le_cesaroCumulative
   rationalRefreshHorizonUniversal_le_cesaroCumulative
   rationalRefreshHorizonPoly_le_cesaroCumulative
   rationalRefreshHorizonAsymptotic_le_cesaroCumulative
   rationalRefreshHorizonBivariate_le_cesaroCumulative
   rationalRefreshHorizon_cesaroCumulative_five_level_chain
   rationalRefreshHorizonCesaroCumulativeBivariateEnvelope_mono_den
   rationalRefreshHorizonCesaroCumulativeBivariateEnvelope_mono_K
   canonicalCoalescingCesaroCumulative_le_rationalRefreshHorizon
   scaleExecutionLedger_iteratedConvexMixtureCesaroSampleCount_succ_K
   scaleExecutionLedger_canonicalCoalescingCesaroSampleCount_succ_K
   grandDAG_four_canonical_regimes_cesaroCumulative_chain
   grandDAG_multiSample_cesaro_bit_and_gate_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGMultiSampleCesaroBitAndGateSynthesis
  (zeroExecutionLedger
   addExecutionLedger
   addExecutionLedger_zero_left
   addExecutionLedger_zero_right
   addExecutionLedger_comm
   addExecutionLedger_assoc
   addExecutionLedger_mono
   le_addExecutionLedger_left
   le_addExecutionLedger_right
   scaleExecutionLedger_add
   scaleExecutionLedger_succ
   finsetSumExecutionLedger_range_zero
   finsetSumExecutionLedger_range_succ
   canonicalCoalescingCesaroSampleCount
   canonicalCoalescingCesaroSampleCount_eq
   canonicalCoalescingCesaroSampleCount_succ_K
   pos_canonicalCoalescingCesaroSampleCount
   canonicalCoalescingCesaroSampleCount_mono
   canonicalCoalescingCesaroCumulativePrimitiveEnvelope
   canonicalCoalescingCesaroCumulativeUniversalEnvelope
   canonicalCoalescingCesaroCumulativePolyEnvelope
   canonicalCoalescingCesaroCumulativeAsymptoticEnvelope
   canonicalCoalescingCesaroCumulativeBivariateEnvelope
   canonicalCoalescingPrimitive_le_cesaroCumulative
   canonicalCoalescingUniversal_le_cesaroCumulative
   canonicalCoalescingPoly_le_cesaroCumulative
   canonicalCoalescingAsymptotic_le_cesaroCumulative
   canonicalCoalescingBivariate_le_cesaroCumulative
   canonicalCoalescing_cesaroCumulative_five_level_chain
   canonicalCoalescingCesaroCumulativeBivariateEnvelope_mono
   canonicalCoalescingCesaroCumulativeBivariateEnvelope_mono_m
   canonicalCoalescingCesaroCumulativeBivariateEnvelope_mono_K
   rationalRefreshHorizonCesaroSampleCount
   rationalRefreshHorizonCesaroSampleCount_eq
   pos_rationalRefreshHorizonCesaroSampleCount
   rationalRefreshHorizonCesaroSampleCount_mono_den
   rationalRefreshHorizonCesaroSampleCount_mono_K
   canonicalSwapRefresh3CesaroSampleCount
   canonicalSwapRefresh3CesaroSampleCount_eq
   canonicalLazyRefresh3CesaroSampleCount
   canonicalLazyRefresh3CesaroSampleCount_eq
   rationalRefreshHorizonCesaroCumulativePrimitiveEnvelope
   rationalRefreshHorizonCesaroCumulativeUniversalEnvelope
   rationalRefreshHorizonCesaroCumulativePolyEnvelope
   rationalRefreshHorizonCesaroCumulativeAsymptoticEnvelope
   rationalRefreshHorizonCesaroCumulativeBivariateEnvelope
   rationalRefreshHorizonPrimitive_le_cesaroCumulative
   rationalRefreshHorizonUniversal_le_cesaroCumulative
   rationalRefreshHorizonPoly_le_cesaroCumulative
   rationalRefreshHorizonAsymptotic_le_cesaroCumulative
   rationalRefreshHorizonBivariate_le_cesaroCumulative
   rationalRefreshHorizon_cesaroCumulative_five_level_chain
   rationalRefreshHorizonCesaroCumulativeBivariateEnvelope_mono_den
   rationalRefreshHorizonCesaroCumulativeBivariateEnvelope_mono_K
   canonicalCoalescingCesaroCumulative_le_rationalRefreshHorizon
   scaleExecutionLedger_iteratedConvexMixtureCesaroSampleCount_succ_K
   scaleExecutionLedger_canonicalCoalescingCesaroSampleCount_succ_K
   grandDAG_four_canonical_regimes_cesaroCumulative_chain
   grandDAG_multiSample_cesaro_bit_and_gate_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
