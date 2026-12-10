import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCanonicalParameterElimination
import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedHermitianSpectrum
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedStage.CertifiedHermitianSpectrum
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-!
# Rational Refresh-Horizon Schedules, 3-State Lazy-Refresh Hierarchy, and Multi-Regime Dominance

This module extends the canonical parameter-eliminated complexity hierarchy of
`GrandDAGCanonicalParameterElimination` along three axes:

1. **Part 1 — Rational Refresh-Horizon (`den = N_ε`) Parameterized Schedules, Scales, Envelopes,
   and Inverse-Refresh-Rate Monotonicity**
   (`rationalRefreshHorizonMixingSteps`, `rationalRefreshHorizonCountPrecision`,
   `rationalRefreshHorizonAngleBits`, `rationalRefreshHorizonLogHostScale`,
   `rationalRefreshHorizonBivariateScale`, `rationalRefreshHorizonPrimitiveEnvelope`,
   `rationalRefreshHorizonUniversalEnvelope`, `rationalRefreshHorizonPolyEnvelope`,
   `rationalRefreshHorizonAsymptoticEnvelope`, `rationalRefreshHorizonBivariateEnvelope`):
   Establishes explicit monotonicity of all precision schedules, host scales, and all five
   execution complexity envelopes (`Primitive`, `Universal`, `Poly`, `Asymptotic`, `Bivariate`)
   with respect to the inverse refresh-rate denominator `den` (`den₁ ≤ den₂`, corresponding to
   smaller minorization/refresh rate `1 / den₂ ≤ 1 / den₁`), together with the five-level
   domination chain `rationalRefreshHorizon_envelope_five_level_chain`.
2. **Part 2 — Canonical `(B, N_ε, K)` 3-State Lazy-Refresh Parameter Elimination**
   (`m = 2`, `R = 3`, `J = 0`, `p = 2`, `r_step = 1`, `B_c = 2`, `B_M = 4`, where
   `3 + 0 = 2 + 1` holds by `rfl`):
   Defines the `canonicalLazyRefresh3*` schedule, scale, and five-level envelope hierarchy,
   proves full monotonicity in `(C_init, C_loop, B, N_ε, K)` across all five levels, and
   establishes the six-level parameter-eliminated execution hierarchy
   `canonicalLazyRefresh3_six_level_parameter_eliminated_hierarchy`.
3. **Part 3 — Cross-Regime Monotonic Comparison (`SwapRefresh3 ≤ LazyRefresh3` and
   `Coalescing(N_ε = 1) ≤ RefreshHorizon(den)`) & Four-Regime Master Synthesis**
   (`canonicalSwapRefresh3*_le_lazyRefresh3`, `canonicalCoalescing_le_rationalRefreshHorizon`,
   `grandDAG_four_canonical_regimes_monotonic_chain`,
   `grandDAG_lazyRefresh_and_multiRegime_master_synthesis`):
   Proves that adding the lazy identity branch (`R = 2 → 3`, `p = 1 → 2`) monotonically
   dominates the 2-way refresh-swap complexity across all schedules, scales, and envelopes,
   proves that general refresh horizons `1 ≤ den` dominate the unit-step coalescing schedule
   (`den = 1`), and packages all four canonical regimes (`H = 0` singleton, `(m, K)` coalescing,
   `(B, N_ε, K)` 2-way refresh-swap, and `(B, N_ε, K)` 3-way lazy-refresh) into a unified master
   synthesis theorem.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLazyRefreshAndMultiRegimeLedger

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
open GrandDAGUniversalHostAndTableSynthesis
open GrandDAGCardinalityPolynomialSynthesis RegisteredScanQuantitativeSchedule
open RegisteredScanPrecisionToComplexity GrandDAGMasterComplexityDominance
open RegisteredScanCompleteG2 GrandDAGLogarithmicComplexitySynthesis
open RegisteredScanCanonicalSourceSynthesis RegisteredScanLogarithmicMasterSynthesis
open GrandDAGAsymptoticDegreeSynthesis GrandDAGLogarithmicDegreeDominance
open GrandDAGCanonicalParameterElimination
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 0: General Monotonicity of Primitive & Universal Execution Envelopes -/

theorem slotTableNodeBound_mono_k {m B R J : ℕ}
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    slotTableNodeBound preT probT ratioT k₁ ≤
      slotTableNodeBound preT probT ratioT k₂ := by
  have hpow : (k₁ + 2 * B) ^ 2 ≤ (k₂ + 2 * B) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  dsimp only [slotTableNodeBound]
  omega

theorem leafArrayTableNodeBound_mono_pk {m B R J : ℕ}
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    {p₁ p₂ k₁ k₂ : ℕ} (hp : p₁ ≤ p₂) (hk : k₁ ≤ k₂) :
    leafArrayTableNodeBound preT probT ratioT p₁ k₁ ≤
      leafArrayTableNodeBound preT probT ratioT p₂ k₂ := by
  have hs := slots_mono hp
  have hsl := slotTableNodeBound_mono_k preT probT ratioT hk
  have hmul := Nat.mul_le_mul hs hsl
  dsimp only [leafArrayTableNodeBound]
  omega

theorem primitiveCleanupWidthBound_mono_pkb {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    {p₁ p₂ k₁ k₂ b₁ b₂ : ℕ}
    (hp : p₁ ≤ p₂) (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) :
    primitiveCleanupWidthBound imageT preT probT ratioT p₁ k₁ b₁ ≤
      primitiveCleanupWidthBound imageT preT probT ratioT p₂ k₂ b₂ := by
  have hw := massWidth_mono (by omega : k₁ + 1 ≤ k₂ + 1) hp
  have hbw := bankWidth_mono (by omega : k₁ + 1 ≤ k₂ + 1) hp
  have hch := chooser_nodeCount_mono (by omega : k₁ + 1 ≤ k₂ + 1) hp
  have hleaf := leafArrayTableNodeBound_mono_pk preT probT ratioT hp hk
  have hsq : (massWidth (k₁ + 1) p₁ + b₁ + 3) ^ 2 ≤
      (massWidth (k₂ + 1) p₂ + b₂ + 3) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hmul : 256 * b₁ * (massWidth (k₁ + 1) p₁ + b₁ + 3) ^ 2 ≤
      256 * b₂ * (massWidth (k₂ + 1) p₂ + b₂ + 3) ^ 2 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 256 hb) hsq
  dsimp only [primitiveCleanupWidthBound]
  omega

theorem primitiveWordGateBound_mono_pkb {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    {p₁ p₂ k₁ k₂ b₁ b₂ : ℕ}
    (hp : p₁ ≤ p₂) (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) :
    primitiveWordGateBound imageT preT probT ratioT p₁ k₁ b₁ ≤
      primitiveWordGateBound imageT preT probT ratioT p₂ k₂ b₂ := by
  have hleaf := leafArrayTableNodeBound_mono_pk preT probT ratioT hp hk
  have hsl := Nat.mul_le_mul (slots_mono hp) (by omega : k₁ + 1 ≤ k₂ + 1)
  have hst := Nat.mul_le_mul (by omega : p₁ + 1 ≤ p₂ + 1)
    (stageGateBound_mono (by omega : k₁ + 1 ≤ k₂ + 1) hp hb)
  dsimp only [primitiveWordGateBound]
  omega

theorem primitiveDriverBudgetBitsBound_mono_pkbj {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    {p₁ p₂ k₁ k₂ b₁ b₂ j₁ j₂ : ℕ}
    (hp : p₁ ≤ p₂) (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) (hj : j₁ ≤ j₂) :
    primitiveDriverBudgetBitsBound imageT preT probT ratioT p₁ k₁ b₁ j₁ ≤
      primitiveDriverBudgetBitsBound imageT preT probT ratioT p₂ k₂ b₂ j₂ := by
  have hL := primitiveCleanupWidthBound_mono_pkb imageT preT probT ratioT hp hk hb
  have hG := primitiveWordGateBound_mono_pkb imageT preT probT ratioT hp hk hb
  have hLb := RegisteredScanDriverLoopStorage.field_mono hL
  have hjb := RegisteredScanDriverLoopStorage.field_mono hj
  have hmul1 :
      (primitiveWordGateBound imageT preT probT ratioT p₁ k₁ b₁ + 3 * m) *
        (7 + 2 * (natBits (primitiveCleanupWidthBound imageT preT probT ratioT p₁ k₁ b₁)).length) ≤
        (primitiveWordGateBound imageT preT probT ratioT p₂ k₂ b₂ + 3 * m) *
          (7 + 2 * (natBits (primitiveCleanupWidthBound imageT preT probT ratioT p₂ k₂ b₂)).length) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hmul2 :
      R * (1 + (natBits (primitiveCleanupWidthBound imageT preT probT ratioT p₁ k₁ b₁)).length) ≤
        R * (1 + (natBits (primitiveCleanupWidthBound imageT preT probT ratioT p₂ k₂ b₂)).length) :=
    Nat.mul_le_mul_left R (by omega)
  dsimp only [primitiveDriverBudgetBitsBound]
  omega

theorem primitiveInitialEmitBudgetBound_mono_pkbj {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    {p₁ p₂ k₁ k₂ b₁ b₂ j₁ j₂ : ℕ}
    (hp : p₁ ≤ p₂) (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) (hj : j₁ ≤ j₂) :
    primitiveInitialEmitBudgetBound imageT preT probT ratioT p₁ k₁ b₁ j₁ ≤
      primitiveInitialEmitBudgetBound imageT preT probT ratioT p₂ k₂ b₂ j₂ := by
  have hD := primitiveDriverBudgetBitsBound_mono_pkbj imageT preT probT ratioT hp hk hb hj
  have hG := primitiveWordGateBound_mono_pkb imageT preT probT ratioT hp hk hb
  dsimp only [primitiveInitialEmitBudgetBound]
  omega

theorem maxControllerStepsBound_mono_pkbj {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    {p₁ p₂ k₁ k₂ b₁ b₂ j₁ j₂ : ℕ}
    (hp : p₁ ≤ p₂) (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) (hj : j₁ ≤ j₂) :
    maxControllerStepsBound imageT preT probT ratioT p₁ k₁ b₁ j₁ ≤
      maxControllerStepsBound imageT preT probT ratioT p₂ k₂ b₂ j₂ := by
  have hG := primitiveWordGateBound_mono_pkb imageT preT probT ratioT hp hk hb
  have hmul := Nat.mul_le_mul hj (by omega :
    primitiveWordGateBound imageT preT probT ratioT p₁ k₁ b₁ + 3 * m + 4 * R + 4 ≤
      primitiveWordGateBound imageT preT probT ratioT p₂ k₂ b₂ + 3 * m + 4 * R + 4)
  dsimp only [maxControllerStepsBound]
  omega

theorem hostScaleUBound_mono_kbj {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    {k₁ k₂ b₁ b₂ j₁ j₂ : ℕ}
    (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) (hj : j₁ ≤ j₂) :
    hostScaleUBound imageT preT probT ratioT k₁ b₁ j₁ ≤
      hostScaleUBound imageT preT probT ratioT k₂ b₂ j₂ := by
  have hjb := RegisteredScanDriverLoopStorage.field_mono hj
  dsimp only [hostScaleUBound]
  omega

/-- Monotonicity of `primitiveExecutionEnvelope` in `(C_init, C_loop, p, k, b, j)` for fixed
primitive tables `(imageT, preT, probT, ratioT)`. -/
theorem primitiveExecutionEnvelope_mono {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    {C_init₁ C_init₂ C_loop₁ C_loop₂ p₁ p₂ k₁ k₂ b₁ b₂ j₁ j₂ : ℕ}
    (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂)
    (hp : p₁ ≤ p₂) (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) (hj : j₁ ≤ j₂) :
    (primitiveExecutionEnvelope imageT preT probT ratioT C_init₁ C_loop₁ p₁ k₁ b₁ j₁).Le
      (primitiveExecutionEnvelope imageT preT probT ratioT C_init₂ C_loop₂ p₂ k₂ b₂ j₂) := by
  have hU := hostScaleUBound_mono_kbj imageT preT probT ratioT hk hb hj
  have hL := primitiveCleanupWidthBound_mono_pkb imageT preT probT ratioT hp hk hb
  have hG := primitiveWordGateBound_mono_pkb imageT preT probT ratioT hp hk hb
  have hBemit := primitiveInitialEmitBudgetBound_mono_pkbj imageT preT probT ratioT hp hk hb hj
  have hBloop := primitiveDriverBudgetBitsBound_mono_pkbj imageT preT probT ratioT hp hk hb hj
  have hSctrl := maxControllerStepsBound_mono_pkbj imageT preT probT ratioT hp hk hb hj
  refine ⟨le_rfl, hU, hL, hG, hBemit, hBloop,
    Nat.mul_le_mul (Nat.mul_le_mul hCi hSctrl) (Nat.pow_le_pow_left hBemit 12),
    hSctrl,
    Nat.mul_le_mul (Nat.mul_le_mul hCl hSctrl) (Nat.pow_le_pow_left hBloop 3),
    le_rfl,
    Nat.mul_le_mul hj (by omega),
    Nat.mul_le_mul_right R hj⟩

/-- Monotonicity of `logarithmicPrimitiveEnvelope` in `(C_init, C_loop, p, r_step, N_ε, B_c, B_M, K)`
for a fixed source `(G, lookup, D)` and dimensions `(m, B, R, J)`. -/
theorem logarithmicPrimitiveEnvelope_mono {n κ m B R J : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    {C_init₁ C_init₂ C_loop₁ C_loop₂ p₁ p₂ r₁ r₂ N₁ N₂ Bc₁ Bc₂ BM₁ BM₂ K₁ K₂ : ℕ}
    (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂)
    (hp : p₁ ≤ p₂) (hr : r₁ ≤ r₂) (hN : N₁ ≤ N₂)
    (hBc : Bc₁ ≤ Bc₂) (hBM : BM₁ ≤ BM₂) (hK : K₁ ≤ K₂) :
    (logarithmicPrimitiveEnvelope m B R J G lookup D
        C_init₁ C_loop₁ p₁ r₁ N₁ Bc₁ BM₁ K₁).Le
      (logarithmicPrimitiveEnvelope m B R J G lookup D
        C_init₂ C_loop₂ p₂ r₂ N₂ Bc₂ BM₂ K₂) :=
  primitiveExecutionEnvelope_mono
    (synthImageTable G m R) (synthPreimageTable m R J lookup)
    (synthProbTable D R B) (synthRatioTable D m B)
    hCi hCl hp
    (registeredScanLogCountPrecision_mono hp hr hN hBc hBM hK)
    (registeredScanLogAngleBits_mono hp hr hN hBc hK)
    (multiStepQuantitativeMixingSteps_mono hr hN hBc (by omega))

theorem universalPrimitiveDescriptorBillBound_mono {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂) :
    universalPrimitiveDescriptorBillBound m₁ B₁ R₁ J₁ ≤
      universalPrimitiveDescriptorBillBound m₂ B₂ R₂ J₂ := by
  have hImg : synthImageNodeBound m₁ R₁ ≤ synthImageNodeBound m₂ R₂ := by
    rw [synthImageNodeBound_eq_poly, synthImageNodeBound_eq_poly]
    exact synthImageNodePoly_mono hm hR
  have hPre : synthPreimageNodeBound m₁ R₁ J₁ ≤ synthPreimageNodeBound m₂ R₂ J₂ := by
    rw [synthPreimageNodeBound_eq_poly, synthPreimageNodeBound_eq_poly]
    exact synthPreimageNodePoly_mono hm hR hJ
  have hProb : synthProbNodeBound R₁ B₁ ≤ synthProbNodeBound R₂ B₂ := by
    rw [synthProbNodeBound_eq_poly, synthProbNodeBound_eq_poly]
    exact synthProbNodePoly_mono hR hB
  have hRatio : synthRatioNodeBound m₁ B₁ ≤ synthRatioNodeBound m₂ B₂ := by
    rw [synthRatioNodeBound_eq_poly, synthRatioNodeBound_eq_poly]
    exact synthRatioNodePoly_mono hm hB
  have hb1 := tableBlockBitBill_mono (by omega : m₁ + R₁ ≤ m₂ + R₂) hImg hm
  have hb2 := tableBlockBitBill_mono (by omega : m₁ + R₁ + J₁ ≤ m₂ + R₂ + J₂) hPre
    (Nat.add_le_add_right hm 1)
  have hb3 := tableBlockBitBill_mono hR hProb (Nat.mul_le_mul_left 2 hB)
  have hb4 := tableBlockBitBill_mono (Nat.mul_le_mul_left 2 hm) hRatio (Nat.mul_le_mul_left 2 hB)
  dsimp only [universalPrimitiveDescriptorBillBound]
  omega

theorem universalHostScaleUBound_mono
    {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ k₁ k₂ b₁ b₂ j₁ j₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂)
    (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) (hj : j₁ ≤ j₂) :
    universalHostScaleUBound m₁ B₁ R₁ J₁ k₁ b₁ j₁ ≤
      universalHostScaleUBound m₂ B₂ R₂ J₂ k₂ b₂ j₂ := by
  have hD := universalPrimitiveDescriptorBillBound_mono hm hB hR hJ
  have hcap := Nat.mul_le_mul (seedCard_mono hR) (slotCard_mono hJ)
  have hjb := RegisteredScanDriverLoopStorage.field_mono hj
  dsimp only [universalHostScaleUBound, seedCard, slotCard] at hcap ⊢
  omega

theorem universalCleanupWidthBound_mono
    {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ p₁ p₂ k₁ k₂ b₁ b₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂)
    (hp : p₁ ≤ p₂) (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) :
    GrandDAGUniversalHostAndTableSynthesis.universalCleanupWidthBound m₁ B₁ R₁ J₁ p₁ k₁ b₁ ≤
      GrandDAGUniversalHostAndTableSynthesis.universalCleanupWidthBound m₂ B₂ R₂ J₂ p₂ k₂ b₂ := by
  rw [universalCleanupWidthBound_eq_poly, universalCleanupWidthBound_eq_poly]
  exact cardinalityCleanupWidthPoly_mono hm hB hR hJ hp hk hb

theorem universalWordGateBound_mono
    {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ p₁ p₂ k₁ k₂ b₁ b₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂)
    (hp : p₁ ≤ p₂) (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) :
    GrandDAGUniversalHostAndTableSynthesis.universalWordGateBound m₁ B₁ R₁ J₁ p₁ k₁ b₁ ≤
      GrandDAGUniversalHostAndTableSynthesis.universalWordGateBound m₂ B₂ R₂ J₂ p₂ k₂ b₂ := by
  rw [universalWordGateBound_eq_poly, universalWordGateBound_eq_poly]
  exact cardinalityWordGatePoly_mono hm hB hR hJ hp hk hb

theorem universalDriverBudgetBitsBound_mono
    {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ p₁ p₂ k₁ k₂ b₁ b₂ j₁ j₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂)
    (hp : p₁ ≤ p₂) (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) (hj : j₁ ≤ j₂) :
    GrandDAGUniversalHostAndTableSynthesis.universalDriverBudgetBitsBound m₁ B₁ R₁ J₁ p₁ k₁ b₁ j₁ ≤
      GrandDAGUniversalHostAndTableSynthesis.universalDriverBudgetBitsBound m₂ B₂ R₂ J₂ p₂ k₂ b₂ j₂ := by
  have hL := universalCleanupWidthBound_mono hm hB hR hJ hp hk hb
  have hG := universalWordGateBound_mono hm hB hR hJ hp hk hb
  have hLb := RegisteredScanDriverLoopStorage.field_mono hL
  have hjb := RegisteredScanDriverLoopStorage.field_mono hj
  have hmul1 :
      (GrandDAGUniversalHostAndTableSynthesis.universalWordGateBound m₁ B₁ R₁ J₁ p₁ k₁ b₁ + 3 * m₁) *
        (7 + 2 * (natBits (GrandDAGUniversalHostAndTableSynthesis.universalCleanupWidthBound m₁ B₁ R₁ J₁ p₁ k₁ b₁)).length) ≤
        (GrandDAGUniversalHostAndTableSynthesis.universalWordGateBound m₂ B₂ R₂ J₂ p₂ k₂ b₂ + 3 * m₂) *
          (7 + 2 * (natBits (GrandDAGUniversalHostAndTableSynthesis.universalCleanupWidthBound m₂ B₂ R₂ J₂ p₂ k₂ b₂)).length) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hmul2 :
      R₁ * (1 + (natBits (GrandDAGUniversalHostAndTableSynthesis.universalCleanupWidthBound m₁ B₁ R₁ J₁ p₁ k₁ b₁)).length) ≤
        R₂ * (1 + (natBits (GrandDAGUniversalHostAndTableSynthesis.universalCleanupWidthBound m₂ B₂ R₂ J₂ p₂ k₂ b₂)).length) :=
    Nat.mul_le_mul hR (by omega)
  dsimp only [GrandDAGUniversalHostAndTableSynthesis.universalDriverBudgetBitsBound]
  omega

theorem universalInitialEmitBudgetBound_mono
    {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ p₁ p₂ k₁ k₂ b₁ b₂ j₁ j₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂)
    (hp : p₁ ≤ p₂) (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) (hj : j₁ ≤ j₂) :
    GrandDAGUniversalHostAndTableSynthesis.universalInitialEmitBudgetBound m₁ B₁ R₁ J₁ p₁ k₁ b₁ j₁ ≤
      GrandDAGUniversalHostAndTableSynthesis.universalInitialEmitBudgetBound m₂ B₂ R₂ J₂ p₂ k₂ b₂ j₂ := by
  have hD := universalDriverBudgetBitsBound_mono hm hB hR hJ hp hk hb hj
  have hG := universalWordGateBound_mono hm hB hR hJ hp hk hb
  dsimp only [GrandDAGUniversalHostAndTableSynthesis.universalInitialEmitBudgetBound]
  omega

theorem universalMaxControllerStepsBound_mono
    {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ p₁ p₂ k₁ k₂ b₁ b₂ j₁ j₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂)
    (hp : p₁ ≤ p₂) (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) (hj : j₁ ≤ j₂) :
    universalMaxControllerStepsBound m₁ B₁ R₁ J₁ p₁ k₁ b₁ j₁ ≤
      universalMaxControllerStepsBound m₂ B₂ R₂ J₂ p₂ k₂ b₂ j₂ := by
  rw [universalMaxControllerStepsBound_eq_poly, universalMaxControllerStepsBound_eq_poly]
  exact cardinalityMaxControllerStepsPoly_mono hm hB hR hJ hp hk hb hj

/-- Full 10-parameter monotonicity of `universalExecutionEnvelope`. -/
theorem universalExecutionEnvelope_mono
    {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ C_init₁ C_init₂ C_loop₁ C_loop₂ p₁ p₂ k₁ k₂ b₁ b₂ j₁ j₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂)
    (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂)
    (hp : p₁ ≤ p₂) (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) (hj : j₁ ≤ j₂) :
    (universalExecutionEnvelope m₁ B₁ R₁ J₁ C_init₁ C_loop₁ p₁ k₁ b₁ j₁).Le
      (universalExecutionEnvelope m₂ B₂ R₂ J₂ C_init₂ C_loop₂ p₂ k₂ b₂ j₂) := by
  have hD := universalPrimitiveDescriptorBillBound_mono hm hB hR hJ
  have hU := universalHostScaleUBound_mono hm hB hR hJ hk hb hj
  have hL := universalCleanupWidthBound_mono hm hB hR hJ hp hk hb
  have hG := universalWordGateBound_mono hm hB hR hJ hp hk hb
  have hBemit := universalInitialEmitBudgetBound_mono hm hB hR hJ hp hk hb hj
  have hBloop := universalDriverBudgetBitsBound_mono hm hB hR hJ hp hk hb hj
  have hSctrl := universalMaxControllerStepsBound_mono hm hB hR hJ hp hk hb hj
  refine ⟨hD, hU, hL, hG, hBemit, hBloop,
    Nat.mul_le_mul (Nat.mul_le_mul hCi hSctrl) (Nat.pow_le_pow_left hBemit 12),
    hSctrl,
    Nat.mul_le_mul (Nat.mul_le_mul hCl hSctrl) (Nat.pow_le_pow_left hBloop 3),
    le_rfl,
    Nat.mul_le_mul hj (by omega),
    Nat.mul_le_mul hj hR⟩

/-- Full 12-parameter monotonicity of `logarithmicUniversalEnvelope`. -/
theorem logarithmicUniversalEnvelope_mono
    {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ C_init₁ C_init₂ C_loop₁ C_loop₂
     p₁ p₂ r₁ r₂ N₁ N₂ Bc₁ Bc₂ BM₁ BM₂ K₁ K₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂)
    (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂)
    (hp : p₁ ≤ p₂) (hr : r₁ ≤ r₂) (hN : N₁ ≤ N₂)
    (hBc : Bc₁ ≤ Bc₂) (hBM : BM₁ ≤ BM₂) (hK : K₁ ≤ K₂) :
    (logarithmicUniversalEnvelope m₁ B₁ R₁ J₁ C_init₁ C_loop₁ p₁ r₁ N₁ Bc₁ BM₁ K₁).Le
      (logarithmicUniversalEnvelope m₂ B₂ R₂ J₂ C_init₂ C_loop₂ p₂ r₂ N₂ Bc₂ BM₂ K₂) :=
  universalExecutionEnvelope_mono hm hB hR hJ hCi hCl hp
    (registeredScanLogCountPrecision_mono hp hr hN hBc hBM hK)
    (registeredScanLogAngleBits_mono hp hr hN hBc hK)
    (multiStepQuantitativeMixingSteps_mono hr hN hBc (by omega))

/-! ## Part 1: Rational Refresh-Horizon (`den = N_ε`) Parameterized Schedules, Scales & Envelopes -/

/-- Mixing-step schedule parameterized by the rational refresh-rate denominator `den = N_ε`
(for refresh/minorization rate `α = num / den ≥ 1 / den`). -/
def rationalRefreshHorizonMixingSteps (r_step den B_c K : ℕ) : ℕ :=
  positiveHeightMixingSchedule r_step den B_c K

/-- Count-precision schedule `k(p, r_step, den, B_c, B_M, K)` parameterized by the rational
refresh-rate denominator `den = N_ε`. -/
def rationalRefreshHorizonCountPrecision (p r_step den B_c B_M K : ℕ) : ℕ :=
  registeredScanLogCountPrecision p r_step den B_c B_M K

/-- Rotation-angle bit-width schedule `b(p, r_step, den, B_c, K)` parameterized by the rational
refresh-rate denominator `den = N_ε`. -/
def rationalRefreshHorizonAngleBits (p r_step den B_c K : ℕ) : ℕ :=
  registeredScanLogAngleBits p r_step den B_c K

theorem pos_rationalRefreshHorizonAngleBits (p r_step den B_c K : ℕ) :
    0 < rationalRefreshHorizonAngleBits p r_step den B_c K :=
  pos_registeredScanLogAngleBits p r_step den B_c K

/-- Logarithmic host-scale polynomial parameterized by the rational refresh-rate denominator
`den = N_ε`. -/
def rationalRefreshHorizonLogHostScale (m B R J p r_step den B_c B_M K : ℕ) : ℕ :=
  logarithmicHostScalePoly m B R J p r_step den B_c B_M K

/-- Bivariate host-scale bound parameterized by the rational refresh-rate denominator `den = N_ε`. -/
def rationalRefreshHorizonBivariateScale (m B R J p r_step den B_c B_M K : ℕ) : ℕ :=
  bivariateLogHostScaleBound m B R J p r_step den B_c B_M K

/-- Primitive-table execution envelope parameterized by the rational refresh-rate denominator
`den = N_ε`. -/
def rationalRefreshHorizonPrimitiveEnvelope {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop p r_step den B_c B_M K : ℕ) : TotalExecutionLedger :=
  logarithmicPrimitiveEnvelope m B R J G lookup D C_init C_loop p r_step den B_c B_M K

/-- Universal dimension-only execution envelope parameterized by the rational refresh-rate
denominator `den = N_ε`. -/
def rationalRefreshHorizonUniversalEnvelope
    (m B R J C_init C_loop p r_step den B_c B_M K : ℕ) : TotalExecutionLedger :=
  logarithmicUniversalEnvelope m B R J C_init C_loop p r_step den B_c B_M K

/-- Cardinality-polynomial execution envelope parameterized by the rational refresh-rate
denominator `den = N_ε`. -/
def rationalRefreshHorizonPolyEnvelope
    (m B R J C_init C_loop p r_step den B_c B_M K : ℕ) : TotalExecutionLedger :=
  logarithmicExecutionPolyEnvelope m B R J C_init C_loop p r_step den B_c B_M K

/-- Single-parameter asymptotic host-scale execution envelope parameterized by the rational
refresh-rate denominator `den = N_ε`. -/
def rationalRefreshHorizonAsymptoticEnvelope
    (m B R J C_init C_loop p r_step den B_c B_M K : ℕ) : TotalExecutionLedger :=
  asymptoticLogHostScaleEnvelope m B R J C_init C_loop p r_step den B_c B_M K

/-- Bivariate degree execution envelope parameterized by the rational refresh-rate denominator
`den = N_ε`. -/
def rationalRefreshHorizonBivariateEnvelope
    (m B R J C_init C_loop p r_step den B_c B_M K : ℕ) : TotalExecutionLedger :=
  bivariateLogDegreeEnvelope m B R J C_init C_loop p r_step den B_c B_M K

theorem rationalRefreshHorizonMixingSteps_mono_den {r_step den₁ den₂ B_c K : ℕ}
    (hden : den₁ ≤ den₂) :
    rationalRefreshHorizonMixingSteps r_step den₁ B_c K ≤
      rationalRefreshHorizonMixingSteps r_step den₂ B_c K :=
  positiveHeightMixingSchedule_mono le_rfl hden le_rfl le_rfl

theorem rationalRefreshHorizonCountPrecision_mono_den {p r_step den₁ den₂ B_c B_M K : ℕ}
    (hden : den₁ ≤ den₂) :
    rationalRefreshHorizonCountPrecision p r_step den₁ B_c B_M K ≤
      rationalRefreshHorizonCountPrecision p r_step den₂ B_c B_M K :=
  registeredScanLogCountPrecision_mono le_rfl le_rfl hden le_rfl le_rfl le_rfl

theorem rationalRefreshHorizonAngleBits_mono_den {p r_step den₁ den₂ B_c K : ℕ}
    (hden : den₁ ≤ den₂) :
    rationalRefreshHorizonAngleBits p r_step den₁ B_c K ≤
      rationalRefreshHorizonAngleBits p r_step den₂ B_c K :=
  registeredScanLogAngleBits_mono le_rfl le_rfl hden le_rfl le_rfl

theorem rationalRefreshHorizonLogHostScale_mono_den
    {m B R J p r_step den₁ den₂ B_c B_M K : ℕ}
    (hden : den₁ ≤ den₂) :
    rationalRefreshHorizonLogHostScale m B R J p r_step den₁ B_c B_M K ≤
      rationalRefreshHorizonLogHostScale m B R J p r_step den₂ B_c B_M K :=
  logarithmicHostScalePoly_mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hden le_rfl le_rfl le_rfl

theorem rationalRefreshHorizonBivariateScale_mono_den
    {m B R J p r_step den₁ den₂ B_c B_M K : ℕ}
    (hden : den₁ ≤ den₂) :
    rationalRefreshHorizonBivariateScale m B R J p r_step den₁ B_c B_M K ≤
      rationalRefreshHorizonBivariateScale m B R J p r_step den₂ B_c B_M K :=
  bivariateLogHostScaleBound_mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hden le_rfl le_rfl le_rfl

theorem rationalRefreshHorizonPrimitiveEnvelope_mono_den
    {n κ m B R J : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    {C_init C_loop p r_step den₁ den₂ B_c B_M K : ℕ}
    (hden : den₁ ≤ den₂) :
    (rationalRefreshHorizonPrimitiveEnvelope m B R J G lookup D
        C_init C_loop p r_step den₁ B_c B_M K).Le
      (rationalRefreshHorizonPrimitiveEnvelope m B R J G lookup D
        C_init C_loop p r_step den₂ B_c B_M K) :=
  logarithmicPrimitiveEnvelope_mono G lookup D le_rfl le_rfl le_rfl le_rfl hden le_rfl le_rfl le_rfl

theorem rationalRefreshHorizonUniversalEnvelope_mono_den
    {m B R J C_init C_loop p r_step den₁ den₂ B_c B_M K : ℕ}
    (hden : den₁ ≤ den₂) :
    (rationalRefreshHorizonUniversalEnvelope m B R J C_init C_loop p r_step den₁ B_c B_M K).Le
      (rationalRefreshHorizonUniversalEnvelope m B R J C_init C_loop p r_step den₂ B_c B_M K) :=
  logarithmicUniversalEnvelope_mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    le_rfl le_rfl hden le_rfl le_rfl le_rfl

theorem rationalRefreshHorizonPolyEnvelope_mono_den
    {m B R J C_init C_loop p r_step den₁ den₂ B_c B_M K : ℕ}
    (hden : den₁ ≤ den₂) :
    (rationalRefreshHorizonPolyEnvelope m B R J C_init C_loop p r_step den₁ B_c B_M K).Le
      (rationalRefreshHorizonPolyEnvelope m B R J C_init C_loop p r_step den₂ B_c B_M K) :=
  logarithmicExecutionPolyEnvelope_mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    le_rfl le_rfl hden le_rfl le_rfl le_rfl

theorem rationalRefreshHorizonAsymptoticEnvelope_mono_den
    {m B R J C_init C_loop p r_step den₁ den₂ B_c B_M K : ℕ}
    (hden : den₁ ≤ den₂) :
    (rationalRefreshHorizonAsymptoticEnvelope m B R J C_init C_loop p r_step den₁ B_c B_M K).Le
      (rationalRefreshHorizonAsymptoticEnvelope m B R J C_init C_loop p r_step den₂ B_c B_M K) :=
  asymptoticLogHostScaleEnvelope_mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    le_rfl le_rfl hden le_rfl le_rfl le_rfl

theorem rationalRefreshHorizonBivariateEnvelope_mono_den
    {m B R J C_init C_loop p r_step den₁ den₂ B_c B_M K : ℕ}
    (hden : den₁ ≤ den₂) :
    (rationalRefreshHorizonBivariateEnvelope m B R J C_init C_loop p r_step den₁ B_c B_M K).Le
      (rationalRefreshHorizonBivariateEnvelope m B R J C_init C_loop p r_step den₂ B_c B_M K) :=
  bivariateLogDegreeEnvelope_mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    le_rfl le_rfl hden le_rfl le_rfl le_rfl

theorem rationalRefreshHorizonLogHostScale_le_bivariateScale
    (m B R J p r_step den B_c B_M K : ℕ) :
    rationalRefreshHorizonLogHostScale m B R J p r_step den B_c B_M K ≤
      rationalRefreshHorizonBivariateScale m B R J p r_step den B_c B_M K :=
  logarithmicHostScalePoly_le_bivariateLogHostScaleBound m B R J p r_step den B_c B_M K

/-- Five-level domination chain for the rational refresh-horizon envelope family. -/
theorem rationalRefreshHorizon_envelope_five_level_chain
    {n κ m B R J p : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop r_step den B_c B_M K : ℕ)
    (hcap : R + J = p + 1) :
    let prim := rationalRefreshHorizonPrimitiveEnvelope m B R J G lookup D
      C_init C_loop p r_step den B_c B_M K
    let univ := rationalRefreshHorizonUniversalEnvelope m B R J
      C_init C_loop p r_step den B_c B_M K
    let poly := rationalRefreshHorizonPolyEnvelope m B R J
      C_init C_loop p r_step den B_c B_M K
    let asymp := rationalRefreshHorizonAsymptoticEnvelope m B R J
      C_init C_loop p r_step den B_c B_M K
    let bivar := rationalRefreshHorizonBivariateEnvelope m B R J
      C_init C_loop p r_step den B_c B_M K
    prim.Le univ ∧
    univ.Le poly ∧
    poly.Le asymp ∧
    asymp.Le bivar ∧
    prim.Le poly ∧
    prim.Le asymp ∧
    prim.Le bivar :=
  logarithmic_envelope_five_level_chain G lookup D C_init C_loop r_step den B_c B_M K hcap

/-! ## Part 2: Canonical `(B, N_ε, K)` 3-State Lazy-Refresh Parameter Elimination (`canonicalLazyRefresh3*`) -/

/-- Canonical count-precision schedule `k(N_ε, K)` for the 3-state lazy-refresh family
(`m = 2`, `R = 3`, `J = 0`, `p = 2`, `r_step = 1`, `B_c = 2`, `B_M = 4`). -/
def canonicalLazyRefresh3CountPrecision (N_ε K : ℕ) : ℕ :=
  registeredScanLogCountPrecision 2 1 N_ε 2 4 K

/-- Canonical rotation-angle bit-width schedule `b(N_ε, K)` for the 3-state lazy-refresh family
(`m = 2`, `R = 3`, `J = 0`, `p = 2`, `r_step = 1`, `B_c = 2`). -/
def canonicalLazyRefresh3AngleBits (N_ε K : ℕ) : ℕ :=
  registeredScanLogAngleBits 2 1 N_ε 2 K

theorem pos_canonicalLazyRefresh3AngleBits (N_ε K : ℕ) :
    0 < canonicalLazyRefresh3AngleBits N_ε K :=
  pos_registeredScanLogAngleBits 2 1 N_ε 2 K

/-- Canonical mixing-step schedule `j(N_ε, K) = N_ε * (2 + 2 * (K + 1))` for the 3-state
lazy-refresh family (`r_step = 1`, `B_c = 2`). -/
def canonicalLazyRefresh3MixingSteps (N_ε K : ℕ) : ℕ :=
  positiveHeightMixingSchedule 1 N_ε 2 K

/-- Canonical `(B, N_ε, K)` logarithmic host-scale polynomial for the 3-state lazy-refresh family
(`m = 2`, `R = 3`, `J = 0`, `p = 2`, `r_step = 1`, `B_c = 2`, `B_M = 4`). -/
def canonicalLazyRefresh3LogHostScale (B N_ε K : ℕ) : ℕ :=
  logarithmicHostScalePoly 2 B 3 0 2 1 N_ε 2 4 K

/-- Canonical `(B, N_ε, K)` bivariate host-scale bound for the 3-state lazy-refresh family
(`m = 2`, `R = 3`, `J = 0`, `p = 2`, `r_step = 1`, `B_c = 2`, `B_M = 4`). -/
def canonicalLazyRefresh3BivariateScale (B N_ε K : ℕ) : ℕ :=
  bivariateLogHostScaleBound 2 B 3 0 2 1 N_ε 2 4 K

/-- Canonical `(B, N_ε, K)` primitive-table execution envelope at `m = 2`, `R = 3`, `J = 0`,
`p = 2`, `r_step = 1`, `B_c = 2`, `B_M = 4`. -/
def canonicalLazyRefresh3PrimitiveEnvelope {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop B N_ε K : ℕ) : TotalExecutionLedger :=
  logarithmicPrimitiveEnvelope 2 B 3 0 G lookup D C_init C_loop 2 1 N_ε 2 4 K

/-- Canonical `(B, N_ε, K)` universal execution envelope at `m = 2`, `R = 3`, `J = 0`,
`p = 2`, `r_step = 1`, `B_c = 2`, `B_M = 4`. -/
def canonicalLazyRefresh3UniversalEnvelope (C_init C_loop B N_ε K : ℕ) : TotalExecutionLedger :=
  logarithmicUniversalEnvelope 2 B 3 0 C_init C_loop 2 1 N_ε 2 4 K

/-- Canonical `(B, N_ε, K)` cardinality-polynomial execution envelope at `m = 2`, `R = 3`,
`J = 0`, `p = 2`, `r_step = 1`, `B_c = 2`, `B_M = 4`. -/
def canonicalLazyRefresh3PolyEnvelope (C_init C_loop B N_ε K : ℕ) : TotalExecutionLedger :=
  logarithmicExecutionPolyEnvelope 2 B 3 0 C_init C_loop 2 1 N_ε 2 4 K

/-- Canonical `(B, N_ε, K)` single-parameter asymptotic host-scale envelope at `m = 2`, `R = 3`,
`J = 0`, `p = 2`, `r_step = 1`, `B_c = 2`, `B_M = 4`. -/
def canonicalLazyRefresh3AsymptoticEnvelope (C_init C_loop B N_ε K : ℕ) : TotalExecutionLedger :=
  asymptoticLogHostScaleEnvelope 2 B 3 0 C_init C_loop 2 1 N_ε 2 4 K

/-- Canonical `(B, N_ε, K)` bivariate execution degree envelope at `m = 2`, `R = 3`, `J = 0`,
`p = 2`, `r_step = 1`, `B_c = 2`, `B_M = 4`. -/
def canonicalLazyRefresh3BivariateEnvelope (C_init C_loop B N_ε K : ℕ) : TotalExecutionLedger :=
  bivariateLogDegreeEnvelope 2 B 3 0 C_init C_loop 2 1 N_ε 2 4 K

theorem canonicalLazyRefresh3CountPrecision_mono {N₁ N₂ K₁ K₂ : ℕ}
    (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂) :
    canonicalLazyRefresh3CountPrecision N₁ K₁ ≤ canonicalLazyRefresh3CountPrecision N₂ K₂ :=
  registeredScanLogCountPrecision_mono le_rfl le_rfl hN le_rfl le_rfl hK

theorem canonicalLazyRefresh3AngleBits_mono {N₁ N₂ K₁ K₂ : ℕ}
    (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂) :
    canonicalLazyRefresh3AngleBits N₁ K₁ ≤ canonicalLazyRefresh3AngleBits N₂ K₂ :=
  registeredScanLogAngleBits_mono le_rfl le_rfl hN le_rfl hK

theorem canonicalLazyRefresh3MixingSteps_mono {N₁ N₂ K₁ K₂ : ℕ}
    (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂) :
    canonicalLazyRefresh3MixingSteps N₁ K₁ ≤ canonicalLazyRefresh3MixingSteps N₂ K₂ :=
  positiveHeightMixingSchedule_mono le_rfl hN le_rfl hK

theorem canonicalLazyRefresh3LogHostScale_mono {B₁ B₂ N₁ N₂ K₁ K₂ : ℕ}
    (hB : B₁ ≤ B₂) (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂) :
    canonicalLazyRefresh3LogHostScale B₁ N₁ K₁ ≤
      canonicalLazyRefresh3LogHostScale B₂ N₂ K₂ :=
  logarithmicHostScalePoly_mono le_rfl hB le_rfl le_rfl le_rfl le_rfl hN le_rfl le_rfl hK

theorem canonicalLazyRefresh3BivariateScale_mono {B₁ B₂ N₁ N₂ K₁ K₂ : ℕ}
    (hB : B₁ ≤ B₂) (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂) :
    canonicalLazyRefresh3BivariateScale B₁ N₁ K₁ ≤
      canonicalLazyRefresh3BivariateScale B₂ N₂ K₂ :=
  bivariateLogHostScaleBound_mono le_rfl hB le_rfl le_rfl le_rfl le_rfl hN le_rfl le_rfl hK

theorem canonicalLazyRefresh3PrimitiveEnvelope_mono
    {n κ B : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    {C_init₁ C_init₂ C_loop₁ C_loop₂ N₁ N₂ K₁ K₂ : ℕ}
    (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂)
    (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂) :
    (canonicalLazyRefresh3PrimitiveEnvelope G lookup D C_init₁ C_loop₁ B N₁ K₁).Le
      (canonicalLazyRefresh3PrimitiveEnvelope G lookup D C_init₂ C_loop₂ B N₂ K₂) :=
  logarithmicPrimitiveEnvelope_mono G lookup D hCi hCl le_rfl le_rfl hN le_rfl le_rfl hK

theorem canonicalLazyRefresh3UniversalEnvelope_mono
    {C_init₁ C_init₂ C_loop₁ C_loop₂ B₁ B₂ N₁ N₂ K₁ K₂ : ℕ}
    (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂)
    (hB : B₁ ≤ B₂) (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂) :
    (canonicalLazyRefresh3UniversalEnvelope C_init₁ C_loop₁ B₁ N₁ K₁).Le
      (canonicalLazyRefresh3UniversalEnvelope C_init₂ C_loop₂ B₂ N₂ K₂) :=
  logarithmicUniversalEnvelope_mono le_rfl hB le_rfl le_rfl hCi hCl
    le_rfl le_rfl hN le_rfl le_rfl hK

theorem canonicalLazyRefresh3PolyEnvelope_mono
    {C_init₁ C_init₂ C_loop₁ C_loop₂ B₁ B₂ N₁ N₂ K₁ K₂ : ℕ}
    (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂)
    (hB : B₁ ≤ B₂) (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂) :
    (canonicalLazyRefresh3PolyEnvelope C_init₁ C_loop₁ B₁ N₁ K₁).Le
      (canonicalLazyRefresh3PolyEnvelope C_init₂ C_loop₂ B₂ N₂ K₂) :=
  logarithmicExecutionPolyEnvelope_mono le_rfl hB le_rfl le_rfl hCi hCl
    le_rfl le_rfl hN le_rfl le_rfl hK

theorem canonicalLazyRefresh3AsymptoticEnvelope_mono
    {C_init₁ C_init₂ C_loop₁ C_loop₂ B₁ B₂ N₁ N₂ K₁ K₂ : ℕ}
    (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂)
    (hB : B₁ ≤ B₂) (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂) :
    (canonicalLazyRefresh3AsymptoticEnvelope C_init₁ C_loop₁ B₁ N₁ K₁).Le
      (canonicalLazyRefresh3AsymptoticEnvelope C_init₂ C_loop₂ B₂ N₂ K₂) :=
  asymptoticLogHostScaleEnvelope_mono le_rfl hB le_rfl le_rfl hCi hCl
    le_rfl le_rfl hN le_rfl le_rfl hK

theorem canonicalLazyRefresh3BivariateEnvelope_mono
    {C_init₁ C_init₂ C_loop₁ C_loop₂ B₁ B₂ N₁ N₂ K₁ K₂ : ℕ}
    (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂)
    (hB : B₁ ≤ B₂) (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂) :
    (canonicalLazyRefresh3BivariateEnvelope C_init₁ C_loop₁ B₁ N₁ K₁).Le
      (canonicalLazyRefresh3BivariateEnvelope C_init₂ C_loop₂ B₂ N₂ K₂) :=
  bivariateLogDegreeEnvelope_mono le_rfl hB le_rfl le_rfl hCi hCl
    le_rfl le_rfl hN le_rfl le_rfl hK

theorem canonicalLazyRefresh3LogHostScale_le_bivariateScale (B N_ε K : ℕ) :
    canonicalLazyRefresh3LogHostScale B N_ε K ≤ canonicalLazyRefresh3BivariateScale B N_ε K :=
  logarithmicHostScalePoly_le_bivariateLogHostScaleBound 2 B 3 0 2 1 N_ε 2 4 K

/-- Five-level canonical `(B, N_ε, K)` lazy-refresh envelope domination chain (unconditional in
`p` since `3 + 0 = 2 + 1` holds by `rfl`). -/
theorem canonicalLazyRefresh3_envelope_five_level_chain {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop B N_ε K : ℕ) :
    let prim := canonicalLazyRefresh3PrimitiveEnvelope G lookup D C_init C_loop B N_ε K
    let univ := canonicalLazyRefresh3UniversalEnvelope C_init C_loop B N_ε K
    let poly := canonicalLazyRefresh3PolyEnvelope C_init C_loop B N_ε K
    let asymp := canonicalLazyRefresh3AsymptoticEnvelope C_init C_loop B N_ε K
    let bivar := canonicalLazyRefresh3BivariateEnvelope C_init C_loop B N_ε K
    prim.Le univ ∧
    univ.Le poly ∧
    poly.Le asymp ∧
    asymp.Le bivar ∧
    prim.Le poly ∧
    prim.Le asymp ∧
    prim.Le bivar :=
  logarithmic_envelope_five_level_chain (m := 2) (B := B) (R := 3) (J := 0) (p := 2)
    G lookup D C_init C_loop 1 N_ε 2 4 K rfl

/-- Six-Level Parameter-Eliminated `(B, N_ε, K)` Lazy-Refresh Execution Ledger Hierarchy:
For any source `(G, lookup, D)` evaluated at the canonical 3-state lazy-refresh parameter tuple
(`m = 2`, `R = 3`, `J = 0`, `p = 2`, `r_step = 1`, `B_c = 2`, `B_M = 4`) with `0 < B`,
automatically discharges `hcap : 3 + 0 = 2 + 1` by `rfl` and certifies the complete six-level
ledger hierarchy depending solely on `(B, N_ε, K)`. -/
theorem canonicalLazyRefresh3_six_level_parameter_eliminated_hierarchy
    {n κ B : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (hB : 0 < B)
    (C_init C_loop N_ε K : ℕ)
    {k₀ totalSteps : ℕ} {ev₀ evFinal st₀ stFinal}
    {fbs : List (Option (Fin 2))} {ψ tr}
    (h₀ : FirstEvent
      (partialCleanupWordFromTables κ
        (synthImageTable G 2 3) (synthImageBlock G 2 3)
        (synthPreimageTable 2 3 0 lookup) (synthPreimageBlock 2 3 0 lookup)
        (synthProbTable D 3 B) (synthProbBlock D 3 B)
        (synthRatioTable D 2 B) (synthRatioBlock D 2 B)
        (canonicalLazyRefresh3CountPrecision N_ε K) hB (rfl : 3 + 0 = 2 + 1)
        (canonicalLazyRefresh3AngleBits N_ε K) (pos_canonicalLazyRefresh3AngleBits N_ε K)
        (matches_synthImageTable G 2 3)
        (matches_synthPreimageTable 2 3 0 lookup)
        (matches_synthProbTable D 3 B)
        (matches_synthRatioTable D 2 B))
      (GrandObserved.seedWires
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock 2 3 0 lookup) (synthProbBlock D 3 B)
            (synthRatioBlock D 2 B)
            (canonicalLazyRefresh3CountPrecision N_ε K) hB (rfl : 3 + 0 = 2 + 1))
          (canonicalLazyRefresh3AngleBits N_ε K)
          (pos_canonicalLazyRefresh3AngleBits N_ε K) (rfl : 3 + 0 = 2 + 1)
          (synthPreimageBlock 2 3 0 lookup).nodes
          (GrandDAGScan.block (synthImageBlock G 2 3) (synthPreimageBlock 2 3 0 lookup)).nodes))
      (GrandReturned.swapWord
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock 2 3 0 lookup) (synthProbBlock D 3 B)
            (synthRatioBlock D 2 B)
            (canonicalLazyRefresh3CountPrecision N_ε K) hB (rfl : 3 + 0 = 2 + 1))
          (canonicalLazyRefresh3AngleBits N_ε K)
          (pos_canonicalLazyRefresh3AngleBits N_ε K) (rfl : 3 + 0 = 2 + 1)
          (synthPreimageBlock 2 3 0 lookup).nodes
          (GrandDAGScan.block (synthImageBlock G 2 3) (synthPreimageBlock 2 3 0 lookup)).nodes))
      [.repeat (canonicalLazyRefresh3MixingSteps N_ε K)] k₀ ev₀ st₀)
    (htr : ExternalTranscript
      (partialCleanupWordFromTables κ
        (synthImageTable G 2 3) (synthImageBlock G 2 3)
        (synthPreimageTable 2 3 0 lookup) (synthPreimageBlock 2 3 0 lookup)
        (synthProbTable D 3 B) (synthProbBlock D 3 B)
        (synthRatioTable D 2 B) (synthRatioBlock D 2 B)
        (canonicalLazyRefresh3CountPrecision N_ε K) hB (rfl : 3 + 0 = 2 + 1)
        (canonicalLazyRefresh3AngleBits N_ε K) (pos_canonicalLazyRefresh3AngleBits N_ε K)
        (matches_synthImageTable G 2 3)
        (matches_synthPreimageTable 2 3 0 lookup)
        (matches_synthProbTable D 3 B)
        (matches_synthRatioTable D 2 B))
      (GrandObserved.seedWires
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock 2 3 0 lookup) (synthProbBlock D 3 B)
            (synthRatioBlock D 2 B)
            (canonicalLazyRefresh3CountPrecision N_ε K) hB (rfl : 3 + 0 = 2 + 1))
          (canonicalLazyRefresh3AngleBits N_ε K)
          (pos_canonicalLazyRefresh3AngleBits N_ε K) (rfl : 3 + 0 = 2 + 1)
          (synthPreimageBlock 2 3 0 lookup).nodes
          (GrandDAGScan.block (synthImageBlock G 2 3) (synthPreimageBlock 2 3 0 lookup)).nodes))
      (GrandReturned.swapWord
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock 2 3 0 lookup) (synthProbBlock D 3 B)
            (synthRatioBlock D 2 B)
            (canonicalLazyRefresh3CountPrecision N_ε K) hB (rfl : 3 + 0 = 2 + 1))
          (canonicalLazyRefresh3AngleBits N_ε K)
          (pos_canonicalLazyRefresh3AngleBits N_ε K) (rfl : 3 + 0 = 2 + 1)
          (synthPreimageBlock 2 3 0 lookup).nodes
          (GrandDAGScan.block (synthImageBlock G 2 3) (synthPreimageBlock 2 3 0 lookup)).nodes))
      ev₀ st₀ fbs totalSteps evFinal stFinal)
    (htrace : tr ∈ observedTraces 1
      (repeatedProgramFromTables κ
        (synthImageTable G 2 3) (synthImageBlock G 2 3)
        (synthPreimageTable 2 3 0 lookup) (synthPreimageBlock 2 3 0 lookup)
        (synthProbTable D 3 B) (synthProbBlock D 3 B)
        (synthRatioTable D 2 B) (synthRatioBlock D 2 B)
        (canonicalLazyRefresh3CountPrecision N_ε K) hB (rfl : 3 + 0 = 2 + 1)
        (canonicalLazyRefresh3AngleBits N_ε K) (pos_canonicalLazyRefresh3AngleBits N_ε K)
        (matches_synthImageTable G 2 3)
        (matches_synthPreimageTable 2 3 0 lookup)
        (matches_synthProbTable D 3 B)
        (matches_synthRatioTable D 2 B)
        (canonicalLazyRefresh3MixingSteps N_ε K)) ψ) :
    let actual := actualExecutionLedger κ
      (synthImageTable G 2 3) (synthImageBlock G 2 3)
      (synthPreimageTable 2 3 0 lookup) (synthPreimageBlock 2 3 0 lookup)
      (synthProbTable D 3 B) (synthProbBlock D 3 B)
      (synthRatioTable D 2 B) (synthRatioBlock D 2 B)
      (canonicalLazyRefresh3CountPrecision N_ε K) hB (rfl : 3 + 0 = 2 + 1)
      (canonicalLazyRefresh3AngleBits N_ε K) (pos_canonicalLazyRefresh3AngleBits N_ε K)
      (matches_synthImageTable G 2 3)
      (matches_synthPreimageTable 2 3 0 lookup)
      (matches_synthProbTable D 3 B)
      (matches_synthRatioTable D 2 B)
      C_init C_loop (canonicalLazyRefresh3MixingSteps N_ε K) k₀ totalSteps tr
    let prim := canonicalLazyRefresh3PrimitiveEnvelope G lookup D C_init C_loop B N_ε K
    let univ := canonicalLazyRefresh3UniversalEnvelope C_init C_loop B N_ε K
    let poly := canonicalLazyRefresh3PolyEnvelope C_init C_loop B N_ε K
    let asymp := canonicalLazyRefresh3AsymptoticEnvelope C_init C_loop B N_ε K
    let bivar := canonicalLazyRefresh3BivariateEnvelope C_init C_loop B N_ε K
    actual.Le prim ∧
    prim.Le univ ∧
    univ.Le poly ∧
    poly.Le asymp ∧
    asymp.Le bivar ∧
    actual.Le poly ∧
    actual.Le asymp ∧
    actual.Le bivar :=
  logarithmic_six_level_ledger_hierarchy G lookup D hB (rfl : 3 + 0 = 2 + 1)
    C_init C_loop 1 N_ε 2 4 K h₀ htr htrace

/-! ## Part 3: Cross-Regime Monotonic Comparison & Four-Regime Master Synthesis -/

/-- The mixing-step schedule for 2-way refresh-swap and 3-way lazy-refresh at the same `(N_ε, K)`
coincide (`r_step = 1`, `B_c = 2`). -/
theorem canonicalSwapRefresh3MixingSteps_eq_lazyRefresh3 (N_ε K : ℕ) :
    canonicalSwapRefresh3MixingSteps N_ε K = canonicalLazyRefresh3MixingSteps N_ε K :=
  rfl

theorem canonicalSwapRefresh3MixingSteps_le_lazyRefresh3 (N_ε K : ℕ) :
    canonicalSwapRefresh3MixingSteps N_ε K ≤ canonicalLazyRefresh3MixingSteps N_ε K :=
  le_rfl

/-- Increasing the seed-index width from `R = 2, p = 1` (2-way refresh-swap) to `R = 3, p = 2`
(3-way lazy-refresh) monotonically increases the count-precision schedule `k(N_ε, K)`. -/
theorem canonicalSwapRefresh3CountPrecision_le_lazyRefresh3 (N_ε K : ℕ) :
    canonicalSwapRefresh3CountPrecision N_ε K ≤ canonicalLazyRefresh3CountPrecision N_ε K :=
  registeredScanLogCountPrecision_mono (by decide : 1 ≤ 2) le_rfl le_rfl le_rfl le_rfl le_rfl

/-- Increasing the seed-index width from `R = 2, p = 1` (2-way refresh-swap) to `R = 3, p = 2`
(3-way lazy-refresh) monotonically increases the rotation-angle bit-width schedule `b(N_ε, K)`. -/
theorem canonicalSwapRefresh3AngleBits_le_lazyRefresh3 (N_ε K : ℕ) :
    canonicalSwapRefresh3AngleBits N_ε K ≤ canonicalLazyRefresh3AngleBits N_ε K :=
  registeredScanLogAngleBits_mono (by decide : 1 ≤ 2) le_rfl le_rfl le_rfl le_rfl

/-- Increasing the seed-index width from `R = 2, p = 1` to `R = 3, p = 2` monotonically
increases the logarithmic host-scale polynomial `U_log(B, N_ε, K)`. -/
theorem canonicalSwapRefresh3LogHostScale_le_lazyRefresh3 (B N_ε K : ℕ) :
    canonicalSwapRefresh3LogHostScale B N_ε K ≤ canonicalLazyRefresh3LogHostScale B N_ε K :=
  logarithmicHostScalePoly_mono le_rfl le_rfl (by decide : 2 ≤ 3) le_rfl (by decide : 1 ≤ 2)
    le_rfl le_rfl le_rfl le_rfl le_rfl

/-- Increasing the seed-index width from `R = 2, p = 1` to `R = 3, p = 2` monotonically
increases the bivariate host-scale bound `U_bivar(B, N_ε, K)`. -/
theorem canonicalSwapRefresh3BivariateScale_le_lazyRefresh3 (B N_ε K : ℕ) :
    canonicalSwapRefresh3BivariateScale B N_ε K ≤ canonicalLazyRefresh3BivariateScale B N_ε K :=
  bivariateLogHostScaleBound_mono le_rfl le_rfl (by decide : 2 ≤ 3) le_rfl (by decide : 1 ≤ 2)
    le_rfl le_rfl le_rfl le_rfl le_rfl

/-- Componentwise domination of `canonicalSwapRefresh3UniversalEnvelope` (`R = 2, p = 1`) by
`canonicalLazyRefresh3UniversalEnvelope` (`R = 3, p = 2`) at the same `(C_init, C_loop, B, N_ε, K)`. -/
theorem canonicalSwapRefresh3UniversalEnvelope_le_lazyRefresh3
    (C_init C_loop B N_ε K : ℕ) :
    (canonicalSwapRefresh3UniversalEnvelope C_init C_loop B N_ε K).Le
      (canonicalLazyRefresh3UniversalEnvelope C_init C_loop B N_ε K) :=
  logarithmicUniversalEnvelope_mono le_rfl le_rfl (by decide : 2 ≤ 3) le_rfl le_rfl le_rfl
    (by decide : 1 ≤ 2) le_rfl le_rfl le_rfl le_rfl le_rfl

/-- Componentwise domination of `canonicalSwapRefresh3PrimitiveEnvelope` (`R = 2, p = 1`) by
`canonicalLazyRefresh3UniversalEnvelope` (`R = 3, p = 2`). -/
theorem canonicalSwapRefresh3PrimitiveEnvelope_le_lazyRefresh3Universal
    {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop B N_ε K : ℕ) :
    (canonicalSwapRefresh3PrimitiveEnvelope G lookup D C_init C_loop B N_ε K).Le
      (canonicalLazyRefresh3UniversalEnvelope C_init C_loop B N_ε K) :=
  (canonicalSwapRefresh3_envelope_five_level_chain G lookup D C_init C_loop B N_ε K).1.trans
    (canonicalSwapRefresh3UniversalEnvelope_le_lazyRefresh3 C_init C_loop B N_ε K)

/-- Componentwise domination of `canonicalSwapRefresh3PolyEnvelope` (`R = 2, p = 1`) by
`canonicalLazyRefresh3PolyEnvelope` (`R = 3, p = 2`) at the same `(C_init, C_loop, B, N_ε, K)`. -/
theorem canonicalSwapRefresh3PolyEnvelope_le_lazyRefresh3
    (C_init C_loop B N_ε K : ℕ) :
    (canonicalSwapRefresh3PolyEnvelope C_init C_loop B N_ε K).Le
      (canonicalLazyRefresh3PolyEnvelope C_init C_loop B N_ε K) :=
  logarithmicExecutionPolyEnvelope_mono le_rfl le_rfl (by decide : 2 ≤ 3) le_rfl le_rfl le_rfl
    (by decide : 1 ≤ 2) le_rfl le_rfl le_rfl le_rfl le_rfl

/-- Componentwise domination of `canonicalSwapRefresh3AsymptoticEnvelope` (`R = 2, p = 1`) by
`canonicalLazyRefresh3AsymptoticEnvelope` (`R = 3, p = 2`) at the same `(C_init, C_loop, B, N_ε, K)`. -/
theorem canonicalSwapRefresh3AsymptoticEnvelope_le_lazyRefresh3
    (C_init C_loop B N_ε K : ℕ) :
    (canonicalSwapRefresh3AsymptoticEnvelope C_init C_loop B N_ε K).Le
      (canonicalLazyRefresh3AsymptoticEnvelope C_init C_loop B N_ε K) :=
  asymptoticLogHostScaleEnvelope_mono le_rfl le_rfl (by decide : 2 ≤ 3) le_rfl le_rfl le_rfl
    (by decide : 1 ≤ 2) le_rfl le_rfl le_rfl le_rfl le_rfl

/-- Componentwise domination of `canonicalSwapRefresh3BivariateEnvelope` (`R = 2, p = 1`) by
`canonicalLazyRefresh3BivariateEnvelope` (`R = 3, p = 2`) at the same `(C_init, C_loop, B, N_ε, K)`. -/
theorem canonicalSwapRefresh3BivariateEnvelope_le_lazyRefresh3
    (C_init C_loop B N_ε K : ℕ) :
    (canonicalSwapRefresh3BivariateEnvelope C_init C_loop B N_ε K).Le
      (canonicalLazyRefresh3BivariateEnvelope C_init C_loop B N_ε K) :=
  bivariateLogDegreeEnvelope_mono le_rfl le_rfl (by decide : 2 ≤ 3) le_rfl le_rfl le_rfl
    (by decide : 1 ≤ 2) le_rfl le_rfl le_rfl le_rfl le_rfl

/-- Cross-regime domination of unit-horizon coalescing (`N_ε = 1`) by any general rational
refresh-horizon (`1 ≤ den`) across schedules, host scales, and all five execution envelopes. -/
theorem canonicalCoalescing_le_rationalRefreshHorizon
    {n κ m den : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (hden : 1 ≤ den) (C_init C_loop K : ℕ) :
    canonicalCoalescingMixingSteps m K ≤
      rationalRefreshHorizonMixingSteps 1 den m K ∧
    canonicalCoalescingCountPrecision m K ≤
      rationalRefreshHorizonCountPrecision (m - 1) 1 den m (2 * m) K ∧
    canonicalCoalescingAngleBits m K ≤
      rationalRefreshHorizonAngleBits (m - 1) 1 den m K ∧
    canonicalCoalescingLogHostScale m K ≤
      rationalRefreshHorizonLogHostScale m m m 0 (m - 1) 1 den m (2 * m) K ∧
    canonicalCoalescingBivariateScale m K ≤
      rationalRefreshHorizonBivariateScale m m m 0 (m - 1) 1 den m (2 * m) K ∧
    (canonicalCoalescingPrimitiveEnvelope G lookup D C_init C_loop m K).Le
      (rationalRefreshHorizonPrimitiveEnvelope m m m 0 G lookup D
        C_init C_loop (m - 1) 1 den m (2 * m) K) ∧
    (canonicalCoalescingUniversalEnvelope C_init C_loop m K).Le
      (rationalRefreshHorizonUniversalEnvelope m m m 0
        C_init C_loop (m - 1) 1 den m (2 * m) K) ∧
    (canonicalCoalescingPolyEnvelope C_init C_loop m K).Le
      (rationalRefreshHorizonPolyEnvelope m m m 0
        C_init C_loop (m - 1) 1 den m (2 * m) K) ∧
    (canonicalCoalescingAsymptoticEnvelope C_init C_loop m K).Le
      (rationalRefreshHorizonAsymptoticEnvelope m m m 0
        C_init C_loop (m - 1) 1 den m (2 * m) K) ∧
    (canonicalCoalescingBivariateEnvelope C_init C_loop m K).Le
      (rationalRefreshHorizonBivariateEnvelope m m m 0
        C_init C_loop (m - 1) 1 den m (2 * m) K) :=
  ⟨rationalRefreshHorizonMixingSteps_mono_den hden,
   rationalRefreshHorizonCountPrecision_mono_den hden,
   rationalRefreshHorizonAngleBits_mono_den hden,
   rationalRefreshHorizonLogHostScale_mono_den hden,
   rationalRefreshHorizonBivariateScale_mono_den hden,
   rationalRefreshHorizonPrimitiveEnvelope_mono_den G lookup D hden,
   rationalRefreshHorizonUniversalEnvelope_mono_den hden,
   rationalRefreshHorizonPolyEnvelope_mono_den hden,
   rationalRefreshHorizonAsymptoticEnvelope_mono_den hden,
   rationalRefreshHorizonBivariateEnvelope_mono_den hden⟩

/-- Four-Regime Canonical Monotonic Comparison Chain uniting:
1. Regime I (`H = 0` singleton gate bound `cardinalitySingletonGatePoly m`),
2. Regime II (unit-horizon coalescing `N_ε = 1` dominated by general refresh horizon `1 ≤ den`),
3. Regime III vs. Regime IV (2-way refresh-swap `R = 2, p = 1` dominated by 3-way lazy-refresh
   `R = 3, p = 2` across all schedules, host scales, and execution envelopes, and further
   monotone as `N_ε₁ ≤ N_ε₂`). -/
theorem grandDAG_four_canonical_regimes_monotonic_chain :
    -- (I) H = 0 singleton gate polynomial bound on identitySource
    (∀ (n m L : ℕ)
      (e : GrandDAGWord.Wires m 0 0
        (synthPreimageBlock m 0 0 (identityWeightedSlots n 1).lookup).nodes
        (GrandDAGScan.block (synthImageBlock (identityGrandRep n) m 0)
          (synthPreimageBlock m 0 0 (identityWeightedSlots n 1).lookup)).nodes ↪ Fin L),
      (universalSingletonWord (identityGrandRep n) (identityWeightedSlots n 1) e).length ≤
        cardinalitySingletonGatePoly m) ∧
    -- (II) Coalescing (N_ε = 1) ≤ Rational Refresh-Horizon (1 ≤ den)
    (∀ {n κ m den : ℕ} {S : CouplingSource (Fin n)}
      (G : GrandRepresentation S κ)
      (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
      (D : GrandNumericalFields n κ),
      1 ≤ den →
      ∀ (C_init C_loop K : ℕ),
        (canonicalCoalescingPrimitiveEnvelope G lookup D C_init C_loop m K).Le
          (rationalRefreshHorizonPrimitiveEnvelope m m m 0 G lookup D
            C_init C_loop (m - 1) 1 den m (2 * m) K) ∧
        (canonicalCoalescingBivariateEnvelope C_init C_loop m K).Le
          (rationalRefreshHorizonBivariateEnvelope m m m 0
            C_init C_loop (m - 1) 1 den m (2 * m) K)) ∧
    -- (III) SwapRefresh3 (R = 2, p = 1) ≤ LazyRefresh3 (R = 3, p = 2) and N_ε-monotonicity
    (∀ {C_init C_loop B N₁ N₂ K : ℕ},
      N₁ ≤ N₂ →
      canonicalSwapRefresh3CountPrecision N₁ K ≤ canonicalLazyRefresh3CountPrecision N₁ K ∧
      canonicalLazyRefresh3CountPrecision N₁ K ≤ canonicalLazyRefresh3CountPrecision N₂ K ∧
      canonicalSwapRefresh3AngleBits N₁ K ≤ canonicalLazyRefresh3AngleBits N₁ K ∧
      canonicalLazyRefresh3AngleBits N₁ K ≤ canonicalLazyRefresh3AngleBits N₂ K ∧
      canonicalSwapRefresh3LogHostScale B N₁ K ≤ canonicalLazyRefresh3LogHostScale B N₁ K ∧
      canonicalLazyRefresh3LogHostScale B N₁ K ≤ canonicalLazyRefresh3LogHostScale B N₂ K ∧
      canonicalSwapRefresh3BivariateScale B N₁ K ≤ canonicalLazyRefresh3BivariateScale B N₁ K ∧
      canonicalLazyRefresh3BivariateScale B N₁ K ≤ canonicalLazyRefresh3BivariateScale B N₂ K ∧
      (canonicalSwapRefresh3UniversalEnvelope C_init C_loop B N₁ K).Le
        (canonicalLazyRefresh3UniversalEnvelope C_init C_loop B N₁ K) ∧
      (canonicalLazyRefresh3UniversalEnvelope C_init C_loop B N₁ K).Le
        (canonicalLazyRefresh3UniversalEnvelope C_init C_loop B N₂ K) ∧
      (canonicalSwapRefresh3PolyEnvelope C_init C_loop B N₁ K).Le
        (canonicalLazyRefresh3PolyEnvelope C_init C_loop B N₁ K) ∧
      (canonicalLazyRefresh3PolyEnvelope C_init C_loop B N₁ K).Le
        (canonicalLazyRefresh3PolyEnvelope C_init C_loop B N₂ K) ∧
      (canonicalSwapRefresh3AsymptoticEnvelope C_init C_loop B N₁ K).Le
        (canonicalLazyRefresh3AsymptoticEnvelope C_init C_loop B N₁ K) ∧
      (canonicalLazyRefresh3AsymptoticEnvelope C_init C_loop B N₁ K).Le
        (canonicalLazyRefresh3AsymptoticEnvelope C_init C_loop B N₂ K) ∧
      (canonicalSwapRefresh3BivariateEnvelope C_init C_loop B N₁ K).Le
        (canonicalLazyRefresh3BivariateEnvelope C_init C_loop B N₁ K) ∧
      (canonicalLazyRefresh3BivariateEnvelope C_init C_loop B N₁ K).Le
        (canonicalLazyRefresh3BivariateEnvelope C_init C_loop B N₂ K) ∧
      (canonicalSwapRefresh3BivariateEnvelope C_init C_loop B N₁ K).Le
        (canonicalLazyRefresh3BivariateEnvelope C_init C_loop B N₂ K)) := by
  refine ⟨fun n m L e =>
      universalSingletonWord_length_le (identityGrandRep n) (identityWeightedSlots n 1) e,
    fun G lookup D hden C_init C_loop K =>
      ⟨rationalRefreshHorizonPrimitiveEnvelope_mono_den G lookup D hden,
       rationalRefreshHorizonBivariateEnvelope_mono_den hden⟩,
    fun {C_init C_loop B N₁ N₂ K} hN => ?_⟩
  have hBiv1 := canonicalSwapRefresh3BivariateEnvelope_le_lazyRefresh3 C_init C_loop B N₁ K
  have hBiv2 :
      (canonicalLazyRefresh3BivariateEnvelope C_init C_loop B N₁ K).Le
        (canonicalLazyRefresh3BivariateEnvelope C_init C_loop B N₂ K) :=
    canonicalLazyRefresh3BivariateEnvelope_mono le_rfl le_rfl le_rfl hN le_rfl
  exact ⟨canonicalSwapRefresh3CountPrecision_le_lazyRefresh3 N₁ K,
    canonicalLazyRefresh3CountPrecision_mono hN le_rfl,
    canonicalSwapRefresh3AngleBits_le_lazyRefresh3 N₁ K,
    canonicalLazyRefresh3AngleBits_mono hN le_rfl,
    canonicalSwapRefresh3LogHostScale_le_lazyRefresh3 B N₁ K,
    canonicalLazyRefresh3LogHostScale_mono le_rfl hN le_rfl,
    canonicalSwapRefresh3BivariateScale_le_lazyRefresh3 B N₁ K,
    canonicalLazyRefresh3BivariateScale_mono le_rfl hN le_rfl,
    canonicalSwapRefresh3UniversalEnvelope_le_lazyRefresh3 C_init C_loop B N₁ K,
    canonicalLazyRefresh3UniversalEnvelope_mono le_rfl le_rfl le_rfl hN le_rfl,
    canonicalSwapRefresh3PolyEnvelope_le_lazyRefresh3 C_init C_loop B N₁ K,
    canonicalLazyRefresh3PolyEnvelope_mono le_rfl le_rfl le_rfl hN le_rfl,
    canonicalSwapRefresh3AsymptoticEnvelope_le_lazyRefresh3 C_init C_loop B N₁ K,
    canonicalLazyRefresh3AsymptoticEnvelope_mono le_rfl le_rfl le_rfl hN le_rfl,
    hBiv1,
    hBiv2,
    hBiv1.trans hBiv2⟩

/-- Master synthesis theorem uniting:
1. The four-regime canonical monotonic comparison chain `grandDAG_four_canonical_regimes_monotonic_chain`,
2. The five-level lazy-refresh envelope chain `canonicalLazyRefresh3_envelope_five_level_chain`
   together with the cross-regime bridge from `canonicalSwapRefresh3PrimitiveEnvelope` to
   `canonicalLazyRefresh3BivariateEnvelope`, and
3. Inverse-refresh-rate (`den`) monotonicity across all five levels of the rational refresh-horizon
   envelope hierarchy. -/
theorem grandDAG_lazyRefresh_and_multiRegime_master_synthesis :
    -- (I) Four-regime canonical monotonic chain
    ((∀ (n m L : ℕ)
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
    -- (II) Five-level lazy-refresh envelope chain & cross-regime bridge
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
    -- (III) Five-level rational refresh-horizon den-monotonicity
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
          C_init C_loop p r_step den₂ B_c B_M K)) := by
  have hFour := grandDAG_four_canonical_regimes_monotonic_chain
  refine ⟨⟨hFour.1, fun hN => (hFour.2.2 hN).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    fun G_swap lookup_swap D_swap G_lazy lookup_lazy D_lazy C_init C_loop B N_ε K => ?_,
    fun G lookup D C_init C_loop p r_step den₁ den₂ B_c B_M K hden =>
      ⟨rationalRefreshHorizonPrimitiveEnvelope_mono_den G lookup D hden,
       rationalRefreshHorizonUniversalEnvelope_mono_den hden,
       rationalRefreshHorizonPolyEnvelope_mono_den hden,
       rationalRefreshHorizonAsymptoticEnvelope_mono_den hden,
       rationalRefreshHorizonBivariateEnvelope_mono_den hden⟩⟩
  have hLazy := canonicalLazyRefresh3_envelope_five_level_chain
    G_lazy lookup_lazy D_lazy C_init C_loop B N_ε K
  have hSwapUniv := canonicalSwapRefresh3PrimitiveEnvelope_le_lazyRefresh3Universal
    G_swap lookup_swap D_swap C_init C_loop B N_ε K
  exact ⟨canonicalLazyRefresh3LogHostScale_le_bivariateScale B N_ε K,
    hLazy.1, hLazy.2.1, hLazy.2.2.1, hLazy.2.2.2.1, hLazy.2.2.2.2.2.2,
    hSwapUniv,
    TotalExecutionLedger.Le.trans4 hSwapUniv hLazy.2.1 hLazy.2.2.1 hLazy.2.2.2.1⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLazyRefreshAndMultiRegimeLedger

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLazyRefreshAndMultiRegimeLedger
  (primitiveExecutionEnvelope_mono
   logarithmicPrimitiveEnvelope_mono
   universalExecutionEnvelope_mono
   logarithmicUniversalEnvelope_mono
   rationalRefreshHorizonMixingSteps
   rationalRefreshHorizonCountPrecision
   rationalRefreshHorizonAngleBits
   pos_rationalRefreshHorizonAngleBits
   rationalRefreshHorizonLogHostScale
   rationalRefreshHorizonBivariateScale
   rationalRefreshHorizonPrimitiveEnvelope
   rationalRefreshHorizonUniversalEnvelope
   rationalRefreshHorizonPolyEnvelope
   rationalRefreshHorizonAsymptoticEnvelope
   rationalRefreshHorizonBivariateEnvelope
   rationalRefreshHorizonMixingSteps_mono_den
   rationalRefreshHorizonCountPrecision_mono_den
   rationalRefreshHorizonAngleBits_mono_den
   rationalRefreshHorizonLogHostScale_mono_den
   rationalRefreshHorizonBivariateScale_mono_den
   rationalRefreshHorizonPrimitiveEnvelope_mono_den
   rationalRefreshHorizonUniversalEnvelope_mono_den
   rationalRefreshHorizonPolyEnvelope_mono_den
   rationalRefreshHorizonAsymptoticEnvelope_mono_den
   rationalRefreshHorizonBivariateEnvelope_mono_den
   rationalRefreshHorizonLogHostScale_le_bivariateScale
   rationalRefreshHorizon_envelope_five_level_chain
   canonicalLazyRefresh3CountPrecision
   canonicalLazyRefresh3AngleBits
   pos_canonicalLazyRefresh3AngleBits
   canonicalLazyRefresh3MixingSteps
   canonicalLazyRefresh3LogHostScale
   canonicalLazyRefresh3BivariateScale
   canonicalLazyRefresh3PrimitiveEnvelope
   canonicalLazyRefresh3UniversalEnvelope
   canonicalLazyRefresh3PolyEnvelope
   canonicalLazyRefresh3AsymptoticEnvelope
   canonicalLazyRefresh3BivariateEnvelope
   canonicalLazyRefresh3CountPrecision_mono
   canonicalLazyRefresh3AngleBits_mono
   canonicalLazyRefresh3MixingSteps_mono
   canonicalLazyRefresh3LogHostScale_mono
   canonicalLazyRefresh3BivariateScale_mono
   canonicalLazyRefresh3PrimitiveEnvelope_mono
   canonicalLazyRefresh3UniversalEnvelope_mono
   canonicalLazyRefresh3PolyEnvelope_mono
   canonicalLazyRefresh3AsymptoticEnvelope_mono
   canonicalLazyRefresh3BivariateEnvelope_mono
   canonicalLazyRefresh3LogHostScale_le_bivariateScale
   canonicalLazyRefresh3_envelope_five_level_chain
   canonicalLazyRefresh3_six_level_parameter_eliminated_hierarchy
   canonicalSwapRefresh3MixingSteps_eq_lazyRefresh3
   canonicalSwapRefresh3MixingSteps_le_lazyRefresh3
   canonicalSwapRefresh3CountPrecision_le_lazyRefresh3
   canonicalSwapRefresh3AngleBits_le_lazyRefresh3
   canonicalSwapRefresh3LogHostScale_le_lazyRefresh3
   canonicalSwapRefresh3BivariateScale_le_lazyRefresh3
   canonicalSwapRefresh3UniversalEnvelope_le_lazyRefresh3
   canonicalSwapRefresh3PrimitiveEnvelope_le_lazyRefresh3Universal
   canonicalSwapRefresh3PolyEnvelope_le_lazyRefresh3
   canonicalSwapRefresh3AsymptoticEnvelope_le_lazyRefresh3
   canonicalSwapRefresh3BivariateEnvelope_le_lazyRefresh3
   canonicalCoalescing_le_rationalRefreshHorizon
   grandDAG_four_canonical_regimes_monotonic_chain
   grandDAG_lazyRefresh_and_multiRegime_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLazyRefreshAndMultiRegimeLedger
  (primitiveExecutionEnvelope_mono
   logarithmicPrimitiveEnvelope_mono
   universalExecutionEnvelope_mono
   logarithmicUniversalEnvelope_mono
   rationalRefreshHorizonMixingSteps
   rationalRefreshHorizonCountPrecision
   rationalRefreshHorizonAngleBits
   pos_rationalRefreshHorizonAngleBits
   rationalRefreshHorizonLogHostScale
   rationalRefreshHorizonBivariateScale
   rationalRefreshHorizonPrimitiveEnvelope
   rationalRefreshHorizonUniversalEnvelope
   rationalRefreshHorizonPolyEnvelope
   rationalRefreshHorizonAsymptoticEnvelope
   rationalRefreshHorizonBivariateEnvelope
   rationalRefreshHorizonMixingSteps_mono_den
   rationalRefreshHorizonCountPrecision_mono_den
   rationalRefreshHorizonAngleBits_mono_den
   rationalRefreshHorizonLogHostScale_mono_den
   rationalRefreshHorizonBivariateScale_mono_den
   rationalRefreshHorizonPrimitiveEnvelope_mono_den
   rationalRefreshHorizonUniversalEnvelope_mono_den
   rationalRefreshHorizonPolyEnvelope_mono_den
   rationalRefreshHorizonAsymptoticEnvelope_mono_den
   rationalRefreshHorizonBivariateEnvelope_mono_den
   rationalRefreshHorizonLogHostScale_le_bivariateScale
   rationalRefreshHorizon_envelope_five_level_chain
   canonicalLazyRefresh3CountPrecision
   canonicalLazyRefresh3AngleBits
   pos_canonicalLazyRefresh3AngleBits
   canonicalLazyRefresh3MixingSteps
   canonicalLazyRefresh3LogHostScale
   canonicalLazyRefresh3BivariateScale
   canonicalLazyRefresh3PrimitiveEnvelope
   canonicalLazyRefresh3UniversalEnvelope
   canonicalLazyRefresh3PolyEnvelope
   canonicalLazyRefresh3AsymptoticEnvelope
   canonicalLazyRefresh3BivariateEnvelope
   canonicalLazyRefresh3CountPrecision_mono
   canonicalLazyRefresh3AngleBits_mono
   canonicalLazyRefresh3MixingSteps_mono
   canonicalLazyRefresh3LogHostScale_mono
   canonicalLazyRefresh3BivariateScale_mono
   canonicalLazyRefresh3PrimitiveEnvelope_mono
   canonicalLazyRefresh3UniversalEnvelope_mono
   canonicalLazyRefresh3PolyEnvelope_mono
   canonicalLazyRefresh3AsymptoticEnvelope_mono
   canonicalLazyRefresh3BivariateEnvelope_mono
   canonicalLazyRefresh3LogHostScale_le_bivariateScale
   canonicalLazyRefresh3_envelope_five_level_chain
   canonicalLazyRefresh3_six_level_parameter_eliminated_hierarchy
   canonicalSwapRefresh3MixingSteps_eq_lazyRefresh3
   canonicalSwapRefresh3MixingSteps_le_lazyRefresh3
   canonicalSwapRefresh3CountPrecision_le_lazyRefresh3
   canonicalSwapRefresh3AngleBits_le_lazyRefresh3
   canonicalSwapRefresh3LogHostScale_le_lazyRefresh3
   canonicalSwapRefresh3BivariateScale_le_lazyRefresh3
   canonicalSwapRefresh3UniversalEnvelope_le_lazyRefresh3
   canonicalSwapRefresh3PrimitiveEnvelope_le_lazyRefresh3Universal
   canonicalSwapRefresh3PolyEnvelope_le_lazyRefresh3
   canonicalSwapRefresh3AsymptoticEnvelope_le_lazyRefresh3
   canonicalSwapRefresh3BivariateEnvelope_le_lazyRefresh3
   canonicalCoalescing_le_rationalRefreshHorizon
   grandDAG_four_canonical_regimes_monotonic_chain
   grandDAG_lazyRefresh_and_multiRegime_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLazyRefreshAndMultiRegimeLedger
  (primitiveExecutionEnvelope_mono
   logarithmicPrimitiveEnvelope_mono
   universalExecutionEnvelope_mono
   logarithmicUniversalEnvelope_mono
   rationalRefreshHorizonMixingSteps
   rationalRefreshHorizonCountPrecision
   rationalRefreshHorizonAngleBits
   pos_rationalRefreshHorizonAngleBits
   rationalRefreshHorizonLogHostScale
   rationalRefreshHorizonBivariateScale
   rationalRefreshHorizonPrimitiveEnvelope
   rationalRefreshHorizonUniversalEnvelope
   rationalRefreshHorizonPolyEnvelope
   rationalRefreshHorizonAsymptoticEnvelope
   rationalRefreshHorizonBivariateEnvelope
   rationalRefreshHorizonMixingSteps_mono_den
   rationalRefreshHorizonCountPrecision_mono_den
   rationalRefreshHorizonAngleBits_mono_den
   rationalRefreshHorizonLogHostScale_mono_den
   rationalRefreshHorizonBivariateScale_mono_den
   rationalRefreshHorizonPrimitiveEnvelope_mono_den
   rationalRefreshHorizonUniversalEnvelope_mono_den
   rationalRefreshHorizonPolyEnvelope_mono_den
   rationalRefreshHorizonAsymptoticEnvelope_mono_den
   rationalRefreshHorizonBivariateEnvelope_mono_den
   rationalRefreshHorizonLogHostScale_le_bivariateScale
   rationalRefreshHorizon_envelope_five_level_chain
   canonicalLazyRefresh3CountPrecision
   canonicalLazyRefresh3AngleBits
   pos_canonicalLazyRefresh3AngleBits
   canonicalLazyRefresh3MixingSteps
   canonicalLazyRefresh3LogHostScale
   canonicalLazyRefresh3BivariateScale
   canonicalLazyRefresh3PrimitiveEnvelope
   canonicalLazyRefresh3UniversalEnvelope
   canonicalLazyRefresh3PolyEnvelope
   canonicalLazyRefresh3AsymptoticEnvelope
   canonicalLazyRefresh3BivariateEnvelope
   canonicalLazyRefresh3CountPrecision_mono
   canonicalLazyRefresh3AngleBits_mono
   canonicalLazyRefresh3MixingSteps_mono
   canonicalLazyRefresh3LogHostScale_mono
   canonicalLazyRefresh3BivariateScale_mono
   canonicalLazyRefresh3PrimitiveEnvelope_mono
   canonicalLazyRefresh3UniversalEnvelope_mono
   canonicalLazyRefresh3PolyEnvelope_mono
   canonicalLazyRefresh3AsymptoticEnvelope_mono
   canonicalLazyRefresh3BivariateEnvelope_mono
   canonicalLazyRefresh3LogHostScale_le_bivariateScale
   canonicalLazyRefresh3_envelope_five_level_chain
   canonicalLazyRefresh3_six_level_parameter_eliminated_hierarchy
   canonicalSwapRefresh3MixingSteps_eq_lazyRefresh3
   canonicalSwapRefresh3MixingSteps_le_lazyRefresh3
   canonicalSwapRefresh3CountPrecision_le_lazyRefresh3
   canonicalSwapRefresh3AngleBits_le_lazyRefresh3
   canonicalSwapRefresh3LogHostScale_le_lazyRefresh3
   canonicalSwapRefresh3BivariateScale_le_lazyRefresh3
   canonicalSwapRefresh3UniversalEnvelope_le_lazyRefresh3
   canonicalSwapRefresh3PrimitiveEnvelope_le_lazyRefresh3Universal
   canonicalSwapRefresh3PolyEnvelope_le_lazyRefresh3
   canonicalSwapRefresh3AsymptoticEnvelope_le_lazyRefresh3
   canonicalSwapRefresh3BivariateEnvelope_le_lazyRefresh3
   canonicalCoalescing_le_rationalRefreshHorizon
   grandDAG_four_canonical_regimes_monotonic_chain
   grandDAG_lazyRefresh_and_multiRegime_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
