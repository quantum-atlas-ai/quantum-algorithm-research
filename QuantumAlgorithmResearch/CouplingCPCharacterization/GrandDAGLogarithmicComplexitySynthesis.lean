import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCardinalityPolynomialSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPrecisionToComplexityEndpoint
import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalTrajectoryPrecisionSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGMasterComplexityDominance
import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedHermitianSpectrum
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedStage.CertifiedHermitianSpectrum
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-!
# Closed-Form Logarithmic Precision Schedules & Monotone Cardinality-Polynomial Envelopes

This module establishes:
1. **Part 1 — Monotonicity of All Cardinality-Polynomial Complexity Functions**:
   Proves that all domain cardinalities (`stateCard`, `seedCard`, `slotCard`), primitive-table
   node bounds (`synthImageNodePoly`, `synthPreimageNodePoly`, `synthProbNodePoly`,
   `synthRatioNodePoly`), uniform envelopes (`uniformTableNodeEnvelope`, `uniformTableDimEnvelope`),
   descriptor/host polynomials (`cardinalityDescriptorBillPoly`, `cardinalityHostScalePoly`),
   derived circuit/budget polynomials (`cardinalitySlotNodePoly`, `cardinalityLeafArrayNodePoly`,
   `cardinalityScannerNodePoly`, `cardinalityCleanupWidthPoly`, `cardinalityWordGatePoly`,
   `cardinalityDriverBudgetPoly`, `cardinalityInitialEmitBudgetPoly`,
   `cardinalityMaxControllerStepsPoly`), and the 12-component `cardinalityExecutionPolyEnvelope`
   are monotone in `(m, B, R, J, C_init, C_loop, p, k, b, j)`.
2. **Part 2 — Monotonicity of Mixing Step Schedules & Logarithmic Precision Schedules**:
   Proves monotonicity of `quantitativeMixingSteps`, `multiStepQuantitativeMixingSteps`,
   `positiveHeightMixingSchedule`, `trajectoryCompilationPrecision`, and
   `multiStepTrajectoryCompilationPrecision`.
3. **Part 3 — Closed-Form Logarithmic Precision & Angle Bit-Width Schedules
   (`registeredScanLogCountPrecision` and `registeredScanLogAngleBits`)**:
   Defines explicit logarithmic schedules `k = registeredScanLogCountPrecision p r_step N_ε B_c B_M K`
   and `b = registeredScanLogAngleBits p r_step N_ε B_c K` that simultaneously satisfy the
   shared rational trajectory compilation budget, the rotation angle budget (`hrot`), and the
   dyadic count rounding budget (`hround`).
4. **Part 4 — Closed-Form Logarithmic Complexity Envelopes & Master Endpoint**:
   Evaluates `cardinalityHostScalePoly` and `cardinalityExecutionPolyEnvelope` at the
   logarithmic precision and mixing schedules, proving monotonicity, rolling-table cost bounds,
   the four-level execution ledger dominance hierarchy, and the end-to-end logarithmic
   precision-to-complexity endpoint.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLogarithmicComplexitySynthesis

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Turing

open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingCost
open Matrix GrandDAGScan GrandObserved
open RegisteredScanMass RegisteredScanCleanupLayout
open RegisteredScanController RegisteredScanFiniteSourcePlan
open RegisteredScanExternalEventStep RegisteredScanExternalTranscript
open RegisteredScanPrimitiveTableBudget GrandDAGTableHostBill
open GrandDAGLookupTableSynthesis GrandDAGTotalHostComplexity RegisteredScan
open GrandDAGUniversalHostAndTableSynthesis GrandDAGCardinalityPolynomialSynthesis
open RegisteredScanQuantitativeSchedule RegisteredScanPrecisionToComplexity
open GrandDAGMasterComplexityDominance DyadicPattern
open RegisteredScanDriverLoopTrace (FirstEvent)
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Monotonicity of All Cardinality-Polynomial Complexity Functions -/

theorem stateCard_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    stateCard m₁ ≤ stateCard m₂ :=
  Nat.pow_le_pow_right (by omega) hm

theorem seedCard_mono {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) :
    seedCard R₁ ≤ seedCard R₂ :=
  Nat.pow_le_pow_right (by omega) hR

theorem slotCard_mono {J₁ J₂ : ℕ} (hJ : J₁ ≤ J₂) :
    slotCard J₁ ≤ slotCard J₂ :=
  Nat.pow_le_pow_right (by omega) hJ

theorem synthImageNodePoly_mono {m₁ m₂ R₁ R₂ : ℕ}
    (hm : m₁ ≤ m₂) (hR : R₁ ≤ R₂) :
    synthImageNodePoly m₁ R₁ ≤ synthImageNodePoly m₂ R₂ := by
  dsimp only [synthImageNodePoly]
  exact Nat.mul_le_mul (Nat.mul_le_mul (stateCard_mono hm) (seedCard_mono hR)) (by omega)

theorem synthPreimageNodePoly_mono {m₁ m₂ R₁ R₂ J₁ J₂ : ℕ}
    (hm : m₁ ≤ m₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂) :
    synthPreimageNodePoly m₁ R₁ J₁ ≤ synthPreimageNodePoly m₂ R₂ J₂ := by
  dsimp only [synthPreimageNodePoly]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (stateCard_mono hm) (seedCard_mono hR)) (slotCard_mono hJ))
    (by omega)

theorem synthProbNodePoly_mono {R₁ R₂ B₁ B₂ : ℕ}
    (hR : R₁ ≤ R₂) (hB : B₁ ≤ B₂) :
    synthProbNodePoly R₁ B₁ ≤ synthProbNodePoly R₂ B₂ := by
  dsimp only [synthProbNodePoly]
  exact Nat.mul_le_mul (seedCard_mono hR) (by omega)

theorem synthRatioNodePoly_mono {m₁ m₂ B₁ B₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) :
    synthRatioNodePoly m₁ B₁ ≤ synthRatioNodePoly m₂ B₂ := by
  dsimp only [synthRatioNodePoly]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (stateCard_mono hm) 2) (by omega)

theorem uniformTableNodeEnvelope_mono {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂) :
    uniformTableNodeEnvelope m₁ B₁ R₁ J₁ ≤ uniformTableNodeEnvelope m₂ B₂ R₂ J₂ := by
  dsimp only [uniformTableNodeEnvelope]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_left (stateCard_mono hm) 2) (seedCard_mono hR))
      (slotCard_mono hJ))
    (by omega)

theorem uniformTableDimEnvelope_mono {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂) :
    uniformTableDimEnvelope m₁ B₁ R₁ J₁ ≤ uniformTableDimEnvelope m₂ B₂ R₂ J₂ := by
  have hu := uniformTableNodeEnvelope_mono hm hB hR hJ
  dsimp only [uniformTableDimEnvelope]
  omega

theorem cardinalityDescriptorBillPoly_mono {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂) :
    cardinalityDescriptorBillPoly m₁ B₁ R₁ J₁ ≤
      cardinalityDescriptorBillPoly m₂ B₂ R₂ J₂ := by
  have hM := uniformTableDimEnvelope_mono hm hB hR hJ
  have hM2 := Nat.pow_le_pow_left hM 2
  dsimp only [cardinalityDescriptorBillPoly]
  omega

theorem cardinalityHostScalePoly_mono {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ k₁ k₂ b₁ b₂ j₁ j₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂)
    (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) (hj : j₁ ≤ j₂) :
    cardinalityHostScalePoly m₁ B₁ R₁ J₁ k₁ b₁ j₁ ≤
      cardinalityHostScalePoly m₂ B₂ R₂ J₂ k₂ b₂ j₂ := by
  have hd := cardinalityDescriptorBillPoly_mono hm hB hR hJ
  have hcap := Nat.mul_le_mul (seedCard_mono hR) (slotCard_mono hJ)
  dsimp only [cardinalityHostScalePoly]
  omega

theorem slots_mono {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) :
    slots p₁ ≤ slots p₂ :=
  Nat.pow_le_pow_right (by omega) (by omega)

theorem massWidth_mono {c₁ c₂ p₁ p₂ : ℕ} (hc : c₁ ≤ c₂) (hp : p₁ ≤ p₂) :
    massWidth c₁ p₁ ≤ massWidth c₂ p₂ := by
  dsimp only [massWidth]
  omega

theorem bankWidth_mono {c₁ c₂ p₁ p₂ : ℕ} (hc : c₁ ≤ c₂) (hp : p₁ ≤ p₂) :
    bankWidth c₁ p₁ ≤ bankWidth c₂ p₂ := by
  have hs := Nat.mul_le_mul (slots_mono hp) hc
  dsimp only [bankWidth]
  omega

theorem chooser_nodeCount_mono {c₁ c₂ p₁ p₂ : ℕ} (hc : c₁ ≤ c₂) (hp : p₁ ≤ p₂) :
    RegisteredScanChooser.nodeCount c₁ p₁ ≤ RegisteredScanChooser.nodeCount c₂ p₂ := by
  have hw := massWidth_mono hc hp
  have hs := slots_mono hp
  have hmul :
      slots p₁ * (16 * massWidth c₁ p₁ + 3 * (p₁ + 1)) ≤
        slots p₂ * (16 * massWidth c₂ p₂ + 3 * (p₂ + 1)) :=
    Nat.mul_le_mul hs (by omega)
  dsimp only [RegisteredScanChooser.nodeCount]
  omega

theorem stageGateBound_mono {c₁ c₂ p₁ p₂ b₁ b₂ : ℕ}
    (hc : c₁ ≤ c₂) (hp : p₁ ≤ p₂) (hb : b₁ ≤ b₂) :
    RegisteredScanDepth.stageGateBound c₁ p₁ b₁ ≤
      RegisteredScanDepth.stageGateBound c₂ p₂ b₂ := by
  have hnc := chooser_nodeCount_mono hc hp
  have hw := massWidth_mono hc hp
  have hsq :
      (massWidth c₁ p₁ + b₁ + 3) ^ 2 ≤ (massWidth c₂ p₂ + b₂ + 3) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hmul :
      256 * b₁ * (massWidth c₁ p₁ + b₁ + 3) ^ 2 ≤
        256 * b₂ * (massWidth c₂ p₂ + b₂ + 3) ^ 2 :=
    Nat.mul_le_mul (by omega) hsq
  dsimp only [RegisteredScanDepth.stageGateBound]
  omega

theorem cardinalitySlotNodePoly_mono {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ k₁ k₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂) (hk : k₁ ≤ k₂) :
    cardinalitySlotNodePoly m₁ B₁ R₁ J₁ k₁ ≤
      cardinalitySlotNodePoly m₂ B₂ R₂ J₂ k₂ := by
  have hp := synthProbNodePoly_mono hR hB
  have hpre := synthPreimageNodePoly_mono hm hR hJ
  have hrat := synthRatioNodePoly_mono hm hB
  have hB2 := Nat.pow_le_pow_left hB 2
  have hkB2 : (k₁ + 2 * B₁) ^ 2 ≤ (k₂ + 2 * B₂) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  dsimp only [cardinalitySlotNodePoly]
  omega

theorem cardinalityLeafArrayNodePoly_mono {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ p₁ p₂ k₁ k₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂)
    (hp : p₁ ≤ p₂) (hk : k₁ ≤ k₂) :
    cardinalityLeafArrayNodePoly m₁ B₁ R₁ J₁ p₁ k₁ ≤
      cardinalityLeafArrayNodePoly m₂ B₂ R₂ J₂ p₂ k₂ := by
  have hs := cardinalitySlotNodePoly_mono hm hB hR hJ hk
  have hmul := Nat.mul_le_mul (slots_mono hp) hs
  dsimp only [cardinalityLeafArrayNodePoly]
  omega

theorem cardinalityScannerNodePoly_mono {m₁ m₂ R₁ R₂ J₁ J₂ : ℕ}
    (hm : m₁ ≤ m₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂) :
    cardinalityScannerNodePoly m₁ R₁ J₁ ≤
      cardinalityScannerNodePoly m₂ R₂ J₂ := by
  have himg := synthImageNodePoly_mono hm hR
  have hpre := synthPreimageNodePoly_mono hm hR hJ
  have hmul :
      slotCard J₁ * (synthPreimageNodePoly m₁ R₁ J₁ + 3 * m₁ + 4 + 3 * J₁) ≤
        slotCard J₂ * (synthPreimageNodePoly m₂ R₂ J₂ + 3 * m₂ + 4 + 3 * J₂) :=
    Nat.mul_le_mul (slotCard_mono hJ) (by omega)
  dsimp only [cardinalityScannerNodePoly]
  omega

theorem cardinalityCleanupWidthPoly_mono
    {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ p₁ p₂ k₁ k₂ b₁ b₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂)
    (hp : p₁ ≤ p₂) (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) :
    cardinalityCleanupWidthPoly m₁ B₁ R₁ J₁ p₁ k₁ b₁ ≤
      cardinalityCleanupWidthPoly m₂ B₂ R₂ J₂ p₂ k₂ b₂ := by
  have hw := massWidth_mono (Nat.add_le_add_right hk 1) hp
  have hbw := bankWidth_mono (Nat.add_le_add_right hk 1) hp
  have hnc := chooser_nodeCount_mono (Nat.add_le_add_right hk 1) hp
  have hleaf := cardinalityLeafArrayNodePoly_mono hm hB hR hJ hp hk
  have hpre := synthPreimageNodePoly_mono hm hR hJ
  have hscan := cardinalityScannerNodePoly_mono hm hR hJ
  have hsq :
      (massWidth (k₁ + 1) p₁ + b₁ + 3) ^ 2 ≤ (massWidth (k₂ + 1) p₂ + b₂ + 3) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hmul :
      256 * b₁ * (massWidth (k₁ + 1) p₁ + b₁ + 3) ^ 2 ≤
        256 * b₂ * (massWidth (k₂ + 1) p₂ + b₂ + 3) ^ 2 :=
    Nat.mul_le_mul (by omega) hsq
  dsimp only [cardinalityCleanupWidthPoly]
  omega

theorem cardinalityWordGatePoly_mono
    {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ p₁ p₂ k₁ k₂ b₁ b₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂)
    (hp : p₁ ≤ p₂) (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) :
    cardinalityWordGatePoly m₁ B₁ R₁ J₁ p₁ k₁ b₁ ≤
      cardinalityWordGatePoly m₂ B₂ R₂ J₂ p₂ k₂ b₂ := by
  have hleaf := cardinalityLeafArrayNodePoly_mono hm hB hR hJ hp hk
  have hslk := Nat.mul_le_mul (slots_mono hp) (Nat.add_le_add_right hk 1)
  have hstg := Nat.mul_le_mul (Nat.add_le_add_right hp 1)
    (stageGateBound_mono (Nat.add_le_add_right hk 1) hp hb)
  have hpre := synthPreimageNodePoly_mono hm hR hJ
  have hscan := cardinalityScannerNodePoly_mono hm hR hJ
  dsimp only [cardinalityWordGatePoly]
  omega

theorem cardinalityDriverBudgetPoly_mono
    {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ p₁ p₂ k₁ k₂ b₁ b₂ j₁ j₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂)
    (hp : p₁ ≤ p₂) (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) (hj : j₁ ≤ j₂) :
    cardinalityDriverBudgetPoly m₁ B₁ R₁ J₁ p₁ k₁ b₁ j₁ ≤
      cardinalityDriverBudgetPoly m₂ B₂ R₂ J₂ p₂ k₂ b₂ j₂ := by
  have hL := cardinalityCleanupWidthPoly_mono hm hB hR hJ hp hk hb
  have hG := cardinalityWordGatePoly_mono hm hB hR hJ hp hk hb
  have hmul1 :
      (cardinalityWordGatePoly m₁ B₁ R₁ J₁ p₁ k₁ b₁ + 3 * m₁) *
        (7 + 2 * (2 * cardinalityCleanupWidthPoly m₁ B₁ R₁ J₁ p₁ k₁ b₁ + 1)) ≤
        (cardinalityWordGatePoly m₂ B₂ R₂ J₂ p₂ k₂ b₂ + 3 * m₂) *
          (7 + 2 * (2 * cardinalityCleanupWidthPoly m₂ B₂ R₂ J₂ p₂ k₂ b₂ + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hmul2 :
      R₁ * (1 + (2 * cardinalityCleanupWidthPoly m₁ B₁ R₁ J₁ p₁ k₁ b₁ + 1)) ≤
        R₂ * (1 + (2 * cardinalityCleanupWidthPoly m₂ B₂ R₂ J₂ p₂ k₂ b₂ + 1)) :=
    Nat.mul_le_mul hR (by omega)
  dsimp only [cardinalityDriverBudgetPoly]
  omega

theorem cardinalityInitialEmitBudgetPoly_mono
    {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ p₁ p₂ k₁ k₂ b₁ b₂ j₁ j₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂)
    (hp : p₁ ≤ p₂) (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) (hj : j₁ ≤ j₂) :
    cardinalityInitialEmitBudgetPoly m₁ B₁ R₁ J₁ p₁ k₁ b₁ j₁ ≤
      cardinalityInitialEmitBudgetPoly m₂ B₂ R₂ J₂ p₂ k₂ b₂ j₂ := by
  have hD := cardinalityDriverBudgetPoly_mono hm hB hR hJ hp hk hb hj
  have hG := cardinalityWordGatePoly_mono hm hB hR hJ hp hk hb
  dsimp only [cardinalityInitialEmitBudgetPoly]
  omega

theorem cardinalityMaxControllerStepsPoly_mono
    {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ p₁ p₂ k₁ k₂ b₁ b₂ j₁ j₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂)
    (hp : p₁ ≤ p₂) (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) (hj : j₁ ≤ j₂) :
    cardinalityMaxControllerStepsPoly m₁ B₁ R₁ J₁ p₁ k₁ b₁ j₁ ≤
      cardinalityMaxControllerStepsPoly m₂ B₂ R₂ J₂ p₂ k₂ b₂ j₂ := by
  have hG := cardinalityWordGatePoly_mono hm hB hR hJ hp hk hb
  have hmul :
      j₁ * (cardinalityWordGatePoly m₁ B₁ R₁ J₁ p₁ k₁ b₁ + 3 * m₁ + 4 * R₁ + 4) ≤
        j₂ * (cardinalityWordGatePoly m₂ B₂ R₂ J₂ p₂ k₂ b₂ + 3 * m₂ + 4 * R₂ + 4) :=
    Nat.mul_le_mul hj (by omega)
  dsimp only [cardinalityMaxControllerStepsPoly]
  omega

theorem cardinalityExecutionPolyEnvelope_mono
    {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ C_init₁ C_init₂ C_loop₁ C_loop₂ p₁ p₂ k₁ k₂ b₁ b₂ j₁ j₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂)
    (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂)
    (hp : p₁ ≤ p₂) (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) (hj : j₁ ≤ j₂) :
    (cardinalityExecutionPolyEnvelope m₁ B₁ R₁ J₁ C_init₁ C_loop₁ p₁ k₁ b₁ j₁).Le
      (cardinalityExecutionPolyEnvelope m₂ B₂ R₂ J₂ C_init₂ C_loop₂ p₂ k₂ b₂ j₂) := by
  have hd := cardinalityDescriptorBillPoly_mono hm hB hR hJ
  have hU := cardinalityHostScalePoly_mono hm hB hR hJ hk hb hj
  have hL := cardinalityCleanupWidthPoly_mono hm hB hR hJ hp hk hb
  have hG := cardinalityWordGatePoly_mono hm hB hR hJ hp hk hb
  have hE := cardinalityInitialEmitBudgetPoly_mono hm hB hR hJ hp hk hb hj
  have hD := cardinalityDriverBudgetPoly_mono hm hB hR hJ hp hk hb hj
  have hS := cardinalityMaxControllerStepsPoly_mono hm hB hR hJ hp hk hb hj
  refine ⟨hd, hU, hL, hG, hE, hD,
    Nat.mul_le_mul (Nat.mul_le_mul hCi hS) (Nat.pow_le_pow_left hE 12),
    hS,
    Nat.mul_le_mul (Nat.mul_le_mul hCl hS) (Nat.pow_le_pow_left hD 3),
    le_rfl,
    Nat.mul_le_mul hj (by omega),
    Nat.mul_le_mul hj hR⟩

/-! ## Part 2: Monotonicity of Mixing Step Schedules & Logarithmic Precision Schedules -/

theorem quantitativeMixingSteps_mono {N₁ N₂ B₁ B₂ K₁ K₂ : ℕ}
    (hN : N₁ ≤ N₂) (hB : B₁ ≤ B₂) (hK : K₁ ≤ K₂) :
    quantitativeMixingSteps N₁ B₁ K₁ ≤ quantitativeMixingSteps N₂ B₂ K₂ := by
  dsimp only [quantitativeMixingSteps]
  exact Nat.mul_le_mul hN (by omega)

theorem multiStepQuantitativeMixingSteps_mono {r₁ r₂ N₁ N₂ B₁ B₂ K₁ K₂ : ℕ}
    (hr : r₁ ≤ r₂) (hN : N₁ ≤ N₂) (hB : B₁ ≤ B₂) (hK : K₁ ≤ K₂) :
    multiStepQuantitativeMixingSteps r₁ N₁ B₁ K₁ ≤
      multiStepQuantitativeMixingSteps r₂ N₂ B₂ K₂ := by
  dsimp only [multiStepQuantitativeMixingSteps]
  exact Nat.mul_le_mul (quantitativeMixingSteps_mono hN hB hK) hr

theorem positiveHeightMixingSchedule_mono {r₁ r₂ N₁ N₂ B₁ B₂ K₁ K₂ : ℕ}
    (hr : r₁ ≤ r₂) (hN : N₁ ≤ N₂) (hB : B₁ ≤ B₂) (hK : K₁ ≤ K₂) :
    positiveHeightMixingSchedule r₁ N₁ B₁ K₁ ≤
      positiveHeightMixingSchedule r₂ N₂ B₂ K₂ :=
  multiStepQuantitativeMixingSteps_mono hr hN hB (Nat.add_le_add_right hK 1)

theorem trajectoryCompilationPrecision_mono {t₁ t₂ B₁ B₂ K₁ K₂ : ℕ}
    (ht : t₁ ≤ t₂) (hB : B₁ ≤ B₂) (hK : K₁ ≤ K₂) :
    trajectoryCompilationPrecision t₁ B₁ K₁ ≤
      trajectoryCompilationPrecision t₂ B₂ K₂ := by
  have hsize := Nat.size_le_size ht
  dsimp only [trajectoryCompilationPrecision]
  omega

theorem multiStepTrajectoryCompilationPrecision_mono
    {r₁ r₂ N₁ N₂ Bc₁ Bc₂ BM₁ BM₂ K₁ K₂ : ℕ}
    (hr : r₁ ≤ r₂) (hN : N₁ ≤ N₂) (hBc : Bc₁ ≤ Bc₂) (hBM : BM₁ ≤ BM₂) (hK : K₁ ≤ K₂) :
    multiStepTrajectoryCompilationPrecision r₁ N₁ Bc₁ BM₁ K₁ ≤
      multiStepTrajectoryCompilationPrecision r₂ N₂ Bc₂ BM₂ K₂ :=
  trajectoryCompilationPrecision_mono
    (multiStepQuantitativeMixingSteps_mono hr hN hBc (Nat.add_le_add_right hK 1))
    hBM hK

/-! ## Part 3: Closed-Form Logarithmic Precision & Angle Bit-Width Schedules -/

/-- Closed-form logarithmic dyadic count precision schedule dominating both the shared
rational trajectory compilation precision `multiStepTrajectoryCompilationPrecision` and the
positive-height registered-scan count rounding budget `1 / 2 ^ k ≤ ε ^ 2 / (128 * κ * 2 ^ J * j ^ 2)`. -/
def registeredScanLogCountPrecision (p r_step N_ε B_c B_M K : ℕ) : ℕ :=
  multiStepTrajectoryCompilationPrecision r_step N_ε B_c B_M K +
    (p + 1) + 2 * Nat.size (positiveHeightMixingSchedule r_step N_ε B_c K) + 2 * K + 7

/-- Closed-form logarithmic angle bit-width schedule dominating `2 ≤ b` and the
positive-height registered-scan rotation angle budget `48 * j * (p + 1) / ε ≤ 2 ^ b`. -/
def registeredScanLogAngleBits (p r_step N_ε B_c K : ℕ) : ℕ :=
  Nat.size (positiveHeightMixingSchedule r_step N_ε B_c K) + Nat.size (p + 1) + K + 6

theorem multiStepTrajectoryCompilationPrecision_le_registeredScanLogCountPrecision
    (p r_step N_ε B_c B_M K : ℕ) :
    multiStepTrajectoryCompilationPrecision r_step N_ε B_c B_M K ≤
      registeredScanLogCountPrecision p r_step N_ε B_c B_M K := by
  dsimp only [registeredScanLogCountPrecision]
  omega

theorem registeredScanLogCountPrecision_step_error_budget
    (p r_step N_ε B_c B_M K : ℕ) :
    let t := multiStepQuantitativeMixingSteps r_step N_ε B_c (K + 1)
    let k := registeredScanLogCountPrecision p r_step N_ε B_c B_M K
    (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) ≤ (1 / 2 : ℝ) ^ (K + 1) :=
  trajectoryCompilationPrecision_step_error_budget
    (multiStepQuantitativeMixingSteps r_step N_ε B_c (K + 1)) B_M K
    (registeredScanLogCountPrecision p r_step N_ε B_c B_M K)
    (multiStepTrajectoryCompilationPrecision_le_registeredScanLogCountPrecision
      p r_step N_ε B_c B_M K)

theorem two_le_registeredScanLogAngleBits (p r_step N_ε B_c K : ℕ) :
    2 ≤ registeredScanLogAngleBits p r_step N_ε B_c K := by
  dsimp only [registeredScanLogAngleBits]
  omega

theorem pos_registeredScanLogAngleBits (p r_step N_ε B_c K : ℕ) :
    0 < registeredScanLogAngleBits p r_step N_ε B_c K := by
  dsimp only [registeredScanLogAngleBits]
  omega

theorem registeredScanLogCountPrecision_mono
    {p₁ p₂ r₁ r₂ N₁ N₂ Bc₁ Bc₂ BM₁ BM₂ K₁ K₂ : ℕ}
    (hp : p₁ ≤ p₂) (hr : r₁ ≤ r₂) (hN : N₁ ≤ N₂)
    (hBc : Bc₁ ≤ Bc₂) (hBM : BM₁ ≤ BM₂) (hK : K₁ ≤ K₂) :
    registeredScanLogCountPrecision p₁ r₁ N₁ Bc₁ BM₁ K₁ ≤
      registeredScanLogCountPrecision p₂ r₂ N₂ Bc₂ BM₂ K₂ := by
  have hm := multiStepTrajectoryCompilationPrecision_mono hr hN hBc hBM hK
  have hj := Nat.size_le_size (positiveHeightMixingSchedule_mono hr hN hBc hK)
  dsimp only [registeredScanLogCountPrecision]
  omega

theorem registeredScanLogAngleBits_mono
    {p₁ p₂ r₁ r₂ N₁ N₂ Bc₁ Bc₂ K₁ K₂ : ℕ}
    (hp : p₁ ≤ p₂) (hr : r₁ ≤ r₂) (hN : N₁ ≤ N₂) (hBc : Bc₁ ≤ Bc₂) (hK : K₁ ≤ K₂) :
    registeredScanLogAngleBits p₁ r₁ N₁ Bc₁ K₁ ≤
      registeredScanLogAngleBits p₂ r₂ N₂ Bc₂ K₂ := by
  have hj := Nat.size_le_size (positiveHeightMixingSchedule_mono hr hN hBc hK)
  have hp' := Nat.size_le_size (Nat.add_le_add_right hp 1)
  dsimp only [registeredScanLogAngleBits]
  omega

theorem registeredScanLogAngleBits_rot_budget (p r_step N_ε B_c K : ℕ) :
    48 * (positiveHeightMixingSchedule r_step N_ε B_c K : ℝ) * ((p + 1 : ℕ) : ℝ) /
      ((1 / 2 : ℝ) ^ K) ≤
      ((2 ^ registeredScanLogAngleBits p r_step N_ε B_c K : ℕ) : ℝ) := by
  let j := positiveHeightMixingSchedule r_step N_ε B_c K
  have hj : (j : ℝ) ≤ (2 : ℝ) ^ Nat.size j := nat_cast_le_two_pow_size j
  have hp : ((p + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.size (p + 1) := nat_cast_le_two_pow_size (p + 1)
  have h48 : (48 : ℝ) ≤ (2 : ℝ) ^ 6 := by norm_num
  have hprod1 : 48 * (j : ℝ) ≤ (2 : ℝ) ^ 6 * (2 : ℝ) ^ Nat.size j :=
    mul_le_mul h48 hj (Nat.cast_nonneg j) (by positivity)
  have hprod2 : 48 * (j : ℝ) * ((p + 1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ 6 * (2 : ℝ) ^ Nat.size j * (2 : ℝ) ^ Nat.size (p + 1) :=
    mul_le_mul hprod1 hp (Nat.cast_nonneg (p + 1)) (by positivity)
  have hdiv_eq :
      48 * (j : ℝ) * ((p + 1 : ℕ) : ℝ) / ((1 / 2 : ℝ) ^ K) =
        48 * (j : ℝ) * ((p + 1 : ℕ) : ℝ) * (2 : ℝ) ^ K := by
    rw [one_div, inv_pow, div_inv_eq_mul]
  have hexp :
      6 + Nat.size j + Nat.size (p + 1) + K =
        registeredScanLogAngleBits p r_step N_ε B_c K := by
    dsimp only [registeredScanLogAngleBits, j]
    omega
  rw [hdiv_eq]
  calc 48 * (j : ℝ) * ((p + 1 : ℕ) : ℝ) * (2 : ℝ) ^ K
      ≤ ((2 : ℝ) ^ 6 * (2 : ℝ) ^ Nat.size j * (2 : ℝ) ^ Nat.size (p + 1)) * (2 : ℝ) ^ K :=
        mul_le_mul_of_nonneg_right hprod2 (by positivity)
    _ = (2 : ℝ) ^ (6 + Nat.size j + Nat.size (p + 1) + K) := by
        rw [← pow_add, ← pow_add, ← pow_add]
    _ = (2 : ℝ) ^ (registeredScanLogAngleBits p r_step N_ε B_c K) := by
        rw [hexp]
    _ = ((2 ^ registeredScanLogAngleBits p r_step N_ε B_c K : ℕ) : ℝ) := by
        norm_cast

theorem grandRepresentation_pos {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) : 0 < κ := by
  by_contra h
  have hz : κ = 0 := Nat.eq_zero_of_not_pos h
  subst hz
  simpa using G.normalized

theorem registeredScanLogCountPrecision_rounding_mul_le
    {κ R J p : ℕ} (hR : κ ≤ 2 ^ R) (hcap : R + J = p + 1)
    (r_step N_ε B_c B_M K : ℕ) :
    (128 * ((κ * 2 ^ J : ℕ) : ℝ) *
      (positiveHeightMixingSchedule r_step N_ε B_c K : ℝ) ^ 2) *
      (2 : ℝ) ^ (2 * K) ≤
      ((2 ^ registeredScanLogCountPrecision p r_step N_ε B_c B_M K : ℕ) : ℝ) := by
  let j := positiveHeightMixingSchedule r_step N_ε B_c K
  have h128 : (128 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
  have hκJ_nat : κ * 2 ^ J ≤ 2 ^ (p + 1) := by
    calc κ * 2 ^ J ≤ 2 ^ R * 2 ^ J := Nat.mul_le_mul_right (2 ^ J) hR
      _ = 2 ^ (R + J) := (Nat.pow_add 2 R J).symm
      _ = 2 ^ (p + 1) := by rw [hcap]
  have hκJ : ((κ * 2 ^ J : ℕ) : ℝ) ≤ (2 : ℝ) ^ (p + 1) := by
    exact_mod_cast hκJ_nat
  have hj : (j : ℝ) ≤ (2 : ℝ) ^ Nat.size j := nat_cast_le_two_pow_size j
  have hj2 : (j : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * Nat.size j) := by
    calc (j : ℝ) ^ 2 ≤ ((2 : ℝ) ^ Nat.size j) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg j) hj 2
      _ = (2 : ℝ) ^ (Nat.size j * 2) := (pow_mul (2 : ℝ) (Nat.size j) 2).symm
      _ = (2 : ℝ) ^ (2 * Nat.size j) := by rw [Nat.mul_comm]
  have hprod1 : 128 * ((κ * 2 ^ J : ℕ) : ℝ) ≤ (2 : ℝ) ^ 7 * (2 : ℝ) ^ (p + 1) := by
    rw [h128]
    exact mul_le_mul_of_nonneg_left hκJ (by positivity)
  have hprod2 :
      128 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2 ≤
        (2 : ℝ) ^ 7 * (2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (2 * Nat.size j) :=
    mul_le_mul hprod1 hj2 (by positivity) (by positivity)
  have hprod3 :
      (128 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2) * (2 : ℝ) ^ (2 * K) ≤
        ((2 : ℝ) ^ 7 * (2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (2 * Nat.size j)) * (2 : ℝ) ^ (2 * K) :=
    mul_le_mul_of_nonneg_right hprod2 (by positivity)
  have hexp :
      7 + (p + 1) + 2 * Nat.size j + 2 * K ≤
        registeredScanLogCountPrecision p r_step N_ε B_c B_M K := by
    dsimp only [registeredScanLogCountPrecision, j]
    omega
  calc (128 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2) * (2 : ℝ) ^ (2 * K)
      ≤ ((2 : ℝ) ^ 7 * (2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (2 * Nat.size j)) * (2 : ℝ) ^ (2 * K) :=
        hprod3
    _ = (2 : ℝ) ^ (7 + (p + 1) + 2 * Nat.size j + 2 * K) := by
        rw [← pow_add, ← pow_add, ← pow_add]
    _ ≤ (2 : ℝ) ^ (registeredScanLogCountPrecision p r_step N_ε B_c B_M K) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
    _ = ((2 ^ registeredScanLogCountPrecision p r_step N_ε B_c B_M K : ℕ) : ℝ) := by
        norm_cast

theorem registeredScanLogCountPrecision_rounding_budget
    {κ R J p : ℕ} (hκ : 0 < κ) (hR : κ ≤ 2 ^ R) (hcap : R + J = p + 1)
    (r_step N_ε B_c B_M K : ℕ)
    (hj : 1 ≤ positiveHeightMixingSchedule r_step N_ε B_c K) :
    1 / ((2 ^ registeredScanLogCountPrecision p r_step N_ε B_c B_M K : ℕ) : ℝ) ≤
      ((1 / 2 : ℝ) ^ K) ^ 2 /
        (128 * ((κ * 2 ^ J : ℕ) : ℝ) *
          (positiveHeightMixingSchedule r_step N_ε B_c K : ℝ) ^ 2) := by
  let j := positiveHeightMixingSchedule r_step N_ε B_c K
  let D : ℝ := 128 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2
  have hκJ_pos : 0 < κ * 2 ^ J := Nat.mul_pos hκ (by positivity)
  have hj_pos : 0 < j := Nat.lt_of_lt_of_le Nat.zero_lt_one hj
  have hD_pos : 0 < D := by
    dsimp only [D]
    positivity
  have hmul := registeredScanLogCountPrecision_rounding_mul_le hR hcap r_step N_ε B_c B_M K
  have hpow_half : ((1 / 2 : ℝ) ^ K) ^ 2 = 1 / (2 : ℝ) ^ (2 * K) := by
    rw [← pow_mul, Nat.mul_comm K 2, _root_.one_div_pow]
  rw [hpow_half, div_div]
  exact one_div_le_one_div_of_le (mul_pos (by positivity) hD_pos) (by linarith [hmul])

/-! ## Part 4: Closed-Form Logarithmic Complexity Envelopes & Master Endpoint -/

/-- Closed-form `natBits`-free polynomial bound on `hostScaleU` evaluated at the logarithmic
precision schedules `registeredScanLogCountPrecision`, `registeredScanLogAngleBits`, and
`positiveHeightMixingSchedule`. -/
def logarithmicHostScalePoly (m B R J p r_step N_ε B_c B_M K : ℕ) : ℕ :=
  cardinalityHostScalePoly m B R J
    (registeredScanLogCountPrecision p r_step N_ε B_c B_M K)
    (registeredScanLogAngleBits p r_step N_ε B_c K)
    (positiveHeightMixingSchedule r_step N_ε B_c K)

/-- Closed-form `natBits`-free 12-component execution envelope evaluated at the logarithmic
precision schedules `registeredScanLogCountPrecision`, `registeredScanLogAngleBits`, and
`positiveHeightMixingSchedule`. -/
def logarithmicExecutionPolyEnvelope
    (m B R J C_init C_loop p r_step N_ε B_c B_M K : ℕ) : TotalExecutionLedger :=
  cardinalityExecutionPolyEnvelope m B R J C_init C_loop p
    (registeredScanLogCountPrecision p r_step N_ε B_c B_M K)
    (registeredScanLogAngleBits p r_step N_ε B_c K)
    (positiveHeightMixingSchedule r_step N_ε B_c K)

theorem logarithmicHostScalePoly_mono
    {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ p₁ p₂ r₁ r₂ N₁ N₂ Bc₁ Bc₂ BM₁ BM₂ K₁ K₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂)
    (hp : p₁ ≤ p₂) (hr : r₁ ≤ r₂) (hN : N₁ ≤ N₂)
    (hBc : Bc₁ ≤ Bc₂) (hBM : BM₁ ≤ BM₂) (hK : K₁ ≤ K₂) :
    logarithmicHostScalePoly m₁ B₁ R₁ J₁ p₁ r₁ N₁ Bc₁ BM₁ K₁ ≤
      logarithmicHostScalePoly m₂ B₂ R₂ J₂ p₂ r₂ N₂ Bc₂ BM₂ K₂ :=
  cardinalityHostScalePoly_mono hm hB hR hJ
    (registeredScanLogCountPrecision_mono hp hr hN hBc hBM hK)
    (registeredScanLogAngleBits_mono hp hr hN hBc hK)
    (positiveHeightMixingSchedule_mono hr hN hBc hK)

theorem logarithmicExecutionPolyEnvelope_mono
    {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ C_init₁ C_init₂ C_loop₁ C_loop₂
      p₁ p₂ r₁ r₂ N₁ N₂ Bc₁ Bc₂ BM₁ BM₂ K₁ K₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂)
    (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂)
    (hp : p₁ ≤ p₂) (hr : r₁ ≤ r₂) (hN : N₁ ≤ N₂)
    (hBc : Bc₁ ≤ Bc₂) (hBM : BM₁ ≤ BM₂) (hK : K₁ ≤ K₂) :
    (logarithmicExecutionPolyEnvelope m₁ B₁ R₁ J₁ C_init₁ C_loop₁ p₁ r₁ N₁ Bc₁ BM₁ K₁).Le
      (logarithmicExecutionPolyEnvelope m₂ B₂ R₂ J₂ C_init₂ C_loop₂ p₂ r₂ N₂ Bc₂ BM₂ K₂) :=
  cardinalityExecutionPolyEnvelope_mono hm hB hR hJ hCi hCl hp
    (registeredScanLogCountPrecision_mono hp hr hN hBc hBM hK)
    (registeredScanLogAngleBits_mono hp hr hN hBc hK)
    (positiveHeightMixingSchedule_mono hr hN hBc hK)

theorem synth_rollingCost_le_logarithmicHostScalePoly
    {n κ m B R J : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (p r_step N_ε B_c B_M K : ℕ) :
    let k := registeredScanLogCountPrecision p r_step N_ε B_c B_M K
    let b := registeredScanLogAngleBits p r_step N_ε B_c K
    let c := fullSourceRollingCost
      (synthImageTable G m R)
      (synthPreimageTable m R J lookup)
      (synthProbTable D R B)
      (synthRatioTable D m B) k b
    let U_log := logarithmicHostScalePoly m B R J p r_step N_ε B_c B_M K
    c.workSteps ≤ 20000 * U_log ^ 4 ∧
    c.bitTraffic ≤ 51200200000 * U_log ^ 8 ∧
    c.peakLiveBits ≤ 12300000000000 * U_log ^ 8 :=
  synth_rollingCost_le_cardinalityPoly (m := m) (B := B) (R := R) G lookup D
    (registeredScanLogCountPrecision p r_step N_ε B_c B_M K)
    (registeredScanLogAngleBits p r_step N_ε B_c K)
    (positiveHeightMixingSchedule r_step N_ε B_c K)

/-- Four-level execution ledger hierarchy instantiated at the closed-form logarithmic
schedules `k = registeredScanLogCountPrecision p r_step N_ε B_c B_M K`,
`b = registeredScanLogAngleBits p r_step N_ε B_c K`, and
`j = positiveHeightMixingSchedule r_step N_ε B_c K`. -/
theorem logarithmic_four_level_ledger_hierarchy
    {n κ m B R J p : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (hB : 0 < B) (hcap : R + J = p + 1)
    (C_init C_loop r_step N_ε B_c B_M K : ℕ)
    {k₀ totalSteps : ℕ} {ev₀ evFinal st₀ stFinal}
    {fbs : List (Option (Fin 2))} {ψ tr}
    (h₀ : FirstEvent
      (partialCleanupWordFromTables κ
        (synthImageTable G m R) (synthImageBlock G m R)
        (synthPreimageTable m R J lookup) (synthPreimageBlock m R J lookup)
        (synthProbTable D R B) (synthProbBlock D R B)
        (synthRatioTable D m B) (synthRatioBlock D m B)
        (registeredScanLogCountPrecision p r_step N_ε B_c B_M K) hB hcap
        (registeredScanLogAngleBits p r_step N_ε B_c K)
        (pos_registeredScanLogAngleBits p r_step N_ε B_c K)
        (matches_synthImageTable G m R)
        (matches_synthPreimageTable m R J lookup)
        (matches_synthProbTable D R B)
        (matches_synthRatioTable D m B))
      (GrandObserved.seedWires
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock m R J lookup) (synthProbBlock D R B)
            (synthRatioBlock D m B)
            (registeredScanLogCountPrecision p r_step N_ε B_c B_M K) hB hcap)
          (registeredScanLogAngleBits p r_step N_ε B_c K)
          (pos_registeredScanLogAngleBits p r_step N_ε B_c K) hcap
          (synthPreimageBlock m R J lookup).nodes
          (GrandDAGScan.block (synthImageBlock G m R) (synthPreimageBlock m R J lookup)).nodes))
      (GrandReturned.swapWord
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock m R J lookup) (synthProbBlock D R B)
            (synthRatioBlock D m B)
            (registeredScanLogCountPrecision p r_step N_ε B_c B_M K) hB hcap)
          (registeredScanLogAngleBits p r_step N_ε B_c K)
          (pos_registeredScanLogAngleBits p r_step N_ε B_c K) hcap
          (synthPreimageBlock m R J lookup).nodes
          (GrandDAGScan.block (synthImageBlock G m R) (synthPreimageBlock m R J lookup)).nodes))
      [.repeat (positiveHeightMixingSchedule r_step N_ε B_c K)] k₀ ev₀ st₀)
    (htr : ExternalTranscript
      (partialCleanupWordFromTables κ
        (synthImageTable G m R) (synthImageBlock G m R)
        (synthPreimageTable m R J lookup) (synthPreimageBlock m R J lookup)
        (synthProbTable D R B) (synthProbBlock D R B)
        (synthRatioTable D m B) (synthRatioBlock D m B)
        (registeredScanLogCountPrecision p r_step N_ε B_c B_M K) hB hcap
        (registeredScanLogAngleBits p r_step N_ε B_c K)
        (pos_registeredScanLogAngleBits p r_step N_ε B_c K)
        (matches_synthImageTable G m R)
        (matches_synthPreimageTable m R J lookup)
        (matches_synthProbTable D R B)
        (matches_synthRatioTable D m B))
      (GrandObserved.seedWires
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock m R J lookup) (synthProbBlock D R B)
            (synthRatioBlock D m B)
            (registeredScanLogCountPrecision p r_step N_ε B_c B_M K) hB hcap)
          (registeredScanLogAngleBits p r_step N_ε B_c K)
          (pos_registeredScanLogAngleBits p r_step N_ε B_c K) hcap
          (synthPreimageBlock m R J lookup).nodes
          (GrandDAGScan.block (synthImageBlock G m R) (synthPreimageBlock m R J lookup)).nodes))
      (GrandReturned.swapWord
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock m R J lookup) (synthProbBlock D R B)
            (synthRatioBlock D m B)
            (registeredScanLogCountPrecision p r_step N_ε B_c B_M K) hB hcap)
          (registeredScanLogAngleBits p r_step N_ε B_c K)
          (pos_registeredScanLogAngleBits p r_step N_ε B_c K) hcap
          (synthPreimageBlock m R J lookup).nodes
          (GrandDAGScan.block (synthImageBlock G m R) (synthPreimageBlock m R J lookup)).nodes))
      ev₀ st₀ fbs totalSteps evFinal stFinal)
    (htrace : tr ∈ observedTraces 1
      (repeatedProgramFromTables κ
        (synthImageTable G m R) (synthImageBlock G m R)
        (synthPreimageTable m R J lookup) (synthPreimageBlock m R J lookup)
        (synthProbTable D R B) (synthProbBlock D R B)
        (synthRatioTable D m B) (synthRatioBlock D m B)
        (registeredScanLogCountPrecision p r_step N_ε B_c B_M K) hB hcap
        (registeredScanLogAngleBits p r_step N_ε B_c K)
        (pos_registeredScanLogAngleBits p r_step N_ε B_c K)
        (matches_synthImageTable G m R)
        (matches_synthPreimageTable m R J lookup)
        (matches_synthProbTable D R B)
        (matches_synthRatioTable D m B)
        (positiveHeightMixingSchedule r_step N_ε B_c K)) ψ) :
    let k := registeredScanLogCountPrecision p r_step N_ε B_c B_M K
    let b := registeredScanLogAngleBits p r_step N_ε B_c K
    let hb := pos_registeredScanLogAngleBits p r_step N_ε B_c K
    let j := positiveHeightMixingSchedule r_step N_ε B_c K
    let imageT := synthImageTable G m R
    let image := synthImageBlock G m R
    let preT := synthPreimageTable m R J lookup
    let pre := synthPreimageBlock m R J lookup
    let probT := synthProbTable D R B
    let prob := synthProbBlock D R B
    let ratioT := synthRatioTable D m B
    let ratio := synthRatioBlock D m B
    let himage := matches_synthImageTable G m R
    let hpre := matches_synthPreimageTable m R J lookup
    let hprob := matches_synthProbTable D R B
    let hratio := matches_synthRatioTable D m B
    let actual := actualExecutionLedger κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr
    let prim := primitiveExecutionEnvelope imageT preT probT ratioT C_init C_loop p k b j
    let univ := universalExecutionEnvelope m B R J C_init C_loop p k b j
    let poly := logarithmicExecutionPolyEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K
    actual.Le prim ∧
    prim.Le univ ∧
    univ.Le poly ∧
    actual.Le univ ∧
    actual.Le poly :=
  master_four_level_ledger_hierarchy G lookup D
    (registeredScanLogCountPrecision p r_step N_ε B_c B_M K) hB hcap
    (registeredScanLogAngleBits p r_step N_ε B_c K)
    (pos_registeredScanLogAngleBits p r_step N_ε B_c K)
    C_init C_loop (positiveHeightMixingSchedule r_step N_ε B_c K)
    h₀ htr htrace

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLogarithmicComplexitySynthesis

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export GrandDAGLogarithmicComplexitySynthesis
  (stateCard_mono seedCard_mono slotCard_mono
   synthImageNodePoly_mono synthPreimageNodePoly_mono
   synthProbNodePoly_mono synthRatioNodePoly_mono
   uniformTableNodeEnvelope_mono uniformTableDimEnvelope_mono
   cardinalityDescriptorBillPoly_mono cardinalityHostScalePoly_mono
   slots_mono massWidth_mono bankWidth_mono chooser_nodeCount_mono stageGateBound_mono
   cardinalitySlotNodePoly_mono cardinalityLeafArrayNodePoly_mono
   cardinalityScannerNodePoly_mono cardinalityCleanupWidthPoly_mono
   cardinalityWordGatePoly_mono cardinalityDriverBudgetPoly_mono
   cardinalityInitialEmitBudgetPoly_mono cardinalityMaxControllerStepsPoly_mono
   cardinalityExecutionPolyEnvelope_mono
   quantitativeMixingSteps_mono multiStepQuantitativeMixingSteps_mono
   positiveHeightMixingSchedule_mono
   trajectoryCompilationPrecision_mono multiStepTrajectoryCompilationPrecision_mono
   registeredScanLogCountPrecision registeredScanLogAngleBits
   multiStepTrajectoryCompilationPrecision_le_registeredScanLogCountPrecision
   registeredScanLogCountPrecision_step_error_budget
   two_le_registeredScanLogAngleBits pos_registeredScanLogAngleBits
   registeredScanLogCountPrecision_mono registeredScanLogAngleBits_mono
   registeredScanLogAngleBits_rot_budget
   grandRepresentation_pos registeredScanLogCountPrecision_rounding_mul_le
   registeredScanLogCountPrecision_rounding_budget
   logarithmicHostScalePoly logarithmicExecutionPolyEnvelope
   logarithmicHostScalePoly_mono logarithmicExecutionPolyEnvelope_mono
   synth_rollingCost_le_logarithmicHostScalePoly
   logarithmic_four_level_ledger_hierarchy)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLogarithmicComplexitySynthesis
  (stateCard_mono seedCard_mono slotCard_mono
   synthImageNodePoly_mono synthPreimageNodePoly_mono
   synthProbNodePoly_mono synthRatioNodePoly_mono
   uniformTableNodeEnvelope_mono uniformTableDimEnvelope_mono
   cardinalityDescriptorBillPoly_mono cardinalityHostScalePoly_mono
   slots_mono massWidth_mono bankWidth_mono chooser_nodeCount_mono stageGateBound_mono
   cardinalitySlotNodePoly_mono cardinalityLeafArrayNodePoly_mono
   cardinalityScannerNodePoly_mono cardinalityCleanupWidthPoly_mono
   cardinalityWordGatePoly_mono cardinalityDriverBudgetPoly_mono
   cardinalityInitialEmitBudgetPoly_mono cardinalityMaxControllerStepsPoly_mono
   cardinalityExecutionPolyEnvelope_mono
   quantitativeMixingSteps_mono multiStepQuantitativeMixingSteps_mono
   positiveHeightMixingSchedule_mono
   trajectoryCompilationPrecision_mono multiStepTrajectoryCompilationPrecision_mono
   registeredScanLogCountPrecision registeredScanLogAngleBits
   multiStepTrajectoryCompilationPrecision_le_registeredScanLogCountPrecision
   registeredScanLogCountPrecision_step_error_budget
   two_le_registeredScanLogAngleBits pos_registeredScanLogAngleBits
   registeredScanLogCountPrecision_mono registeredScanLogAngleBits_mono
   registeredScanLogAngleBits_rot_budget
   grandRepresentation_pos registeredScanLogCountPrecision_rounding_mul_le
   registeredScanLogCountPrecision_rounding_budget
   logarithmicHostScalePoly logarithmicExecutionPolyEnvelope
   logarithmicHostScalePoly_mono logarithmicExecutionPolyEnvelope_mono
   synth_rollingCost_le_logarithmicHostScalePoly
   logarithmic_four_level_ledger_hierarchy)

end QuantumAlgorithmResearch.CouplingCPCharacterization
