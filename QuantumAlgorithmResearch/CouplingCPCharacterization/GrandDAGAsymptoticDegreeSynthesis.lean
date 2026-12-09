import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGMasterComplexityDominance
import Qatlib.Concepts.QueryComplexity.DegreeMethod.WorkspaceCleanRelease
import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedHermitianSpectrum
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedStage.CertifiedHermitianSpectrum
open Qatlib.Concepts.QueryComplexity.DegreeMethod.WorkspaceCleanRelease
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-!
# Asymptotic Host-Scale Power-Law Bounds & Six-Level Execution Complexity Hierarchy

This module establishes explicit single-parameter power-law bounds in
`U = cardinalityHostScalePoly m B R J k b j` and bivariate degree bounds in
`(M, k + b + j)` where `M = uniformTableDimEnvelope m B R J` across every component of
the synthesized registered-scan execution complexity envelope:

1. **Part 1 — Fundamental Lower Bounds & Component Dominance by `cardinalityHostScalePoly`**
   (`five_le_uniformTableNodeEnvelope`, `six_le_uniformTableDimEnvelope`,
   `nineteen_le_cardinalityHostScalePoly`, `two_le_cardinalityHostScalePoly`,
   `nineteen_mul_hostScale_le_sq`, `hostScale_pow_chain`,
   `params_le_cardinalityHostScalePoly`, `slots_le_cardinalityHostScalePoly`):
   Certifies `6 ≤ M`, `19 ≤ U`, power monotonicity `U ≤ U ^ 2 ≤ U ^ 3 ≤ U ^ 4 ≤ U ^ 5 ≤ U ^ 7`,
   and that every primitive dimension, domain cardinality product, synthesized table node
   count, and tree slot count is bounded above by `U`.
2. **Part 2 — Explicit Power-Law Degree Bounds on Every Stage of `cardinalityExecutionPolyEnvelope`**
   (`cardinalitySlotNodePoly_le_hostScale_sq`, `cardinalityLeafArrayNodePoly_le_hostScale_cube`,
   `cardinalityScannerNodePoly_le_hostScale_sq`, `cardinalityCleanupWidthPoly_le_hostScale_cube`,
   `stageGateBound_le_hostScale_cube`, `cardinalityWordGatePoly_le_hostScale_pow4`,
   `cardinalityDriverBudgetPoly_le_hostScale_pow7`,
   `cardinalityInitialEmitBudgetPoly_le_hostScale_pow7`,
   `cardinalityMaxControllerStepsPoly_le_hostScale_pow5`):
   Bounds every derived table node count, physical wire width (`O(U^3)`), partial-cleanup
   gate count (`O(U^4)`), controller step count (`O(U^5)`), and driver/initial-emit bit
   budgets (`O(U^7)`) by explicit monomials in `U`.
3. **Part 3 — Asymptotic Host-Scale Ledger Envelope, Bivariate Degree Classification &
   Master Six-Level Hierarchy**
   (`asymptoticHostScaleEnvelope`, `asymptoticHostScaleEnvelope_mono`,
   `cardinalityExecutionPolyEnvelope_le_asymptoticHostScale`,
   `bivariateHostScaleBound`, `bivariateExecutionDegreeEnvelope`,
   `cardinalityDescriptorBillPoly_le_quad_dim`, `cardinalityHostScalePoly_le_bivariate`,
   `asymptoticHostScaleEnvelope_le_bivariate`,
   `cardinalityExecutionPolyEnvelope_le_bivariateDegree`,
   `master_six_level_ledger_hierarchy`):
   Unifies the six-level execution complexity hierarchy
   `actual ≤ primitive ≤ universal ≤ cardinalityPoly ≤ asymptoticHostScale ≤ bivariateDegree`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGAsymptoticDegreeSynthesis

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Matrix Turing

open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingCost
open GrandDAGScan GrandObserved
open RegisteredScanMass RegisteredScanCleanupLayout
open RegisteredScanController RegisteredScanFiniteSourcePlan
open RegisteredScanExternalEventStep RegisteredScanExternalTranscript
open RegisteredScanPrimitiveTableBudget GrandDAGTableHostBill
open GrandDAGLookupTableSynthesis GrandDAGTotalHostComplexity
open GrandDAGUniversalHostAndTableSynthesis GrandDAGCardinalityPolynomialSynthesis
open GrandDAGMasterComplexityDominance RegisteredScanPrecisionToComplexity
open RegisteredScan
open RegisteredScanDriverLoopTrace (FirstEvent)
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Fundamental Lower Bounds & Component Dominance by `cardinalityHostScalePoly` -/

theorem seed_mul_slot_le_uniformTableNodeEnvelope (m B R J : ℕ) :
    seedCard R * slotCard J ≤ uniformTableNodeEnvelope m B R J := by
  have h1 : 1 * (seedCard R * slotCard J) ≤ (stateCard m) ^ 2 * (seedCard R * slotCard J) :=
    Nat.mul_le_mul_right (seedCard R * slotCard J) (stateCard_sq_pos m)
  have h2 :
      ((stateCard m) ^ 2 * seedCard R * slotCard J) * 1 ≤
        ((stateCard m) ^ 2 * seedCard R * slotCard J) * (3 * m + 6 * B + 5) :=
    Nat.mul_le_mul_left _ (by omega)
  dsimp only [uniformTableNodeEnvelope]
  linarith

theorem five_le_uniformTableNodeEnvelope (m B R J : ℕ) :
    5 ≤ uniformTableNodeEnvelope m B R J := by
  have hcard : 1 ≤ (stateCard m) ^ 2 * seedCard R * slotCard J :=
    Nat.mul_pos (Nat.mul_pos (stateCard_sq_pos m) (seedCard_pos R)) (slotCard_pos J)
  have hmul :
      1 * 5 ≤ ((stateCard m) ^ 2 * seedCard R * slotCard J) * (3 * m + 6 * B + 5) :=
    Nat.mul_le_mul hcard (by omega)
  dsimp only [uniformTableNodeEnvelope]
  omega

theorem six_le_uniformTableDimEnvelope (m B R J : ℕ) :
    6 ≤ uniformTableDimEnvelope m B R J := by
  have h5 := five_le_uniformTableNodeEnvelope m B R J
  dsimp only [uniformTableDimEnvelope]
  omega

theorem nineteen_le_cardinalityHostScalePoly (m B R J k b j : ℕ) :
    19 ≤ cardinalityHostScalePoly m B R J k b j := by
  dsimp only [cardinalityHostScalePoly, cardinalityDescriptorBillPoly]
  omega

theorem two_le_cardinalityHostScalePoly (m B R J k b j : ℕ) :
    2 ≤ cardinalityHostScalePoly m B R J k b j := by
  have h19 := nineteen_le_cardinalityHostScalePoly m B R J k b j
  omega

theorem nineteen_mul_hostScale_le_sq (m B R J k b j : ℕ) :
    19 * cardinalityHostScalePoly m B R J k b j ≤
      (cardinalityHostScalePoly m B R J k b j) ^ 2 := by
  let U := cardinalityHostScalePoly m B R J k b j
  have h19 : 19 ≤ U := nineteen_le_cardinalityHostScalePoly m B R J k b j
  calc 19 * U ≤ U * U := Nat.mul_le_mul_right U h19
    _ = U ^ 2 := by ring

theorem hostScale_pow_chain {U : ℕ} (hU : 2 ≤ U) :
    U ≤ U ^ 2 ∧ U ^ 2 ≤ U ^ 3 ∧ U ^ 3 ≤ U ^ 4 ∧ U ^ 4 ≤ U ^ 5 ∧ U ^ 5 ≤ U ^ 7 := by
  have h1 : 1 ≤ U := by omega
  refine ⟨?_,
    Nat.pow_le_pow_right h1 (by decide),
    Nat.pow_le_pow_right h1 (by decide),
    Nat.pow_le_pow_right h1 (by decide),
    Nat.pow_le_pow_right h1 (by decide)⟩
  calc U = U ^ 1 := (Nat.pow_one U).symm
    _ ≤ U ^ 2 := Nat.pow_le_pow_right h1 (by decide)

theorem uniformTableNodeEnvelope_le_cardinalityHostScalePoly (m B R J k b j : ℕ) :
    uniformTableNodeEnvelope m B R J ≤ cardinalityHostScalePoly m B R J k b j := by
  have h1 : uniformTableNodeEnvelope m B R J ≤ uniformTableDimEnvelope m B R J := by
    dsimp only [uniformTableDimEnvelope]
    omega
  have h2 : uniformTableDimEnvelope m B R J ≤ cardinalityDescriptorBillPoly m B R J := by
    dsimp only [cardinalityDescriptorBillPoly]
    omega
  have h3 : cardinalityDescriptorBillPoly m B R J ≤ cardinalityHostScalePoly m B R J k b j := by
    dsimp only [cardinalityHostScalePoly]
    omega
  exact h1.trans (h2.trans h3)

theorem params_le_cardinalityHostScalePoly (m B R J k b j : ℕ) :
    let U := cardinalityHostScalePoly m B R J k b j
    m ≤ U ∧ B ≤ U ∧ R ≤ U ∧ J ≤ U ∧ k ≤ U ∧ b ≤ U ∧ j ≤ U ∧
    slotCard J ≤ U ∧
    seedCard R * slotCard J ≤ U ∧
    synthImageNodePoly m R ≤ U ∧
    synthPreimageNodePoly m R J ≤ U ∧
    synthProbNodePoly R B ≤ U ∧
    synthRatioNodePoly m B ≤ U ∧
    cardinalityDescriptorBillPoly m B R J ≤ U := by
  dsimp only
  let U := cardinalityHostScalePoly m B R J k b j
  have hunif : uniformTableNodeEnvelope m B R J ≤ U :=
    uniformTableNodeEnvelope_le_cardinalityHostScalePoly m B R J k b j
  have hslot : slotCard J ≤ seedCard R * slotCard J := by
    calc slotCard J = 1 * slotCard J := (Nat.one_mul _).symm
      _ ≤ seedCard R * slotCard J := Nat.mul_le_mul_right (slotCard J) (seedCard_pos R)
  refine ⟨by dsimp [U, cardinalityHostScalePoly]; omega,
    by dsimp [U, cardinalityHostScalePoly]; omega,
    by dsimp [U, cardinalityHostScalePoly]; omega,
    by dsimp [U, cardinalityHostScalePoly]; omega,
    by dsimp [U, cardinalityHostScalePoly]; omega,
    by dsimp [U, cardinalityHostScalePoly]; omega,
    by dsimp [U, cardinalityHostScalePoly]; omega,
    hslot.trans (by dsimp [U, cardinalityHostScalePoly]; omega),
    by dsimp [U, cardinalityHostScalePoly]; omega,
    (synthImageNodePoly_le_uniform m B R J).trans hunif,
    (synthPreimageNodePoly_le_uniform m B R J).trans hunif,
    (synthProbNodePoly_le_uniform m B R J).trans hunif,
    (synthRatioNodePoly_le_uniform m B R J).trans hunif,
    by dsimp [U, cardinalityHostScalePoly]; omega⟩

theorem slots_le_cardinalityHostScalePoly {m B R J p k b j : ℕ}
    (hcap : R + J = p + 1) :
    p ≤ cardinalityHostScalePoly m B R J k b j ∧
    slots p ≤ cardinalityHostScalePoly m B R J k b j ∧
    p + 1 ≤ cardinalityHostScalePoly m B R J k b j := by
  have hslots : slots p = seedCard R * slotCard J := by
    dsimp only [slots, seedCard, slotCard]
    rw [← hcap, Nat.pow_add]
  refine ⟨by dsimp [cardinalityHostScalePoly]; omega,
    by rw [hslots]; dsimp [cardinalityHostScalePoly]; omega,
    by dsimp [cardinalityHostScalePoly]; omega⟩

/-! ## Part 2: Explicit Power-Law Degree Bounds on Every Stage of `cardinalityExecutionPolyEnvelope` -/

theorem cardinalitySlotNodePoly_le_hostScale_sq (m B R J k b j : ℕ) :
    cardinalitySlotNodePoly m B R J k ≤
      300 * (cardinalityHostScalePoly m B R J k b j) ^ 2 := by
  have h19 := nineteen_le_cardinalityHostScalePoly m B R J k b j
  have hchain := hostScale_pow_chain (two_le_cardinalityHostScalePoly m B R J k b j)
  have hU_sq := hchain.1
  have hp := params_le_cardinalityHostScalePoly m B R J k b j
  have hB := hp.2.1
  have hk := hp.2.2.2.2.1
  have hm := hp.1
  have hprob := hp.2.2.2.2.2.2.2.2.2.2.2.1
  have hpre := hp.2.2.2.2.2.2.2.2.2.2.1
  have hrat := hp.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hB2 : B ^ 2 ≤ (cardinalityHostScalePoly m B R J k b j) ^ 2 :=
    Nat.pow_le_pow_left hB 2
  have hkB2 : (k + 2 * B) ^ 2 ≤ 9 * (cardinalityHostScalePoly m B R J k b j) ^ 2 := by
    calc (k + 2 * B) ^ 2 ≤ (3 * cardinalityHostScalePoly m B R J k b j) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
      _ = 9 * (cardinalityHostScalePoly m B R J k b j) ^ 2 := by ring
  dsimp only [cardinalitySlotNodePoly]
  omega

theorem cardinalityLeafArrayNodePoly_le_hostScale_cube {m B R J p : ℕ}
    (k b j : ℕ) (hcap : R + J = p + 1) :
    cardinalityLeafArrayNodePoly m B R J p k ≤
      301 * (cardinalityHostScalePoly m B R J k b j) ^ 3 := by
  have h19 := nineteen_le_cardinalityHostScalePoly m B R J k b j
  have hchain := hostScale_pow_chain (two_le_cardinalityHostScalePoly m B R J k b j)
  have hU_cube := hchain.1.trans hchain.2.1
  have hsl :=
    (slots_le_cardinalityHostScalePoly (m := m) (B := B) (k := k) (b := b) (j := j) hcap).2.1
  have hslot := cardinalitySlotNodePoly_le_hostScale_sq m B R J k b j
  have hmul :
      slots p * cardinalitySlotNodePoly m B R J k ≤
        300 * (cardinalityHostScalePoly m B R J k b j) ^ 3 := by
    calc slots p * cardinalitySlotNodePoly m B R J k
        ≤ cardinalityHostScalePoly m B R J k b j *
            (300 * (cardinalityHostScalePoly m B R J k b j) ^ 2) :=
          Nat.mul_le_mul hsl hslot
      _ = 300 * (cardinalityHostScalePoly m B R J k b j) ^ 3 := by ring
  dsimp only [cardinalityLeafArrayNodePoly]
  omega

theorem cardinalityScannerNodePoly_le_hostScale_sq (m B R J k b j : ℕ) :
    cardinalityScannerNodePoly m R J ≤
      12 * (cardinalityHostScalePoly m B R J k b j) ^ 2 := by
  have h19 := nineteen_le_cardinalityHostScalePoly m B R J k b j
  have hchain := hostScale_pow_chain (two_le_cardinalityHostScalePoly m B R J k b j)
  have hU_sq := hchain.1
  have hp := params_le_cardinalityHostScalePoly m B R J k b j
  have hm := hp.1
  have hJ := hp.2.2.2.1
  have hslJ := hp.2.2.2.2.2.2.2.1
  have himg := hp.2.2.2.2.2.2.2.2.2.1
  have hpre := hp.2.2.2.2.2.2.2.2.2.2.1
  have hmul :
      slotCard J * (synthPreimageNodePoly m R J + 3 * m + 4 + 3 * J) ≤
        8 * (cardinalityHostScalePoly m B R J k b j) ^ 2 := by
    calc slotCard J * (synthPreimageNodePoly m R J + 3 * m + 4 + 3 * J)
        ≤ cardinalityHostScalePoly m B R J k b j *
            (8 * cardinalityHostScalePoly m B R J k b j) :=
          Nat.mul_le_mul hslJ (by omega)
      _ = 8 * (cardinalityHostScalePoly m B R J k b j) ^ 2 := by ring
  dsimp only [cardinalityScannerNodePoly]
  omega

theorem massWidth_le_three_hostScale {m B R J p k b j : ℕ}
    (hcap : R + J = p + 1) :
    massWidth (k + 1) p ≤ 3 * cardinalityHostScalePoly m B R J k b j := by
  have h19 := nineteen_le_cardinalityHostScalePoly m B R J k b j
  have hk := (params_le_cardinalityHostScalePoly m B R J k b j).2.2.2.2.1
  have hp1 :=
    (slots_le_cardinalityHostScalePoly (m := m) (B := B) (k := k) (b := b) (j := j) hcap).2.2
  dsimp only [massWidth]
  omega

theorem bankWidth_le_three_hostScale_sq {m B R J p k b j : ℕ}
    (hcap : R + J = p + 1) :
    bankWidth (k + 1) p ≤ 3 * (cardinalityHostScalePoly m B R J k b j) ^ 2 := by
  have h19 := nineteen_le_cardinalityHostScalePoly m B R J k b j
  have hU_sq := (hostScale_pow_chain (two_le_cardinalityHostScalePoly m B R J k b j)).1
  have hk := (params_le_cardinalityHostScalePoly m B R J k b j).2.2.2.2.1
  have hsl := slots_le_cardinalityHostScalePoly (m := m) (B := B) (k := k) (b := b) (j := j) hcap
  have hp := hsl.1
  have hmul :
      slots p * (k + 1) ≤ 2 * (cardinalityHostScalePoly m B R J k b j) ^ 2 := by
    calc slots p * (k + 1)
        ≤ cardinalityHostScalePoly m B R J k b j *
            (2 * cardinalityHostScalePoly m B R J k b j) :=
          Nat.mul_le_mul hsl.2.1 (by omega)
      _ = 2 * (cardinalityHostScalePoly m B R J k b j) ^ 2 := by ring
  dsimp only [bankWidth]
  omega

theorem chooser_nodeCount_le_hostScale_sq {m B R J p k b j : ℕ}
    (hcap : R + J = p + 1) :
    RegisteredScanChooser.nodeCount (k + 1) p ≤
      100 * (cardinalityHostScalePoly m B R J k b j) ^ 2 := by
  have h19 := nineteen_le_cardinalityHostScalePoly m B R J k b j
  have hU_sq := (hostScale_pow_chain (two_le_cardinalityHostScalePoly m B R J k b j)).1
  have hw := massWidth_le_three_hostScale (m := m) (B := B) (k := k) (b := b) (j := j) hcap
  have hsl := slots_le_cardinalityHostScalePoly (m := m) (B := B) (k := k) (b := b) (j := j) hcap
  have hp1 := hsl.2.2
  have hmul :
      slots p * (16 * massWidth (k + 1) p + 3 * (p + 1)) ≤
        51 * (cardinalityHostScalePoly m B R J k b j) ^ 2 := by
    calc slots p * (16 * massWidth (k + 1) p + 3 * (p + 1))
        ≤ cardinalityHostScalePoly m B R J k b j *
            (51 * cardinalityHostScalePoly m B R J k b j) :=
          Nat.mul_le_mul hsl.2.1 (by omega)
      _ = 51 * (cardinalityHostScalePoly m B R J k b j) ^ 2 := by ring
  dsimp only [RegisteredScanChooser.nodeCount]
  omega

theorem arith_cubic_term_le_hostScale_cube {m B R J p k b j : ℕ}
    (hcap : R + J = p + 1) :
    256 * b * (massWidth (k + 1) p + b + 3) ^ 2 ≤
      4096 * (cardinalityHostScalePoly m B R J k b j) ^ 3 := by
  have h19 := nineteen_le_cardinalityHostScalePoly m B R J k b j
  have hp := params_le_cardinalityHostScalePoly m B R J k b j
  have hk := hp.2.2.2.2.1
  have hb := hp.2.2.2.2.2.1
  have hp1 :=
    (slots_le_cardinalityHostScalePoly (m := m) (B := B) (k := k) (b := b) (j := j) hcap).2.2
  have hwb : massWidth (k + 1) p + b + 3 ≤ 4 * cardinalityHostScalePoly m B R J k b j := by
    dsimp only [massWidth]
    omega
  have hsq :
      (massWidth (k + 1) p + b + 3) ^ 2 ≤
        16 * (cardinalityHostScalePoly m B R J k b j) ^ 2 := by
    calc (massWidth (k + 1) p + b + 3) ^ 2
        ≤ (4 * cardinalityHostScalePoly m B R J k b j) ^ 2 := Nat.pow_le_pow_left hwb 2
      _ = 16 * (cardinalityHostScalePoly m B R J k b j) ^ 2 := by ring
  calc 256 * b * (massWidth (k + 1) p + b + 3) ^ 2
      ≤ (256 * cardinalityHostScalePoly m B R J k b j) *
          (16 * (cardinalityHostScalePoly m B R J k b j) ^ 2) :=
        Nat.mul_le_mul (by omega) hsq
    _ = 4096 * (cardinalityHostScalePoly m B R J k b j) ^ 3 := by ring

theorem cardinalityCleanupWidthPoly_le_hostScale_cube {m B R J p : ℕ}
    (k b j : ℕ) (hcap : R + J = p + 1) :
    cardinalityCleanupWidthPoly m B R J p k b ≤
      11000 * (cardinalityHostScalePoly m B R J k b j) ^ 3 := by
  have h19 := nineteen_le_cardinalityHostScalePoly m B R J k b j
  have hchain := hostScale_pow_chain (two_le_cardinalityHostScalePoly m B R J k b j)
  have hU_sq := hchain.1
  have hsq_cube := hchain.2.1
  have hp := params_le_cardinalityHostScalePoly m B R J k b j
  have hm := hp.1
  have hb := hp.2.2.2.2.2.1
  have hpre := hp.2.2.2.2.2.2.2.2.2.2.1
  have hw := massWidth_le_three_hostScale (m := m) (B := B) (k := k) (b := b) (j := j) hcap
  have hbw := bankWidth_le_three_hostScale_sq (m := m) (B := B) (k := k) (b := b) (j := j) hcap
  have hnc := chooser_nodeCount_le_hostScale_sq (m := m) (B := B) (k := k) (b := b) (j := j) hcap
  have harith := arith_cubic_term_le_hostScale_cube (m := m) (B := B) (k := k) (b := b) (j := j) hcap
  have hleaf := cardinalityLeafArrayNodePoly_le_hostScale_cube (m := m) (B := B) k b j hcap
  have hscan := cardinalityScannerNodePoly_le_hostScale_sq m B R J k b j
  dsimp only [cardinalityCleanupWidthPoly]
  omega

theorem stageGateBound_le_hostScale_cube {m B R J p : ℕ}
    (k b j : ℕ) (hcap : R + J = p + 1) :
    RegisteredScanDepth.stageGateBound (k + 1) p b ≤
      600000 * (cardinalityHostScalePoly m B R J k b j) ^ 3 := by
  have h19 := nineteen_le_cardinalityHostScalePoly m B R J k b j
  have hchain := hostScale_pow_chain (two_le_cardinalityHostScalePoly m B R J k b j)
  have hU_sq := hchain.1
  have hsq_cube := hchain.2.1
  have hb := (params_le_cardinalityHostScalePoly m B R J k b j).2.2.2.2.2.1
  have hw := massWidth_le_three_hostScale (m := m) (B := B) (k := k) (b := b) (j := j) hcap
  have hnc := chooser_nodeCount_le_hostScale_sq (m := m) (B := B) (k := k) (b := b) (j := j) hcap
  have harith := arith_cubic_term_le_hostScale_cube (m := m) (B := B) (k := k) (b := b) (j := j) hcap
  dsimp only [RegisteredScanDepth.stageGateBound]
  omega

theorem cardinalityWordGatePoly_le_hostScale_pow4 {m B R J p : ℕ}
    (k b j : ℕ) (hcap : R + J = p + 1) :
    cardinalityWordGatePoly m B R J p k b ≤
      1300000 * (cardinalityHostScalePoly m B R J k b j) ^ 4 := by
  have h19 := nineteen_le_cardinalityHostScalePoly m B R J k b j
  have hchain := hostScale_pow_chain (two_le_cardinalityHostScalePoly m B R J k b j)
  have hU_sq := hchain.1
  have hsq_cube := hchain.2.1
  have hcube_4 := hchain.2.2.1
  have hp := params_le_cardinalityHostScalePoly m B R J k b j
  have hm := hp.1
  have hJ := hp.2.2.2.1
  have hk := hp.2.2.2.2.1
  have hpre := hp.2.2.2.2.2.2.2.2.2.2.1
  have hsl := slots_le_cardinalityHostScalePoly (m := m) (B := B) (k := k) (b := b) (j := j) hcap
  have hp_le := hsl.1
  have hleaf := cardinalityLeafArrayNodePoly_le_hostScale_cube (m := m) (B := B) k b j hcap
  have hscan := cardinalityScannerNodePoly_le_hostScale_sq m B R J k b j
  have hstg := stageGateBound_le_hostScale_cube (m := m) (B := B) k b j hcap
  have hslk : slots p * (k + 1) ≤ 2 * (cardinalityHostScalePoly m B R J k b j) ^ 2 := by
    calc slots p * (k + 1)
        ≤ cardinalityHostScalePoly m B R J k b j *
            (2 * cardinalityHostScalePoly m B R J k b j) :=
          Nat.mul_le_mul hsl.2.1 (by omega)
      _ = 2 * (cardinalityHostScalePoly m B R J k b j) ^ 2 := by ring
  have hstg_mul :
      (p + 1) * RegisteredScanDepth.stageGateBound (k + 1) p b ≤
        600000 * (cardinalityHostScalePoly m B R J k b j) ^ 4 := by
    calc (p + 1) * RegisteredScanDepth.stageGateBound (k + 1) p b
        ≤ cardinalityHostScalePoly m B R J k b j *
            (600000 * (cardinalityHostScalePoly m B R J k b j) ^ 3) :=
          Nat.mul_le_mul hsl.2.2 hstg
      _ = 600000 * (cardinalityHostScalePoly m B R J k b j) ^ 4 := by ring
  dsimp only [cardinalityWordGatePoly]
  omega

theorem cardinalityDriverBudgetPoly_le_hostScale_pow7 {m B R J p : ℕ}
    (k b j : ℕ) (hcap : R + J = p + 1) :
    cardinalityDriverBudgetPoly m B R J p k b j ≤
      60000000000 * (cardinalityHostScalePoly m B R J k b j) ^ 7 := by
  have h19 := nineteen_le_cardinalityHostScalePoly m B R J k b j
  have hchain := hostScale_pow_chain (two_le_cardinalityHostScalePoly m B R J k b j)
  have hU_cube := hchain.1.trans hchain.2.1
  have hcube_4 := hchain.2.2.1
  have h4_7 := hchain.2.2.2.1.trans hchain.2.2.2.2
  have hp := params_le_cardinalityHostScalePoly m B R J k b j
  have hm := hp.1
  have hR := hp.2.2.1
  have hj := hp.2.2.2.2.2.2.1
  have hL := cardinalityCleanupWidthPoly_le_hostScale_cube (m := m) (B := B) k b j hcap
  have hG := cardinalityWordGatePoly_le_hostScale_pow4 (m := m) (B := B) k b j hcap
  have hmul1 :
      (cardinalityWordGatePoly m B R J p k b + 3 * m) *
        (7 + 2 * (2 * cardinalityCleanupWidthPoly m B R J p k b + 1)) ≤
        57211832027 * (cardinalityHostScalePoly m B R J k b j) ^ 7 := by
    calc (cardinalityWordGatePoly m B R J p k b + 3 * m) *
          (7 + 2 * (2 * cardinalityCleanupWidthPoly m B R J p k b + 1))
        ≤ (1300003 * (cardinalityHostScalePoly m B R J k b j) ^ 4) *
            (44009 * (cardinalityHostScalePoly m B R J k b j) ^ 3) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 57211832027 * (cardinalityHostScalePoly m B R J k b j) ^ 7 := by ring
  have hmul2 :
      R * (1 + (2 * cardinalityCleanupWidthPoly m B R J p k b + 1)) ≤
        22002 * (cardinalityHostScalePoly m B R J k b j) ^ 4 := by
    calc R * (1 + (2 * cardinalityCleanupWidthPoly m B R J p k b + 1))
        ≤ cardinalityHostScalePoly m B R J k b j *
            (22002 * (cardinalityHostScalePoly m B R J k b j) ^ 3) :=
          Nat.mul_le_mul hR (by omega)
      _ = 22002 * (cardinalityHostScalePoly m B R J k b j) ^ 4 := by ring
  dsimp only [cardinalityDriverBudgetPoly]
  omega

theorem cardinalityInitialEmitBudgetPoly_le_hostScale_pow7 {m B R J p : ℕ}
    (k b j : ℕ) (hcap : R + J = p + 1) :
    cardinalityInitialEmitBudgetPoly m B R J p k b j ≤
      181000000000 * (cardinalityHostScalePoly m B R J k b j) ^ 7 := by
  have h19 := nineteen_le_cardinalityHostScalePoly m B R J k b j
  have hchain := hostScale_pow_chain (two_le_cardinalityHostScalePoly m B R J k b j)
  have hU_4 := hchain.1.trans (hchain.2.1.trans hchain.2.2.1)
  have h4_7 := hchain.2.2.2.1.trans hchain.2.2.2.2
  have hp := params_le_cardinalityHostScalePoly m B R J k b j
  have hm := hp.1
  have hR := hp.2.2.1
  have hD := cardinalityDriverBudgetPoly_le_hostScale_pow7 (m := m) (B := B) k b j hcap
  have hG := cardinalityWordGatePoly_le_hostScale_pow4 (m := m) (B := B) k b j hcap
  dsimp only [cardinalityInitialEmitBudgetPoly]
  omega

theorem cardinalityMaxControllerStepsPoly_le_hostScale_pow5 {m B R J p : ℕ}
    (k b j : ℕ) (hcap : R + J = p + 1) :
    cardinalityMaxControllerStepsPoly m B R J p k b j ≤
      1300010 * (cardinalityHostScalePoly m B R J k b j) ^ 5 := by
  have h19 := nineteen_le_cardinalityHostScalePoly m B R J k b j
  have hchain := hostScale_pow_chain (two_le_cardinalityHostScalePoly m B R J k b j)
  have hU_4 := hchain.1.trans (hchain.2.1.trans hchain.2.2.1)
  have h4_5 := hchain.2.2.2.1
  have hp := params_le_cardinalityHostScalePoly m B R J k b j
  have hm := hp.1
  have hR := hp.2.2.1
  have hj := hp.2.2.2.2.2.2.1
  have hG := cardinalityWordGatePoly_le_hostScale_pow4 (m := m) (B := B) k b j hcap
  have hmul :
      j * (cardinalityWordGatePoly m B R J p k b + 3 * m + 4 * R + 4) ≤
        1300008 * (cardinalityHostScalePoly m B R J k b j) ^ 5 := by
    calc j * (cardinalityWordGatePoly m B R J p k b + 3 * m + 4 * R + 4)
        ≤ cardinalityHostScalePoly m B R J k b j *
            (1300008 * (cardinalityHostScalePoly m B R J k b j) ^ 4) :=
          Nat.mul_le_mul hj (by omega)
      _ = 1300008 * (cardinalityHostScalePoly m B R J k b j) ^ 5 := by ring
  dsimp only [cardinalityMaxControllerStepsPoly]
  omega

/-! ## Part 3: Asymptotic Host-Scale Ledger Envelope & Bivariate Degree Classification -/

/-- Closed-form 12-component `TotalExecutionLedger` envelope expressed as pure monomials in
a host-scale parameter `U`, universal TM0 constants `(C_init, C_loop)`, and repeat horizon `j`. -/
def asymptoticHostScaleEnvelope (U C_init C_loop j : ℕ) : TotalExecutionLedger :=
  let B_emit := 181000000000 * U ^ 7
  let B_loop := 60000000000 * U ^ 7
  let S_ctrl := 1300010 * U ^ 5
  { descriptorBits := U
    hostScale := U
    layoutWidth := 11000 * U ^ 3
    wordGates := 1300000 * U ^ 4
    initialEmitBudgetBits := B_emit
    driverLoopBudgetBits := B_loop
    initialEmitTM0Steps := C_init * S_ctrl * B_emit ^ 12
    transcriptControllerSteps := S_ctrl
    transcriptTM0Steps := C_loop * S_ctrl * B_loop ^ 3
    quantumQueries := 0
    quantumGates := j * (1300004 * U ^ 4)
    quantumMeasurements := j * U }

theorem asymptoticHostScaleEnvelope_mono
    {U₁ U₂ C_init₁ C_init₂ C_loop₁ C_loop₂ j₁ j₂ : ℕ}
    (hU : U₁ ≤ U₂) (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂) (hj : j₁ ≤ j₂) :
    (asymptoticHostScaleEnvelope U₁ C_init₁ C_loop₁ j₁).Le
      (asymptoticHostScaleEnvelope U₂ C_init₂ C_loop₂ j₂) := by
  have hU3 := Nat.pow_le_pow_left hU 3
  have hU4 := Nat.pow_le_pow_left hU 4
  have hU5 := Nat.pow_le_pow_left hU 5
  have hU7 := Nat.pow_le_pow_left hU 7
  have hE : 181000000000 * U₁ ^ 7 ≤ 181000000000 * U₂ ^ 7 :=
    Nat.mul_le_mul_left 181000000000 hU7
  have hD : 60000000000 * U₁ ^ 7 ≤ 60000000000 * U₂ ^ 7 :=
    Nat.mul_le_mul_left 60000000000 hU7
  have hS : 1300010 * U₁ ^ 5 ≤ 1300010 * U₂ ^ 5 :=
    Nat.mul_le_mul_left 1300010 hU5
  refine ⟨hU, hU,
    Nat.mul_le_mul_left 11000 hU3,
    Nat.mul_le_mul_left 1300000 hU4,
    hE, hD,
    Nat.mul_le_mul (Nat.mul_le_mul hCi hS) (Nat.pow_le_pow_left hE 12),
    hS,
    Nat.mul_le_mul (Nat.mul_le_mul hCl hS) (Nat.pow_le_pow_left hD 3),
    le_rfl,
    Nat.mul_le_mul hj (Nat.mul_le_mul_left 1300004 hU4),
    Nat.mul_le_mul hj hU⟩

theorem cardinalityExecutionPolyEnvelope_le_asymptoticHostScale
    {m B R J p : ℕ} (C_init C_loop k b j : ℕ) (hcap : R + J = p + 1) :
    (cardinalityExecutionPolyEnvelope m B R J C_init C_loop p k b j).Le
      (asymptoticHostScaleEnvelope (cardinalityHostScalePoly m B R J k b j) C_init C_loop j) := by
  have hchain := hostScale_pow_chain (two_le_cardinalityHostScalePoly m B R J k b j)
  have hU_4 := hchain.1.trans (hchain.2.1.trans hchain.2.2.1)
  have hp := params_le_cardinalityHostScalePoly m B R J k b j
  have hm := hp.1
  have hR := hp.2.2.1
  have hd := hp.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hL := cardinalityCleanupWidthPoly_le_hostScale_cube (m := m) (B := B) k b j hcap
  have hG := cardinalityWordGatePoly_le_hostScale_pow4 (m := m) (B := B) k b j hcap
  have hE := cardinalityInitialEmitBudgetPoly_le_hostScale_pow7 (m := m) (B := B) k b j hcap
  have hD := cardinalityDriverBudgetPoly_le_hostScale_pow7 (m := m) (B := B) k b j hcap
  have hS := cardinalityMaxControllerStepsPoly_le_hostScale_pow5 (m := m) (B := B) k b j hcap
  refine ⟨hd, le_rfl, hL, hG, hE, hD,
    Nat.mul_le_mul (Nat.mul_le_mul_left C_init hS) (Nat.pow_le_pow_left hE 12),
    hS,
    Nat.mul_le_mul (Nat.mul_le_mul_left C_loop hS) (Nat.pow_le_pow_left hD 3),
    le_rfl,
    Nat.mul_le_mul_left j (by omega),
    Nat.mul_le_mul_left j hR⟩

/-- Bivariate quadratic-plus-linear upper bound on `cardinalityHostScalePoly` in terms of
`M = uniformTableDimEnvelope m B R J` and `(k, b, j)`. -/
def bivariateHostScaleBound (m B R J k b j : ℕ) : ℕ :=
  62 * (uniformTableDimEnvelope m B R J) ^ 2 + k + b + 2 * j

/-- Closed-form bivariate execution degree envelope obtained by evaluating
`asymptoticHostScaleEnvelope` at `bivariateHostScaleBound m B R J k b j`. -/
def bivariateExecutionDegreeEnvelope (m B R J C_init C_loop k b j : ℕ) : TotalExecutionLedger :=
  asymptoticHostScaleEnvelope (bivariateHostScaleBound m B R J k b j) C_init C_loop j

theorem cardinalityDescriptorBillPoly_le_quad_dim (m B R J : ℕ) :
    cardinalityDescriptorBillPoly m B R J ≤
      61 * (uniformTableDimEnvelope m B R J) ^ 2 := by
  have h6 := six_le_uniformTableDimEnvelope m B R J
  have h6M : 6 * uniformTableDimEnvelope m B R J ≤ (uniformTableDimEnvelope m B R J) ^ 2 := by
    calc 6 * uniformTableDimEnvelope m B R J
        ≤ uniformTableDimEnvelope m B R J * uniformTableDimEnvelope m B R J :=
          Nat.mul_le_mul_right (uniformTableDimEnvelope m B R J) h6
      _ = (uniformTableDimEnvelope m B R J) ^ 2 := by ring
  have h36 : 36 ≤ (uniformTableDimEnvelope m B R J) ^ 2 := by
    calc 36 = 6 ^ 2 := by norm_num
      _ ≤ (uniformTableDimEnvelope m B R J) ^ 2 := Nat.pow_le_pow_left h6 2
  dsimp only [cardinalityDescriptorBillPoly]
  omega

theorem cardinalityHostScalePoly_le_bivariate (m B R J k b j : ℕ) :
    cardinalityHostScalePoly m B R J k b j ≤
      bivariateHostScaleBound m B R J k b j := by
  have h6 := six_le_uniformTableDimEnvelope m B R J
  have h6M : 6 * uniformTableDimEnvelope m B R J ≤ (uniformTableDimEnvelope m B R J) ^ 2 := by
    calc 6 * uniformTableDimEnvelope m B R J
        ≤ uniformTableDimEnvelope m B R J * uniformTableDimEnvelope m B R J :=
          Nat.mul_le_mul_right (uniformTableDimEnvelope m B R J) h6
      _ = (uniformTableDimEnvelope m B R J) ^ 2 := by ring
  have hd := cardinalityDescriptorBillPoly_le_quad_dim m B R J
  have hcap := seed_mul_slot_le_uniformTableNodeEnvelope m B R J
  have hrem :
      3 + m + R + J + B + seedCard R * slotCard J ≤
        uniformTableDimEnvelope m B R J + 2 := by
    dsimp only [uniformTableDimEnvelope]
    omega
  dsimp only [cardinalityHostScalePoly, bivariateHostScaleBound]
  omega

theorem asymptoticHostScaleEnvelope_le_bivariate
    (m B R J C_init C_loop k b j : ℕ) :
    (asymptoticHostScaleEnvelope (cardinalityHostScalePoly m B R J k b j) C_init C_loop j).Le
      (bivariateExecutionDegreeEnvelope m B R J C_init C_loop k b j) :=
  asymptoticHostScaleEnvelope_mono
    (cardinalityHostScalePoly_le_bivariate m B R J k b j) le_rfl le_rfl le_rfl

theorem cardinalityExecutionPolyEnvelope_le_bivariateDegree
    {m B R J p : ℕ} (C_init C_loop k b j : ℕ) (hcap : R + J = p + 1) :
    (cardinalityExecutionPolyEnvelope m B R J C_init C_loop p k b j).Le
      (bivariateExecutionDegreeEnvelope m B R J C_init C_loop k b j) :=
  (cardinalityExecutionPolyEnvelope_le_asymptoticHostScale C_init C_loop k b j hcap).trans
    (asymptoticHostScaleEnvelope_le_bivariate m B R J C_init C_loop k b j)

theorem TotalExecutionLedger.Le.trans5 {L₁ L₂ L₃ L₄ L₅ L₆ : TotalExecutionLedger}
    (h₁₂ : L₁.Le L₂) (h₂₃ : L₂.Le L₃) (h₃₄ : L₃.Le L₄)
    (h₄₅ : L₄.Le L₅) (h₅₆ : L₅.Le L₆) :
    L₁.Le L₆ :=
  (TotalExecutionLedger.Le.trans4 h₁₂ h₂₃ h₃₄ h₄₅).trans h₅₆

/-- Master Six-Level Execution Ledger Hierarchy Theorem:
For any finite classical coupling source `(G, lookup, D)` and any run `(FirstEvent,
ExternalTranscript, tr)` of the synthesized table-lowered program, certifies the complete
six-level execution complexity hierarchy:
`actual ≤ primitive ≤ universal ≤ cardinalityPoly ≤ asymptoticHostScale ≤ bivariateDegree`. -/
theorem master_six_level_ledger_hierarchy {n κ m B R J p : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (C_init C_loop j : ℕ)
    {k₀ totalSteps : ℕ} {ev₀ evFinal st₀ stFinal}
    {fbs : List (Option (Fin 2))} {ψ tr}
    (h₀ : FirstEvent
      (partialCleanupWordFromTables κ
        (synthImageTable G m R) (synthImageBlock G m R)
        (synthPreimageTable m R J lookup) (synthPreimageBlock m R J lookup)
        (synthProbTable D R B) (synthProbBlock D R B)
        (synthRatioTable D m B) (synthRatioBlock D m B)
        k hB hcap b hb
        (matches_synthImageTable G m R)
        (matches_synthPreimageTable m R J lookup)
        (matches_synthProbTable D R B)
        (matches_synthRatioTable D m B))
      (GrandObserved.seedWires
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock m R J lookup) (synthProbBlock D R B)
            (synthRatioBlock D m B) k hB hcap)
          b hb hcap (synthPreimageBlock m R J lookup).nodes
          (GrandDAGScan.block (synthImageBlock G m R) (synthPreimageBlock m R J lookup)).nodes))
      (GrandReturned.swapWord
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock m R J lookup) (synthProbBlock D R B)
            (synthRatioBlock D m B) k hB hcap)
          b hb hcap (synthPreimageBlock m R J lookup).nodes
          (GrandDAGScan.block (synthImageBlock G m R) (synthPreimageBlock m R J lookup)).nodes))
      [.repeat j] k₀ ev₀ st₀)
    (htr : ExternalTranscript
      (partialCleanupWordFromTables κ
        (synthImageTable G m R) (synthImageBlock G m R)
        (synthPreimageTable m R J lookup) (synthPreimageBlock m R J lookup)
        (synthProbTable D R B) (synthProbBlock D R B)
        (synthRatioTable D m B) (synthRatioBlock D m B)
        k hB hcap b hb
        (matches_synthImageTable G m R)
        (matches_synthPreimageTable m R J lookup)
        (matches_synthProbTable D R B)
        (matches_synthRatioTable D m B))
      (GrandObserved.seedWires
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock m R J lookup) (synthProbBlock D R B)
            (synthRatioBlock D m B) k hB hcap)
          b hb hcap (synthPreimageBlock m R J lookup).nodes
          (GrandDAGScan.block (synthImageBlock G m R) (synthPreimageBlock m R J lookup)).nodes))
      (GrandReturned.swapWord
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock m R J lookup) (synthProbBlock D R B)
            (synthRatioBlock D m B) k hB hcap)
          b hb hcap (synthPreimageBlock m R J lookup).nodes
          (GrandDAGScan.block (synthImageBlock G m R) (synthPreimageBlock m R J lookup)).nodes))
      ev₀ st₀ fbs totalSteps evFinal stFinal)
    (htrace : tr ∈ observedTraces 1
      (repeatedProgramFromTables κ
        (synthImageTable G m R) (synthImageBlock G m R)
        (synthPreimageTable m R J lookup) (synthPreimageBlock m R J lookup)
        (synthProbTable D R B) (synthProbBlock D R B)
        (synthRatioTable D m B) (synthRatioBlock D m B)
        k hB hcap b hb
        (matches_synthImageTable G m R)
        (matches_synthPreimageTable m R J lookup)
        (matches_synthProbTable D R B)
        (matches_synthRatioTable D m B) j) ψ) :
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
    let poly := cardinalityExecutionPolyEnvelope m B R J C_init C_loop p k b j
    let asymp := asymptoticHostScaleEnvelope (cardinalityHostScalePoly m B R J k b j) C_init C_loop j
    let bivar := bivariateExecutionDegreeEnvelope m B R J C_init C_loop k b j
    actual.Le prim ∧
    prim.Le univ ∧
    univ.Le poly ∧
    poly.Le asymp ∧
    asymp.Le bivar ∧
    actual.Le poly ∧
    actual.Le asymp ∧
    actual.Le bivar := by
  dsimp only
  have h4 := master_four_level_ledger_hierarchy G lookup D k hB hcap b hb C_init C_loop j
    h₀ htr htrace
  dsimp only at h4
  have h45 := cardinalityExecutionPolyEnvelope_le_asymptoticHostScale
    (m := m) (B := B) C_init C_loop k b j hcap
  have h56 := asymptoticHostScaleEnvelope_le_bivariate m B R J C_init C_loop k b j
  exact ⟨h4.1, h4.2.1, h4.2.2.1, h45, h56, h4.2.2.2.2,
    h4.2.2.2.2.trans h45,
    TotalExecutionLedger.Le.trans5 h4.1 h4.2.1 h4.2.2.1 h45 h56⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGAsymptoticDegreeSynthesis

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

export GrandDAGAsymptoticDegreeSynthesis
  (seed_mul_slot_le_uniformTableNodeEnvelope
   five_le_uniformTableNodeEnvelope six_le_uniformTableDimEnvelope
   nineteen_le_cardinalityHostScalePoly two_le_cardinalityHostScalePoly
   nineteen_mul_hostScale_le_sq hostScale_pow_chain
   uniformTableNodeEnvelope_le_cardinalityHostScalePoly
   params_le_cardinalityHostScalePoly slots_le_cardinalityHostScalePoly
   cardinalitySlotNodePoly_le_hostScale_sq
   cardinalityLeafArrayNodePoly_le_hostScale_cube
   cardinalityScannerNodePoly_le_hostScale_sq
   massWidth_le_three_hostScale bankWidth_le_three_hostScale_sq
   chooser_nodeCount_le_hostScale_sq arith_cubic_term_le_hostScale_cube
   cardinalityCleanupWidthPoly_le_hostScale_cube
   stageGateBound_le_hostScale_cube
   cardinalityWordGatePoly_le_hostScale_pow4
   cardinalityDriverBudgetPoly_le_hostScale_pow7
   cardinalityInitialEmitBudgetPoly_le_hostScale_pow7
   cardinalityMaxControllerStepsPoly_le_hostScale_pow5
   asymptoticHostScaleEnvelope asymptoticHostScaleEnvelope_mono
   cardinalityExecutionPolyEnvelope_le_asymptoticHostScale
   bivariateHostScaleBound bivariateExecutionDegreeEnvelope
   cardinalityDescriptorBillPoly_le_quad_dim
   cardinalityHostScalePoly_le_bivariate
   asymptoticHostScaleEnvelope_le_bivariate
   cardinalityExecutionPolyEnvelope_le_bivariateDegree
   master_six_level_ledger_hierarchy)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace TotalExecutionLedger.Le
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGAsymptoticDegreeSynthesis.TotalExecutionLedger.Le
  (trans5)
end TotalExecutionLedger.Le

export GrandDAGAsymptoticDegreeSynthesis
  (seed_mul_slot_le_uniformTableNodeEnvelope
   five_le_uniformTableNodeEnvelope six_le_uniformTableDimEnvelope
   nineteen_le_cardinalityHostScalePoly two_le_cardinalityHostScalePoly
   nineteen_mul_hostScale_le_sq hostScale_pow_chain
   uniformTableNodeEnvelope_le_cardinalityHostScalePoly
   params_le_cardinalityHostScalePoly slots_le_cardinalityHostScalePoly
   cardinalitySlotNodePoly_le_hostScale_sq
   cardinalityLeafArrayNodePoly_le_hostScale_cube
   cardinalityScannerNodePoly_le_hostScale_sq
   massWidth_le_three_hostScale bankWidth_le_three_hostScale_sq
   chooser_nodeCount_le_hostScale_sq arith_cubic_term_le_hostScale_cube
   cardinalityCleanupWidthPoly_le_hostScale_cube
   stageGateBound_le_hostScale_cube
   cardinalityWordGatePoly_le_hostScale_pow4
   cardinalityDriverBudgetPoly_le_hostScale_pow7
   cardinalityInitialEmitBudgetPoly_le_hostScale_pow7
   cardinalityMaxControllerStepsPoly_le_hostScale_pow5
   asymptoticHostScaleEnvelope asymptoticHostScaleEnvelope_mono
   cardinalityExecutionPolyEnvelope_le_asymptoticHostScale
   bivariateHostScaleBound bivariateExecutionDegreeEnvelope
   cardinalityDescriptorBillPoly_le_quad_dim
   cardinalityHostScalePoly_le_bivariate
   asymptoticHostScaleEnvelope_le_bivariate
   cardinalityExecutionPolyEnvelope_le_bivariateDegree
   master_six_level_ledger_hierarchy)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

namespace TotalExecutionLedger.Le
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGAsymptoticDegreeSynthesis.TotalExecutionLedger.Le
  (trans5)
end TotalExecutionLedger.Le

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGAsymptoticDegreeSynthesis
  (seed_mul_slot_le_uniformTableNodeEnvelope
   five_le_uniformTableNodeEnvelope six_le_uniformTableDimEnvelope
   nineteen_le_cardinalityHostScalePoly two_le_cardinalityHostScalePoly
   nineteen_mul_hostScale_le_sq hostScale_pow_chain
   uniformTableNodeEnvelope_le_cardinalityHostScalePoly
   params_le_cardinalityHostScalePoly slots_le_cardinalityHostScalePoly
   cardinalitySlotNodePoly_le_hostScale_sq
   cardinalityLeafArrayNodePoly_le_hostScale_cube
   cardinalityScannerNodePoly_le_hostScale_sq
   massWidth_le_three_hostScale bankWidth_le_three_hostScale_sq
   chooser_nodeCount_le_hostScale_sq arith_cubic_term_le_hostScale_cube
   cardinalityCleanupWidthPoly_le_hostScale_cube
   stageGateBound_le_hostScale_cube
   cardinalityWordGatePoly_le_hostScale_pow4
   cardinalityDriverBudgetPoly_le_hostScale_pow7
   cardinalityInitialEmitBudgetPoly_le_hostScale_pow7
   cardinalityMaxControllerStepsPoly_le_hostScale_pow5
   asymptoticHostScaleEnvelope asymptoticHostScaleEnvelope_mono
   cardinalityExecutionPolyEnvelope_le_asymptoticHostScale
   bivariateHostScaleBound bivariateExecutionDegreeEnvelope
   cardinalityDescriptorBillPoly_le_quad_dim
   cardinalityHostScalePoly_le_bivariate
   asymptoticHostScaleEnvelope_le_bivariate
   cardinalityExecutionPolyEnvelope_le_bivariateDegree
   master_six_level_ledger_hierarchy)

end QuantumAlgorithmResearch.CouplingCPCharacterization
