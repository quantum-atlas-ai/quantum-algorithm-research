import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGTotalHostComplexity
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGUniversalHostAndTableSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCardinalityPolynomialSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPrecisionToComplexityEndpoint
import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedHermitianSpectrum
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedStage.CertifiedHermitianSpectrum
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-!
# Master Four-Level Execution Complexity Dominance & Precision-Envelope Hierarchy

This module unifies the four levels of host and quantum execution complexity accounting
for the table-lowered registered-scan pipeline:

1. **Level 1 (`actualExecutionLedger`)**:
   The realized 12-component execution ledger along an actual `FirstEvent`,
   multi-event `ExternalTranscript`, and quantum branch trace `tr ∈ observedTraces 1 prog ψ`.
2. **Level 2 (`primitiveExecutionEnvelope` / `precisionToComplexityEnvelope`)**:
   The closed-form envelope parameterized by the four synthesized primitive tables
   `(synthImageTable G m R, synthPreimageTable m R J lookup, synthProbTable D R B, synthRatioTable D m B)`.
3. **Level 3 (`universalExecutionEnvelope` / `precisionToUniversalEnvelope`)**:
   The source-independent dimension-only envelope parameterized purely by
   `(m, B, R, J, C_init, C_loop, p, k, b, j)` (retaining `tableBlockBitBill` / `natBits` widths).
4. **Level 4 (`cardinalityExecutionPolyEnvelope` / `precisionToCardinalityPolyEnvelope`)**:
   The completely `natBits`-free polynomial envelope in the domain cardinalities
   `(stateCard m, seedCard R, slotCard J)` and `(m, B, R, J, C_init, C_loop, p, k, b, j)`.

We prove:
- 3-step and 4-step transitivity combinators `TotalExecutionLedger.Le.trans3` and
  `TotalExecutionLedger.Le.trans4`;
- Exact component equalities (`synthImageNodeBound_eq_poly`, `synthPreimageNodeBound_eq_poly`,
  `synthProbNodeBound_eq_poly`, `synthRatioNodeBound_eq_poly`,
  `universalSlotTableNodeBound_eq_poly`, `universalLeafArrayTableNodeBound_eq_poly`,
  `universalScannerTableNodeBound_eq_poly`, `universalCleanupWidthBound_eq_poly`,
  `universalWordGateBound_eq_poly`, `universalMaxControllerStepsBound_eq_poly`);
- `natBits`-elimination dominance lemmas (`universalPrimitiveDescriptorBillBound_le_poly`,
  `universalHostScaleUBound_le_poly`, `universalDriverBudgetBitsBound_le_poly`,
  `universalInitialEmitBudgetBound_le_poly`) and the envelope bridge
  `universalExecutionEnvelope_le_cardinalityPoly`;
- The four-level ledger hierarchy `master_four_level_ledger_hierarchy` and the
  precision-parameterized envelope chain `precision_envelope_three_level_chain`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGMasterComplexityDominance
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Turing

open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGUniversalHostAndTableSynthesis
open GrandDAGScan GrandObserved
open RegisteredScanMass RegisteredScanCleanupLayout
open RegisteredScanController RegisteredScanFiniteSourcePlan
open RegisteredScanExternalEventStep RegisteredScanExternalTranscript
open RegisteredScanPrimitiveTableBudget GrandDAGTableHostBill
open GrandDAGLookupTableSynthesis GrandDAGTotalHostComplexity
open GrandDAGCardinalityPolynomialSynthesis RegisteredScanPrecisionToComplexity
open RegisteredScan
open RegisteredScanDriverLoopTrace (FirstEvent)
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Multi-Step Transitivity for `TotalExecutionLedger.Le` & Exact Node/Gate Equalities -/

/-- 3-step transitivity for `TotalExecutionLedger.Le`. -/
theorem TotalExecutionLedger.Le.trans3 {L₁ L₂ L₃ L₄ : TotalExecutionLedger}
    (h₁₂ : L₁.Le L₂) (h₂₃ : L₂.Le L₃) (h₃₄ : L₃.Le L₄) : L₁.Le L₄ :=
  (h₁₂.trans h₂₃).trans h₃₄

/-- 4-step transitivity for `TotalExecutionLedger.Le`. -/
theorem TotalExecutionLedger.Le.trans4 {L₁ L₂ L₃ L₄ L₅ : TotalExecutionLedger}
    (h₁₂ : L₁.Le L₂) (h₂₃ : L₂.Le L₃) (h₃₄ : L₃.Le L₄) (h₄₅ : L₄.Le L₅) : L₁.Le L₅ :=
  ((h₁₂.trans h₂₃).trans h₃₄).trans h₄₅

theorem synthImageNodeBound_eq_poly (m R : ℕ) :
    synthImageNodeBound m R = synthImageNodePoly m R :=
  (synthImageNodePoly_eq m R).symm

theorem synthPreimageNodeBound_eq_poly (m R J : ℕ) :
    synthPreimageNodeBound m R J = synthPreimageNodePoly m R J :=
  (synthPreimageNodePoly_eq m R J).symm

theorem synthProbNodeBound_eq_poly (R B : ℕ) :
    synthProbNodeBound R B = synthProbNodePoly R B :=
  (synthProbNodePoly_eq R B).symm

theorem synthRatioNodeBound_eq_poly (m B : ℕ) :
    synthRatioNodeBound m B = synthRatioNodePoly m B :=
  (synthRatioNodePoly_eq m B).symm

theorem universalSlotTableNodeBound_eq_poly (m B R J k : ℕ) :
    universalSlotTableNodeBound m B R J k = cardinalitySlotNodePoly m B R J k := by
  dsimp only [universalSlotTableNodeBound, cardinalitySlotNodePoly]
  rw [synthProbNodeBound_eq_poly, synthPreimageNodeBound_eq_poly, synthRatioNodeBound_eq_poly]

theorem universalLeafArrayTableNodeBound_eq_poly (m B R J p k : ℕ) :
    universalLeafArrayTableNodeBound m B R J p k = cardinalityLeafArrayNodePoly m B R J p k := by
  dsimp only [universalLeafArrayTableNodeBound, cardinalityLeafArrayNodePoly]
  rw [universalSlotTableNodeBound_eq_poly]

theorem universalScannerTableNodeBound_eq_poly (m R J : ℕ) :
    universalScannerTableNodeBound m R J = cardinalityScannerNodePoly m R J := by
  dsimp only [universalScannerTableNodeBound, cardinalityScannerNodePoly, slotCard]
  rw [synthImageNodeBound_eq_poly, synthPreimageNodeBound_eq_poly]

theorem universalCleanupWidthBound_eq_poly (m B R J p k b : ℕ) :
    universalCleanupWidthBound m B R J p k b = cardinalityCleanupWidthPoly m B R J p k b := by
  dsimp only [universalCleanupWidthBound, cardinalityCleanupWidthPoly]
  rw [universalLeafArrayTableNodeBound_eq_poly,
    synthPreimageNodeBound_eq_poly,
    universalScannerTableNodeBound_eq_poly]

theorem universalWordGateBound_eq_poly (m B R J p k b : ℕ) :
    universalWordGateBound m B R J p k b = cardinalityWordGatePoly m B R J p k b := by
  dsimp only [universalWordGateBound, cardinalityWordGatePoly]
  rw [universalLeafArrayTableNodeBound_eq_poly,
    synthPreimageNodeBound_eq_poly,
    universalScannerTableNodeBound_eq_poly]

theorem universalMaxControllerStepsBound_eq_poly (m B R J p k b j : ℕ) :
    universalMaxControllerStepsBound m B R J p k b j =
      cardinalityMaxControllerStepsPoly m B R J p k b j := by
  dsimp only [universalMaxControllerStepsBound, cardinalityMaxControllerStepsPoly]
  rw [universalWordGateBound_eq_poly]

/-! ## Part 2: `natBits`-Elimination Dominance Lemmas & Universal-to-Cardinality Envelope Bridge -/

theorem universalPrimitiveDescriptorBillBound_le_poly (m B R J : ℕ) :
    universalPrimitiveDescriptorBillBound m B R J ≤
      cardinalityDescriptorBillPoly m B R J := by
  have hu1 : synthImageNodeBound m R ≤ uniformTableNodeEnvelope m B R J := by
    rw [synthImageNodeBound_eq_poly]
    exact synthImageNodePoly_le_uniform m B R J
  have hu2 : synthPreimageNodeBound m R J ≤ uniformTableNodeEnvelope m B R J := by
    rw [synthPreimageNodeBound_eq_poly]
    exact synthPreimageNodePoly_le_uniform m B R J
  have hu3 : synthProbNodeBound R B ≤ uniformTableNodeEnvelope m B R J := by
    rw [synthProbNodeBound_eq_poly]
    exact synthProbNodePoly_le_uniform m B R J
  have hu4 : synthRatioNodeBound m B ≤ uniformTableNodeEnvelope m B R J := by
    rw [synthRatioNodeBound_eq_poly]
    exact synthRatioNodePoly_le_uniform m B R J
  have hb1 : tableBlockBitBill (m + R) (synthImageNodeBound m R) m ≤
      12 * (uniformTableDimEnvelope m B R J) ^ 2 + 17 * uniformTableDimEnvelope m B R J + 4 :=
    tableBlockBitBill_le_quad
      (by dsimp [uniformTableDimEnvelope]; omega)
      (by dsimp [uniformTableDimEnvelope]; omega)
      (by dsimp [uniformTableDimEnvelope]; omega)
  have hb2 : tableBlockBitBill (m + R + J) (synthPreimageNodeBound m R J) (m + 1) ≤
      12 * (uniformTableDimEnvelope m B R J) ^ 2 + 17 * uniformTableDimEnvelope m B R J + 4 :=
    tableBlockBitBill_le_quad
      (by dsimp [uniformTableDimEnvelope]; omega)
      (by dsimp [uniformTableDimEnvelope]; omega)
      (by dsimp [uniformTableDimEnvelope]; omega)
  have hb3 : tableBlockBitBill R (synthProbNodeBound R B) (2 * B) ≤
      12 * (uniformTableDimEnvelope m B R J) ^ 2 + 17 * uniformTableDimEnvelope m B R J + 4 :=
    tableBlockBitBill_le_quad
      (by dsimp [uniformTableDimEnvelope]; omega)
      (by dsimp [uniformTableDimEnvelope]; omega)
      (by dsimp [uniformTableDimEnvelope]; omega)
  have hb4 : tableBlockBitBill (2 * m) (synthRatioNodeBound m B) (2 * B) ≤
      12 * (uniformTableDimEnvelope m B R J) ^ 2 + 17 * uniformTableDimEnvelope m B R J + 4 :=
    tableBlockBitBill_le_quad
      (by dsimp [uniformTableDimEnvelope]; omega)
      (by dsimp [uniformTableDimEnvelope]; omega)
      (by dsimp [uniformTableDimEnvelope]; omega)
  dsimp only [universalPrimitiveDescriptorBillBound, cardinalityDescriptorBillPoly]
  omega

theorem universalHostScaleUBound_le_poly (m B R J k b j : ℕ) :
    universalHostScaleUBound m B R J k b j ≤
      cardinalityHostScalePoly m B R J k b j := by
  have hd := universalPrimitiveDescriptorBillBound_le_poly m B R J
  have hj := natBits_length_le j
  dsimp only [universalHostScaleUBound, cardinalityHostScalePoly, seedCard, slotCard]
  omega

theorem universalDriverBudgetBitsBound_le_poly (m B R J p k b j : ℕ) :
    universalDriverBudgetBitsBound m B R J p k b j ≤
      cardinalityDriverBudgetPoly m B R J p k b j := by
  have hL_eq := universalCleanupWidthBound_eq_poly m B R J p k b
  have hG_eq := universalWordGateBound_eq_poly m B R J p k b
  have hL_bits :
      (natBits (universalCleanupWidthBound m B R J p k b)).length ≤
        2 * cardinalityCleanupWidthPoly m B R J p k b + 1 := by
    rw [hL_eq]
    exact natBits_length_le (cardinalityCleanupWidthPoly m B R J p k b)
  have hj_bits := natBits_length_le j
  have hmul1 :
      (universalWordGateBound m B R J p k b + 3 * m) *
        (7 + 2 * (natBits (universalCleanupWidthBound m B R J p k b)).length) ≤
        (cardinalityWordGatePoly m B R J p k b + 3 * m) *
          (7 + 2 * (2 * cardinalityCleanupWidthPoly m B R J p k b + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hmul2 :
      R * (1 + (natBits (universalCleanupWidthBound m B R J p k b)).length) ≤
        R * (1 + (2 * cardinalityCleanupWidthPoly m B R J p k b + 1)) :=
    Nat.mul_le_mul_left R (by omega)
  dsimp only [universalDriverBudgetBitsBound, cardinalityDriverBudgetPoly]
  omega

theorem universalInitialEmitBudgetBound_le_poly (m B R J p k b j : ℕ) :
    universalInitialEmitBudgetBound m B R J p k b j ≤
      cardinalityInitialEmitBudgetPoly m B R J p k b j := by
  have hD := universalDriverBudgetBitsBound_le_poly m B R J p k b j
  have hG_eq := universalWordGateBound_eq_poly m B R J p k b
  dsimp only [universalInitialEmitBudgetBound, cardinalityInitialEmitBudgetPoly]
  omega

/-- Componentwise domination of `universalExecutionEnvelope` by the `natBits`-free
`cardinalityExecutionPolyEnvelope`. -/
theorem universalExecutionEnvelope_le_cardinalityPoly (m B R J C_init C_loop p k b j : ℕ) :
    TotalExecutionLedger.Le
      (universalExecutionEnvelope m B R J C_init C_loop p k b j)
      (cardinalityExecutionPolyEnvelope m B R J C_init C_loop p k b j) := by
  have hD := universalPrimitiveDescriptorBillBound_le_poly m B R J
  have hU := universalHostScaleUBound_le_poly m B R J k b j
  have hL_eq := universalCleanupWidthBound_eq_poly m B R J p k b
  have hG_eq := universalWordGateBound_eq_poly m B R J p k b
  have hBemit := universalInitialEmitBudgetBound_le_poly m B R J p k b j
  have hBloop := universalDriverBudgetBitsBound_le_poly m B R J p k b j
  have hSctrl_eq := universalMaxControllerStepsBound_eq_poly m B R J p k b j
  refine ⟨hD, hU, Nat.le_of_eq hL_eq, Nat.le_of_eq hG_eq, hBemit, hBloop,
    Nat.mul_le_mul (Nat.mul_le_mul_left C_init (Nat.le_of_eq hSctrl_eq))
      (Nat.pow_le_pow_left hBemit 12),
    Nat.le_of_eq hSctrl_eq,
    Nat.mul_le_mul (Nat.mul_le_mul_left C_loop (Nat.le_of_eq hSctrl_eq))
      (Nat.pow_le_pow_left hBloop 3),
    Nat.le_refl 0,
    Nat.le_of_eq (by dsimp only [universalExecutionEnvelope, cardinalityExecutionPolyEnvelope]; rw [hG_eq]),
    Nat.le_refl (j * R)⟩

/-! ## Part 3: Four-Level Master Ledger Hierarchy & Precision-Parameterized Envelope Chain -/

/-- General domination of `actualExecutionLedger` by `primitiveExecutionEnvelope` for any
matched primitive tables `(imageT, preT, probT, ratioT)` and any constants `C_init, C_loop : ℕ`. -/
theorem actualExecutionLedger_le_primitive {m B R J p : ℕ} (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio)
    (C_init C_loop j : ℕ)
    {k₀ totalSteps : ℕ} {ev₀ evFinal st₀ stFinal}
    {fbs : List (Option (Fin 2))} {ψ tr}
    (h₀ : FirstEvent
      (partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
        k hB hcap b hb himage hpre hprob hratio)
      (GrandObserved.seedWires
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
          b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes))
      (GrandReturned.swapWord
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
          b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes))
      [.repeat j] k₀ ev₀ st₀)
    (htr : ExternalTranscript
      (partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
        k hB hcap b hb himage hpre hprob hratio)
      (GrandObserved.seedWires
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
          b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes))
      (GrandReturned.swapWord
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
          b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes))
      ev₀ st₀ fbs totalSteps evFinal stFinal)
    (htrace : tr ∈ observedTraces 1
      (repeatedProgramFromTables κ imageT image preT pre probT prob ratioT ratio
        k hB hcap b hb himage hpre hprob hratio j) ψ) :
    (actualExecutionLedger κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr).Le
      (primitiveExecutionEnvelope imageT preT probT ratioT C_init C_loop p k b j) := by
  let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
  let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes
    (GrandDAGScan.block image pre).nodes
  let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio
  let ws := GrandObserved.seedWires e
  let V := GrandReturned.swapWord e
  have hbud := partialCleanupFromTables_primitive_budgets κ imageT image preT pre probT prob
    ratioT ratio k hB hcap b hb himage hpre hprob hratio j
  have hL_le : RegisteredScanCleanupLayout.Width g b hb pre.nodes
      (GrandDAGScan.block image pre).nodes ≤
      primitiveCleanupWidthBound imageT preT probT ratioT p k b := hbud.1
  have hW_le : W'.length ≤ primitiveWordGateBound imageT preT probT ratioT p k b :=
    hbud.2.1
  have hBloop_le : RegisteredScanDriverLoopStorage.budgetBits W' ws V j ≤
      primitiveDriverBudgetBitsBound imageT preT probT ratioT p k b j :=
    hbud.2.2.1
  have hBemit_le : RegisteredScanInitialEmit.budget W' ws V j ≤
      primitiveInitialEmitBudgetBound imageT preT probT ratioT p k b j :=
    hbud.2.2.2
  have hV_len : V.length = 3 * m := GrandReturned.swapWord_length e
  have hws_len : ws.length = R := by simp [ws, GrandObserved.seedWires]
  obtain ⟨_, _, _, _, _, _, _, _, hLoop⟩ := ExternalTranscript.raw_machines
  obtain ⟨_, _, _, _, hsteps_raw, _⟩ := hLoop W' ws V j h₀ htr
  have hsteps_le :
      k₀ + totalSteps ≤ maxControllerStepsBound imageT preT probT ratioT p k b j := by
    have hmul : j * (W'.length + V.length + 4 * ws.length + 4) ≤
        j * (primitiveWordGateBound imageT preT probT ratioT p k b + 3 * m + 4 * R + 4) :=
      Nat.mul_le_mul_left j (by omega)
    dsimp only [maxControllerStepsBound]
    omega
  have hk₀_le : k₀ ≤ maxControllerStepsBound imageT preT probT ratioT p k b j := by
    omega
  rw [repeatedProgramFromTables_eq] at htrace
  have hq := repeatedProgram_gate_bound_primitive κ imageT image preT pre probT prob
    ratioT ratio k hB hcap b hb himage hpre hprob hratio j ψ tr htrace
  refine ⟨primitiveDescriptorBill_le_bound imageT preT probT ratioT,
    hostScaleU_le_bound imageT preT probT ratioT k b j,
    hL_le, hW_le, hBemit_le, hBloop_le,
    Nat.mul_le_mul (Nat.mul_le_mul_left C_init hk₀_le) (Nat.pow_le_pow_left hBemit_le 12),
    hsteps_le,
    Nat.mul_le_mul (Nat.mul_le_mul_left C_loop hsteps_le) (Nat.pow_le_pow_left hBloop_le 3),
    by dsimp [actualExecutionLedger, primitiveExecutionEnvelope]; omega,
    hq.2.1,
    hq.2.2⟩

/-- Master Four-Level Execution Ledger Hierarchy Theorem:
For any finite classical coupling source `(G, lookup, D)` and any run `(FirstEvent,
ExternalTranscript, tr)` of the synthesized table-lowered program, certifies all five
domination relations across the four complexity levels:
`actual ≤ primitive ≤ universal ≤ cardinalityPoly`. -/
theorem master_four_level_ledger_hierarchy {n κ m B R J p : ℕ} {S : CouplingSource (Fin n)}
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
    actual.Le prim ∧
    prim.Le univ ∧
    univ.Le poly ∧
    actual.Le univ ∧
    actual.Le poly := by
  dsimp only
  have h12 := actualExecutionLedger_le_primitive κ
    (synthImageTable G m R) (synthImageBlock G m R)
    (synthPreimageTable m R J lookup) (synthPreimageBlock m R J lookup)
    (synthProbTable D R B) (synthProbBlock D R B)
    (synthRatioTable D m B) (synthRatioBlock D m B)
    k hB hcap b hb
    (matches_synthImageTable G m R)
    (matches_synthPreimageTable m R J lookup)
    (matches_synthProbTable D R B)
    (matches_synthRatioTable D m B)
    C_init C_loop j h₀ htr htrace
  have h23 := synth_primitiveExecutionEnvelope_le (m := m) (B := B) (R := R)
    G lookup D C_init C_loop p k b j
  have h34 := universalExecutionEnvelope_le_cardinalityPoly m B R J C_init C_loop p k b j
  exact ⟨h12, h23, h34, h12.trans h23, TotalExecutionLedger.Le.trans3 h12 h23 h34⟩

/-- Source-independent dimension-only execution envelope evaluated at the multi-step
quantitative mixing schedule `multiStepQuantitativeMixingSteps r_step N_ε B_c K_sched`. -/
def precisionToUniversalEnvelope
    (m B R J C_init C_loop p k b r_step N_ε B_c K_sched : ℕ) : TotalExecutionLedger :=
  universalExecutionEnvelope m B R J C_init C_loop p k b
    (multiStepQuantitativeMixingSteps r_step N_ε B_c K_sched)

/-- Source-independent `natBits`-free cardinality-polynomial execution envelope evaluated at
the multi-step quantitative mixing schedule `multiStepQuantitativeMixingSteps r_step N_ε B_c K_sched`. -/
def precisionToCardinalityPolyEnvelope
    (m B R J C_init C_loop p k b r_step N_ε B_c K_sched : ℕ) : TotalExecutionLedger :=
  cardinalityExecutionPolyEnvelope m B R J C_init C_loop p k b
    (multiStepQuantitativeMixingSteps r_step N_ε B_c K_sched)

/-- Three-level precision-parameterized envelope dominance chain:
`precisionToComplexityEnvelope ≤ precisionToUniversalEnvelope ≤ precisionToCardinalityPolyEnvelope`. -/
theorem precision_envelope_three_level_chain {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop p k b r_step N_ε B_c K_sched : ℕ) :
    let env_prim := precisionToComplexityEnvelope m B R J G lookup D
      C_init C_loop p k b r_step N_ε B_c K_sched
    let env_univ := precisionToUniversalEnvelope m B R J
      C_init C_loop p k b r_step N_ε B_c K_sched
    let env_poly := precisionToCardinalityPolyEnvelope m B R J
      C_init C_loop p k b r_step N_ε B_c K_sched
    env_prim.Le env_univ ∧
    env_univ.Le env_poly ∧
    env_prim.Le env_poly := by
  dsimp only
  have h12 := synth_primitiveExecutionEnvelope_le (m := m) (B := B) (R := R)
    G lookup D C_init C_loop p k b
    (multiStepQuantitativeMixingSteps r_step N_ε B_c K_sched)
  have h23 := universalExecutionEnvelope_le_cardinalityPoly m B R J C_init C_loop p k b
    (multiStepQuantitativeMixingSteps r_step N_ε B_c K_sched)
  exact ⟨h12, h23, h12.trans h23⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGMasterComplexityDominance

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace TotalExecutionLedger.Le
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGMasterComplexityDominance.TotalExecutionLedger.Le
  (trans3 trans4)
end TotalExecutionLedger.Le

export GrandDAGMasterComplexityDominance
  (synthImageNodeBound_eq_poly synthPreimageNodeBound_eq_poly
   synthProbNodeBound_eq_poly synthRatioNodeBound_eq_poly
   universalSlotTableNodeBound_eq_poly universalLeafArrayTableNodeBound_eq_poly
   universalScannerTableNodeBound_eq_poly universalCleanupWidthBound_eq_poly
   universalWordGateBound_eq_poly universalMaxControllerStepsBound_eq_poly
   universalPrimitiveDescriptorBillBound_le_poly universalHostScaleUBound_le_poly
   universalDriverBudgetBitsBound_le_poly universalInitialEmitBudgetBound_le_poly
   universalExecutionEnvelope_le_cardinalityPoly
   actualExecutionLedger_le_primitive master_four_level_ledger_hierarchy
   precisionToUniversalEnvelope precisionToCardinalityPolyEnvelope
   precision_envelope_three_level_chain)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

namespace TotalExecutionLedger.Le
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGMasterComplexityDominance.TotalExecutionLedger.Le
  (trans3 trans4)
end TotalExecutionLedger.Le

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGMasterComplexityDominance
  (synthImageNodeBound_eq_poly synthPreimageNodeBound_eq_poly
   synthProbNodeBound_eq_poly synthRatioNodeBound_eq_poly
   universalSlotTableNodeBound_eq_poly universalLeafArrayTableNodeBound_eq_poly
   universalScannerTableNodeBound_eq_poly universalCleanupWidthBound_eq_poly
   universalWordGateBound_eq_poly universalMaxControllerStepsBound_eq_poly
   universalPrimitiveDescriptorBillBound_le_poly universalHostScaleUBound_le_poly
   universalDriverBudgetBitsBound_le_poly universalInitialEmitBudgetBound_le_poly
   universalExecutionEnvelope_le_cardinalityPoly
   actualExecutionLedger_le_primitive master_four_level_ledger_hierarchy
   precisionToUniversalEnvelope precisionToCardinalityPolyEnvelope
   precision_envelope_three_level_chain)

end QuantumAlgorithmResearch.CouplingCPCharacterization
