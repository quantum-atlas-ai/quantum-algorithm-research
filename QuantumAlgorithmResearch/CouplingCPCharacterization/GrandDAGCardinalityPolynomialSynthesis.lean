import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGLookupTableSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGTableHostBill
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingTableCost
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGTotalHostComplexity
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.QueryComplexity.DegreeMethod.WorkspaceCleanRelease
import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedHermitianSpectrum
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedStage.CertifiedHermitianSpectrum
open Qatlib.Concepts.QueryComplexity.DegreeMethod.WorkspaceCleanRelease
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# Explicit Cardinality-Polynomial Synthesis & `natBits`-Free Total Execution Envelopes

This module expresses all universal `ofBlock`-free decision-tree synthesis node counts,
descriptor bit-bills, host scale `U`, rolling-table construction costs, classical driver
bit-budgets, raw TM0 step bounds, and quantum trace resources as explicit `natBits`-free
polynomials in the domain cardinalities
`stateCard m = 2 ^ m`, `seedCard R = 2 ^ R`, `slotCard J = 2 ^ J` and the bit-width /
precision / step parameters `(m, B, R, J, C_init, C_loop, p, k, b, j)`:

1. **Explicit Cardinality Parameters & Factored Node Bounds**
   (`stateCard`, `seedCard`, `slotCard`, `synthImageNodePoly`, `synthPreimageNodePoly`,
   `synthProbNodePoly`, `synthRatioNodePoly`, `synthImageTable_nodes_le_poly`,
   `synthPreimageTable_nodes_le_poly`, `synthProbTable_nodes_le_poly`,
   `synthRatioTable_nodes_le_poly`):
   Factored polynomial bounds on the internal node counts of the four synthesized
   primitive tables `(synthImageTable, synthPreimageTable, synthProbTable, synthRatioTable)`.
2. **Uniform Dominating Node Envelope & `natBits`-Free Polynomial Descriptor / Host Scale Bounds**
   (`uniformTableNodeEnvelope`, `uniformTableDimEnvelope`,
   `cardinalityDescriptorBillPoly`, `cardinalityHostScalePoly`,
   `synth_primitiveDescriptorBill_le_poly`, `synth_hostScaleU_le_poly`):
   Eliminates all `(natBits ...).length` terms via `tableBlockBitBill_le_quad` and
   `natBits_length_le` to obtain closed-form quadratic/linear polynomials in the
   domain cardinalities and bit-widths.
3. **Cardinality-Polynomial Rolling Table Cost & `natBits`-Free 12-Component Execution Envelope**
   (`synth_rollingCost_le_cardinalityPoly`, `cardinalitySlotNodePoly`,
   `cardinalityLeafArrayNodePoly`, `cardinalityScannerNodePoly`,
   `cardinalityCleanupWidthPoly`, `cardinalityWordGatePoly`,
   `cardinalityDriverBudgetPoly`, `cardinalityInitialEmitBudgetPoly`,
   `cardinalityMaxControllerStepsPoly`, `cardinalityExecutionPolyEnvelope`,
   `synth_primitiveExecutionEnvelope_le_cardinalityPoly`,
   `cardinality_polynomial_total_execution_endpoint`):
   Certifies that the complete multi-event raw TM0 transcript and quantum execution of
   the synthesized registered-scan program are bounded by `cardinalityExecutionPolyEnvelope`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCardinalityPolynomialSynthesis
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Turing

open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingCost
open GrandDAGScan GrandObserved
open RegisteredScanMass RegisteredScanCleanupLayout
open RegisteredScanController RegisteredScanFiniteSourcePlan
open RegisteredScanExternalEventStep RegisteredScanExternalTranscript
open RegisteredScanPrimitiveTableBudget GrandDAGTableHostBill
open GrandDAGLookupTableSynthesis GrandDAGTotalHostComplexity RegisteredScan
open RegisteredScanDriverLoopTrace (FirstEvent)
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Explicit Cardinality Parameters & Factored Node Bounds -/

/-- State register cardinality `2 ^ m`. -/
def stateCard (m : ℕ) : ℕ :=
  2 ^ m

/-- Seed register cardinality `2 ^ R`. -/
def seedCard (R : ℕ) : ℕ :=
  2 ^ R

/-- Preimage slot register cardinality `2 ^ J`. -/
def slotCard (J : ℕ) : ℕ :=
  2 ^ J

theorem stateCard_pos (m : ℕ) : 0 < stateCard m := by
  dsimp only [stateCard]
  positivity

theorem seedCard_pos (R : ℕ) : 0 < seedCard R := by
  dsimp only [seedCard]
  positivity

theorem slotCard_pos (J : ℕ) : 0 < slotCard J := by
  dsimp only [slotCard]
  positivity

theorem stateCard_sq_pos (m : ℕ) : 0 < (stateCard m) ^ 2 := by
  have h := stateCard_pos m
  positivity

theorem stateCard_le_sq (m : ℕ) : stateCard m ≤ (stateCard m) ^ 2 := by
  have h : stateCard m * 1 ≤ stateCard m * stateCard m :=
    Nat.mul_le_mul_left (stateCard m) (stateCard_pos m)
  linarith [show (stateCard m) ^ 2 = stateCard m * stateCard m by ring]

/-- Factored cardinality-polynomial bound on `(synthImageTable G m R).nodes`. -/
def synthImageNodePoly (m R : ℕ) : ℕ :=
  stateCard m * seedCard R * (3 * m + 2)

/-- Factored cardinality-polynomial bound on `(synthPreimageTable m R J lookup).nodes`. -/
def synthPreimageNodePoly (m R J : ℕ) : ℕ :=
  stateCard m * seedCard R * slotCard J * (3 * m + 5)

/-- Factored cardinality-polynomial bound on `(synthProbTable D R B).nodes`. -/
def synthProbNodePoly (R B : ℕ) : ℕ :=
  seedCard R * (6 * B + 2)

/-- Factored cardinality-polynomial bound on `(synthRatioTable D m B).nodes`. -/
def synthRatioNodePoly (m B : ℕ) : ℕ :=
  (stateCard m) ^ 2 * (6 * B + 2)

theorem synthImageNodePoly_eq (m R : ℕ) :
    synthImageNodePoly m R = 2 ^ (m + R) * (3 * m + 2) := by
  dsimp only [synthImageNodePoly, stateCard, seedCard]
  rw [← Nat.pow_add]

theorem synthPreimageNodePoly_eq (m R J : ℕ) :
    synthPreimageNodePoly m R J = 2 ^ (m + R + J) * (3 * (m + 1) + 2) := by
  dsimp only [synthPreimageNodePoly, stateCard, seedCard, slotCard]
  rw [← Nat.pow_add, ← Nat.pow_add]
  ring

theorem synthProbNodePoly_eq (R B : ℕ) :
    synthProbNodePoly R B = 2 ^ R * (3 * (2 * B) + 2) := by
  dsimp only [synthProbNodePoly, seedCard]
  ring

theorem synthRatioNodePoly_eq (m B : ℕ) :
    synthRatioNodePoly m B = 2 ^ (2 * m) * (3 * (2 * B) + 2) := by
  dsimp only [synthRatioNodePoly, stateCard]
  rw [← Nat.pow_mul, Nat.mul_comm m 2]
  ring

theorem synthImageTable_nodes_le_poly {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (m R : ℕ) :
    (synthImageTable G m R).nodes ≤ synthImageNodePoly m R := by
  rw [synthImageNodePoly_eq]
  exact synthTable_nodes_le (m + R) m (imageSpec G m R)

theorem synthPreimageTable_nodes_le_poly {n κ : ℕ} (m R J : ℕ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n)) :
    (synthPreimageTable m R J lookup).nodes ≤ synthPreimageNodePoly m R J := by
  rw [synthPreimageNodePoly_eq]
  exact synthTable_nodes_le (m + R + J) (m + 1) (preimageSpec m R J lookup)

theorem synthProbTable_nodes_le_poly {n κ : ℕ}
    (D : GrandNumericalFields n κ) (R B : ℕ) :
    (synthProbTable D R B).nodes ≤ synthProbNodePoly R B := by
  rw [synthProbNodePoly_eq]
  exact synthTable_nodes_le R (2 * B) (probSpec D R B)

theorem synthRatioTable_nodes_le_poly {n κ : ℕ}
    (D : GrandNumericalFields n κ) (m B : ℕ) :
    (synthRatioTable D m B).nodes ≤ synthRatioNodePoly m B := by
  rw [synthRatioNodePoly_eq]
  exact synthTable_nodes_le (2 * m) (2 * B) (ratioSpec D m B)

/-! ## Part 2: Uniform Dominating Node Envelope & `natBits`-Free Polynomial Descriptor / Host Scale Bounds -/

/-- Single factored polynomial envelope dominating the internal node counts of all four
synthesized primitive tables. -/
def uniformTableNodeEnvelope (m B R J : ℕ) : ℕ :=
  (stateCard m) ^ 2 * seedCard R * slotCard J * (3 * m + 6 * B + 5)

/-- Uniform upper bound dominating the input widths, internal node counts, and output widths
of all four synthesized primitive tables. -/
def uniformTableDimEnvelope (m B R J : ℕ) : ℕ :=
  uniformTableNodeEnvelope m B R J + 2 * m + 2 * B + R + J + 1

theorem synthImageNodePoly_le_uniform (m B R J : ℕ) :
    synthImageNodePoly m R ≤ uniformTableNodeEnvelope m B R J := by
  have hcard : stateCard m * seedCard R ≤ (stateCard m) ^ 2 * seedCard R * slotCard J := by
    calc stateCard m * seedCard R
        ≤ (stateCard m) ^ 2 * seedCard R := Nat.mul_le_mul_right (seedCard R) (stateCard_le_sq m)
      _ = ((stateCard m) ^ 2 * seedCard R) * 1 := (Nat.mul_one _).symm
      _ ≤ (stateCard m) ^ 2 * seedCard R * slotCard J :=
        Nat.mul_le_mul_left _ (slotCard_pos J)
  exact Nat.mul_le_mul hcard (by omega)

theorem synthPreimageNodePoly_le_uniform (m B R J : ℕ) :
    synthPreimageNodePoly m R J ≤ uniformTableNodeEnvelope m B R J := by
  have hcard :
      stateCard m * seedCard R * slotCard J ≤ (stateCard m) ^ 2 * seedCard R * slotCard J :=
    Nat.mul_le_mul_right (slotCard J) (Nat.mul_le_mul_right (seedCard R) (stateCard_le_sq m))
  exact Nat.mul_le_mul hcard (by omega)

theorem synthProbNodePoly_le_uniform (m B R J : ℕ) :
    synthProbNodePoly R B ≤ uniformTableNodeEnvelope m B R J := by
  have hcard : seedCard R ≤ (stateCard m) ^ 2 * seedCard R * slotCard J := by
    calc seedCard R = 1 * seedCard R * 1 := by ring
      _ ≤ (stateCard m) ^ 2 * seedCard R * slotCard J :=
        Nat.mul_le_mul (Nat.mul_le_mul_right (seedCard R) (stateCard_sq_pos m)) (slotCard_pos J)
  exact Nat.mul_le_mul hcard (by omega)

theorem synthRatioNodePoly_le_uniform (m B R J : ℕ) :
    synthRatioNodePoly m B ≤ uniformTableNodeEnvelope m B R J := by
  have hcard : (stateCard m) ^ 2 ≤ (stateCard m) ^ 2 * seedCard R * slotCard J := by
    calc (stateCard m) ^ 2 = (stateCard m) ^ 2 * 1 * 1 := by ring
      _ ≤ (stateCard m) ^ 2 * seedCard R * slotCard J :=
        Nat.mul_le_mul (Nat.mul_le_mul_left ((stateCard m) ^ 2) (seedCard_pos R)) (slotCard_pos J)
  exact Nat.mul_le_mul hcard (by omega)

/-- Closed-form `natBits`-free quadratic polynomial bound on `primitiveDescriptorBill`
for the synthesized primitive tables. -/
def cardinalityDescriptorBillPoly (m B R J : ℕ) : ℕ :=
  let M := uniformTableDimEnvelope m B R J
  4 * (12 * M ^ 2 + 17 * M + 4)

/-- Closed-form `natBits`-free polynomial bound on `hostScaleU` for the synthesized
primitive tables. -/
def cardinalityHostScalePoly (m B R J k b j : ℕ) : ℕ :=
  3 + cardinalityDescriptorBillPoly m B R J +
    m + R + J + B + k + b + seedCard R * slotCard J + 2 * j

theorem primitiveDescriptorBillBound_le_cardinalityPoly {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (hImg : imageT.nodes ≤ synthImageNodePoly m R)
    (hPre : preT.nodes ≤ synthPreimageNodePoly m R J)
    (hProb : probT.nodes ≤ synthProbNodePoly R B)
    (hRatio : ratioT.nodes ≤ synthRatioNodePoly m B) :
    primitiveDescriptorBillBound imageT preT probT ratioT ≤
      cardinalityDescriptorBillPoly m B R J := by
  have hu1 := hImg.trans (synthImageNodePoly_le_uniform m B R J)
  have hu2 := hPre.trans (synthPreimageNodePoly_le_uniform m B R J)
  have hu3 := hProb.trans (synthProbNodePoly_le_uniform m B R J)
  have hu4 := hRatio.trans (synthRatioNodePoly_le_uniform m B R J)
  have hb1 : tableBlockBitBill (m + R) imageT.nodes m ≤
      12 * (uniformTableDimEnvelope m B R J) ^ 2 + 17 * uniformTableDimEnvelope m B R J + 4 :=
    tableBlockBitBill_le_quad
      (by dsimp [uniformTableDimEnvelope]; omega)
      (by dsimp [uniformTableDimEnvelope]; omega)
      (by dsimp [uniformTableDimEnvelope]; omega)
  have hb2 : tableBlockBitBill (m + R + J) preT.nodes (m + 1) ≤
      12 * (uniformTableDimEnvelope m B R J) ^ 2 + 17 * uniformTableDimEnvelope m B R J + 4 :=
    tableBlockBitBill_le_quad
      (by dsimp [uniformTableDimEnvelope]; omega)
      (by dsimp [uniformTableDimEnvelope]; omega)
      (by dsimp [uniformTableDimEnvelope]; omega)
  have hb3 : tableBlockBitBill R probT.nodes (2 * B) ≤
      12 * (uniformTableDimEnvelope m B R J) ^ 2 + 17 * uniformTableDimEnvelope m B R J + 4 :=
    tableBlockBitBill_le_quad
      (by dsimp [uniformTableDimEnvelope]; omega)
      (by dsimp [uniformTableDimEnvelope]; omega)
      (by dsimp [uniformTableDimEnvelope]; omega)
  have hb4 : tableBlockBitBill (2 * m) ratioT.nodes (2 * B) ≤
      12 * (uniformTableDimEnvelope m B R J) ^ 2 + 17 * uniformTableDimEnvelope m B R J + 4 :=
    tableBlockBitBill_le_quad
      (by dsimp [uniformTableDimEnvelope]; omega)
      (by dsimp [uniformTableDimEnvelope]; omega)
      (by dsimp [uniformTableDimEnvelope]; omega)
  dsimp only [primitiveDescriptorBillBound, cardinalityDescriptorBillPoly]
  omega

theorem hostScaleUBound_le_cardinalityPoly {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k b j : ℕ)
    (hImg : imageT.nodes ≤ synthImageNodePoly m R)
    (hPre : preT.nodes ≤ synthPreimageNodePoly m R J)
    (hProb : probT.nodes ≤ synthProbNodePoly R B)
    (hRatio : ratioT.nodes ≤ synthRatioNodePoly m B) :
    hostScaleUBound imageT preT probT ratioT k b j ≤
      cardinalityHostScalePoly m B R J k b j := by
  have hd := primitiveDescriptorBillBound_le_cardinalityPoly imageT preT probT ratioT
    hImg hPre hProb hRatio
  have hj := natBits_length_le j
  dsimp only [hostScaleUBound, cardinalityHostScalePoly, seedCard, slotCard]
  omega

/-- `natBits`-free polynomial bound on `primitiveDescriptorBill` for the synthesized tables. -/
theorem synth_primitiveDescriptorBill_le_poly {n κ m B R J : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ) :
    primitiveDescriptorBill
      (synthImageTable G m R)
      (synthPreimageTable m R J lookup)
      (synthProbTable D R B)
      (synthRatioTable D m B) ≤
      cardinalityDescriptorBillPoly m B R J :=
  (primitiveDescriptorBill_le_bound
    (synthImageTable G m R)
    (synthPreimageTable m R J lookup)
    (synthProbTable D R B)
    (synthRatioTable D m B)).trans
    (primitiveDescriptorBillBound_le_cardinalityPoly
      (synthImageTable G m R)
      (synthPreimageTable m R J lookup)
      (synthProbTable D R B)
      (synthRatioTable D m B)
      (synthImageTable_nodes_le_poly G m R)
      (synthPreimageTable_nodes_le_poly m R J lookup)
      (synthProbTable_nodes_le_poly D R B)
      (synthRatioTable_nodes_le_poly D m B))

/-- `natBits`-free polynomial bound on `hostScaleU` for the synthesized tables. -/
theorem synth_hostScaleU_le_poly {n κ m B R J : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (k b j : ℕ) :
    hostScaleU
      (synthImageTable G m R)
      (synthPreimageTable m R J lookup)
      (synthProbTable D R B)
      (synthRatioTable D m B)
      k b j ≤
      cardinalityHostScalePoly m B R J k b j :=
  (hostScaleU_le_bound
    (synthImageTable G m R)
    (synthPreimageTable m R J lookup)
    (synthProbTable D R B)
    (synthRatioTable D m B) k b j).trans
    (hostScaleUBound_le_cardinalityPoly
      (synthImageTable G m R)
      (synthPreimageTable m R J lookup)
      (synthProbTable D R B)
      (synthRatioTable D m B) k b j
      (synthImageTable_nodes_le_poly G m R)
      (synthPreimageTable_nodes_le_poly m R J lookup)
      (synthProbTable_nodes_le_poly D R B)
      (synthRatioTable_nodes_le_poly D m B))

/-! ## Part 3: Cardinality-Polynomial Rolling Table Cost & `natBits`-Free 12-Component Execution Envelope -/

/-- Explicit polynomial domination of `fullSourceRollingCost` on the synthesized primitive
tables by powers of the `natBits`-free `cardinalityHostScalePoly`. -/
theorem synth_rollingCost_le_cardinalityPoly {n κ m B R J : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (k b j : ℕ) :
    let c := fullSourceRollingCost
      (synthImageTable G m R)
      (synthPreimageTable m R J lookup)
      (synthProbTable D R B)
      (synthRatioTable D m B) k b
    let U_poly := cardinalityHostScalePoly m B R J k b j
    c.workSteps ≤ 20000 * U_poly ^ 4 ∧
    c.bitTraffic ≤ 51200200000 * U_poly ^ 8 ∧
    c.peakLiveBits ≤ 12300000000000 * U_poly ^ 8 := by
  dsimp only
  have hpoly := fullSource_bounds_le_poly_hostScaleU
    (synthImageTable G m R) (synthPreimageTable m R J lookup)
    (synthProbTable D R B) (synthRatioTable D m B) k b j
  have hU := synth_hostScaleU_le_poly (m := m) (B := B) (R := R) G lookup D k b j
  have hU4 : (hostScaleU (synthImageTable G m R) (synthPreimageTable m R J lookup)
      (synthProbTable D R B) (synthRatioTable D m B) k b j) ^ 4 ≤
      (cardinalityHostScalePoly m B R J k b j) ^ 4 :=
    Nat.pow_le_pow_left hU 4
  have hU8 : (hostScaleU (synthImageTable G m R) (synthPreimageTable m R J lookup)
      (synthProbTable D R B) (synthRatioTable D m B) k b j) ^ 8 ≤
      (cardinalityHostScalePoly m B R J k b j) ^ 8 :=
    Nat.pow_le_pow_left hU 8
  exact ⟨hpoly.2.2.2.1.trans (Nat.mul_le_mul_left 20000 hU4),
    hpoly.2.2.2.2.1.trans (Nat.mul_le_mul_left 51200200000 hU8),
    hpoly.2.2.2.2.2.1.trans (Nat.mul_le_mul_left 12300000000000 hU8)⟩

/-- Factored cardinality-polynomial bound on `slotTableNodeBound`. -/
def cardinalitySlotNodePoly (m B R J k : ℕ) : ℕ :=
  synthProbNodePoly R B + synthPreimageNodePoly m R J + synthRatioNodePoly m B +
    22 * B ^ 2 + 63 * B + 20 * (k + 2 * B) ^ 2 + 6 * (k + 2 * B) + 3 * m + 15

/-- Factored cardinality-polynomial bound on `leafArrayTableNodeBound`. -/
def cardinalityLeafArrayNodePoly (m B R J p k : ℕ) : ℕ :=
  1 + slots p * cardinalitySlotNodePoly m B R J k

/-- Factored cardinality-polynomial bound on `scannerTableNodeBound`. -/
def cardinalityScannerNodePoly (m R J : ℕ) : ℕ :=
  synthImageNodePoly m R + 1 +
    slotCard J * (synthPreimageNodePoly m R J + 3 * m + 4 + 3 * J)

/-- Factored cardinality-polynomial bound on the physical cleanup layout width `L`. -/
def cardinalityCleanupWidthPoly (m B R J p k b : ℕ) : ℕ :=
  let w := massWidth (k + 1) p
  (2 * w + (256 * b * (w + b + 3) ^ 2 + 10 * w + 65 * b + 65) + 16 * b + 19) +
    (bankWidth (k + 1) p + RegisteredScanChooser.nodeCount (k + 1) p) +
    (m + cardinalityLeafArrayNodePoly m B R J p k) +
    (m + (synthPreimageNodePoly m R J + cardinalityScannerNodePoly m R J))

/-- Factored cardinality-polynomial bound on the partial-cleanup gate-word length `W'.length`. -/
def cardinalityWordGatePoly (m B R J p k b : ℕ) : ℕ :=
  2 * (30 * cardinalityLeafArrayNodePoly m B R J p k +
      slots p * (k + 1)) +
    (p + 1) * RegisteredScanDepth.stageGateBound (k + 1) p b + 2 * p +
    (30 * (synthPreimageNodePoly m R J + cardinalityScannerNodePoly m R J) + 2 * m + J)

/-- Closed-form `natBits`-free polynomial bound on `budgetBits W' ws V j`. -/
def cardinalityDriverBudgetPoly (m B R J p k b j : ℕ) : ℕ :=
  let L_poly := cardinalityCleanupWidthPoly m B R J p k b
  let G_poly := cardinalityWordGatePoly m B R J p k b
  (G_poly + 3 * m) * (7 + 2 * (2 * L_poly + 1)) +
    R * (1 + (2 * L_poly + 1)) +
    (2 * L_poly + 1) + (2 * j + 1) + 16

/-- Closed-form `natBits`-free polynomial bound on `RegisteredScanInitialEmit.budget W' ws V j`. -/
def cardinalityInitialEmitBudgetPoly (m B R J p k b j : ℕ) : ℕ :=
  let G_poly := cardinalityWordGatePoly m B R J p k b
  3 * cardinalityDriverBudgetPoly m B R J p k b j +
    45 * (G_poly + 3 * m) + 28 * R + 110

/-- Closed-form `natBits`-free polynomial bound on the cumulative controller step count `k₀ + totalSteps`. -/
def cardinalityMaxControllerStepsPoly (m B R J p k b j : ℕ) : ℕ :=
  j * (cardinalityWordGatePoly m B R J p k b + 3 * m + 4 * R + 4) + 2

/-- Closed-form `natBits`-free 12-component total execution complexity envelope. -/
def cardinalityExecutionPolyEnvelope (m B R J C_init C_loop p k b j : ℕ) : TotalExecutionLedger :=
  let G_poly := cardinalityWordGatePoly m B R J p k b
  let B_emit := cardinalityInitialEmitBudgetPoly m B R J p k b j
  let B_loop := cardinalityDriverBudgetPoly m B R J p k b j
  let S_ctrl := cardinalityMaxControllerStepsPoly m B R J p k b j
  { descriptorBits := cardinalityDescriptorBillPoly m B R J
    hostScale := cardinalityHostScalePoly m B R J k b j
    layoutWidth := cardinalityCleanupWidthPoly m B R J p k b
    wordGates := G_poly
    initialEmitBudgetBits := B_emit
    driverLoopBudgetBits := B_loop
    initialEmitTM0Steps := C_init * S_ctrl * B_emit ^ 12
    transcriptControllerSteps := S_ctrl
    transcriptTM0Steps := C_loop * S_ctrl * B_loop ^ 3
    quantumQueries := 0
    quantumGates := j * (G_poly + R + 3 * m)
    quantumMeasurements := j * R }

theorem slotTableNodeBound_le_cardinalityPoly {m B R J : ℕ}
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k : ℕ)
    (hPre : preT.nodes ≤ synthPreimageNodePoly m R J)
    (hProb : probT.nodes ≤ synthProbNodePoly R B)
    (hRatio : ratioT.nodes ≤ synthRatioNodePoly m B) :
    slotTableNodeBound preT probT ratioT k ≤
      cardinalitySlotNodePoly m B R J k := by
  dsimp only [slotTableNodeBound, cardinalitySlotNodePoly]
  omega

theorem leafArrayTableNodeBound_le_cardinalityPoly {m B R J : ℕ}
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (p k : ℕ)
    (hPre : preT.nodes ≤ synthPreimageNodePoly m R J)
    (hProb : probT.nodes ≤ synthProbNodePoly R B)
    (hRatio : ratioT.nodes ≤ synthRatioNodePoly m B) :
    leafArrayTableNodeBound preT probT ratioT p k ≤
      cardinalityLeafArrayNodePoly m B R J p k := by
  have hs := slotTableNodeBound_le_cardinalityPoly preT probT ratioT k hPre hProb hRatio
  have hmul := Nat.mul_le_mul_left (slots p) hs
  dsimp only [leafArrayTableNodeBound, cardinalityLeafArrayNodePoly]
  omega

theorem scannerTableNodeBound_le_cardinalityPoly {m R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (hImg : imageT.nodes ≤ synthImageNodePoly m R)
    (hPre : preT.nodes ≤ synthPreimageNodePoly m R J) :
    scannerTableNodeBound imageT preT ≤
      cardinalityScannerNodePoly m R J := by
  have hmul :
      2 ^ J * (preT.nodes + 3 * m + 4 + 3 * J) ≤
        slotCard J * (synthPreimageNodePoly m R J + 3 * m + 4 + 3 * J) := by
    dsimp only [slotCard]
    exact Nat.mul_le_mul_left (2 ^ J) (by omega)
  dsimp only [scannerTableNodeBound, cardinalityScannerNodePoly]
  omega

theorem primitiveCleanupWidthBound_le_cardinalityPoly {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (p k b : ℕ)
    (hImg : imageT.nodes ≤ synthImageNodePoly m R)
    (hPre : preT.nodes ≤ synthPreimageNodePoly m R J)
    (hProb : probT.nodes ≤ synthProbNodePoly R B)
    (hRatio : ratioT.nodes ≤ synthRatioNodePoly m B) :
    primitiveCleanupWidthBound imageT preT probT ratioT p k b ≤
      cardinalityCleanupWidthPoly m B R J p k b := by
  have hleaf := leafArrayTableNodeBound_le_cardinalityPoly preT probT ratioT p k hPre hProb hRatio
  have hscan := scannerTableNodeBound_le_cardinalityPoly imageT preT hImg hPre
  dsimp only [primitiveCleanupWidthBound, cardinalityCleanupWidthPoly]
  omega

theorem primitiveWordGateBound_le_cardinalityPoly {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (p k b : ℕ)
    (hImg : imageT.nodes ≤ synthImageNodePoly m R)
    (hPre : preT.nodes ≤ synthPreimageNodePoly m R J)
    (hProb : probT.nodes ≤ synthProbNodePoly R B)
    (hRatio : ratioT.nodes ≤ synthRatioNodePoly m B) :
    primitiveWordGateBound imageT preT probT ratioT p k b ≤
      cardinalityWordGatePoly m B R J p k b := by
  have hleaf := leafArrayTableNodeBound_le_cardinalityPoly preT probT ratioT p k hPre hProb hRatio
  have hscan := scannerTableNodeBound_le_cardinalityPoly imageT preT hImg hPre
  dsimp only [primitiveWordGateBound, cardinalityWordGatePoly]
  omega

theorem primitiveDriverBudgetBitsBound_le_cardinalityPoly {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (p k b j : ℕ)
    (hImg : imageT.nodes ≤ synthImageNodePoly m R)
    (hPre : preT.nodes ≤ synthPreimageNodePoly m R J)
    (hProb : probT.nodes ≤ synthProbNodePoly R B)
    (hRatio : ratioT.nodes ≤ synthRatioNodePoly m B) :
    primitiveDriverBudgetBitsBound imageT preT probT ratioT p k b j ≤
      cardinalityDriverBudgetPoly m B R J p k b j := by
  have hL := primitiveCleanupWidthBound_le_cardinalityPoly imageT preT probT ratioT p k b
    hImg hPre hProb hRatio
  have hG := primitiveWordGateBound_le_cardinalityPoly imageT preT probT ratioT p k b
    hImg hPre hProb hRatio
  have hL_bits := (RegisteredScanDriverLoopStorage.field_mono hL).trans
    (natBits_length_le (cardinalityCleanupWidthPoly m B R J p k b))
  have hj_bits := natBits_length_le j
  have hmul1 :
      (primitiveWordGateBound imageT preT probT ratioT p k b + 3 * m) *
        (7 + 2 * (natBits (primitiveCleanupWidthBound imageT preT probT ratioT p k b)).length) ≤
        (cardinalityWordGatePoly m B R J p k b + 3 * m) *
          (7 + 2 * (2 * cardinalityCleanupWidthPoly m B R J p k b + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hmul2 :
      R * (1 + (natBits (primitiveCleanupWidthBound imageT preT probT ratioT p k b)).length) ≤
        R * (1 + (2 * cardinalityCleanupWidthPoly m B R J p k b + 1)) :=
    Nat.mul_le_mul_left R (by omega)
  dsimp only [primitiveDriverBudgetBitsBound, cardinalityDriverBudgetPoly]
  omega

theorem primitiveInitialEmitBudgetBound_le_cardinalityPoly {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (p k b j : ℕ)
    (hImg : imageT.nodes ≤ synthImageNodePoly m R)
    (hPre : preT.nodes ≤ synthPreimageNodePoly m R J)
    (hProb : probT.nodes ≤ synthProbNodePoly R B)
    (hRatio : ratioT.nodes ≤ synthRatioNodePoly m B) :
    primitiveInitialEmitBudgetBound imageT preT probT ratioT p k b j ≤
      cardinalityInitialEmitBudgetPoly m B R J p k b j := by
  have hD := primitiveDriverBudgetBitsBound_le_cardinalityPoly imageT preT probT ratioT p k b j
    hImg hPre hProb hRatio
  have hG := primitiveWordGateBound_le_cardinalityPoly imageT preT probT ratioT p k b
    hImg hPre hProb hRatio
  dsimp only [primitiveInitialEmitBudgetBound, cardinalityInitialEmitBudgetPoly]
  omega

theorem maxControllerStepsBound_le_cardinalityPoly {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (p k b j : ℕ)
    (hImg : imageT.nodes ≤ synthImageNodePoly m R)
    (hPre : preT.nodes ≤ synthPreimageNodePoly m R J)
    (hProb : probT.nodes ≤ synthProbNodePoly R B)
    (hRatio : ratioT.nodes ≤ synthRatioNodePoly m B) :
    maxControllerStepsBound imageT preT probT ratioT p k b j ≤
      cardinalityMaxControllerStepsPoly m B R J p k b j := by
  have hG := primitiveWordGateBound_le_cardinalityPoly imageT preT probT ratioT p k b
    hImg hPre hProb hRatio
  have hmul :
      j * (primitiveWordGateBound imageT preT probT ratioT p k b + 3 * m + 4 * R + 4) ≤
        j * (cardinalityWordGatePoly m B R J p k b + 3 * m + 4 * R + 4) :=
    Nat.mul_le_mul_left j (by omega)
  dsimp only [maxControllerStepsBound, cardinalityMaxControllerStepsPoly]
  omega

/-- Componentwise domination of `primitiveExecutionEnvelope` on the synthesized primitive
tables by the `natBits`-free `cardinalityExecutionPolyEnvelope`. -/
theorem synth_primitiveExecutionEnvelope_le_cardinalityPoly {n κ m B R J : ℕ}
    {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop p k b j : ℕ) :
    TotalExecutionLedger.Le
      (primitiveExecutionEnvelope
        (synthImageTable G m R)
        (synthPreimageTable m R J lookup)
        (synthProbTable D R B)
        (synthRatioTable D m B)
        C_init C_loop p k b j)
      (cardinalityExecutionPolyEnvelope m B R J C_init C_loop p k b j) := by
  have hImg := synthImageTable_nodes_le_poly G m R
  have hPre := synthPreimageTable_nodes_le_poly m R J lookup
  have hProb := synthProbTable_nodes_le_poly D R B
  have hRatio := synthRatioTable_nodes_le_poly D m B
  have hD := primitiveDescriptorBillBound_le_cardinalityPoly
    (synthImageTable G m R) (synthPreimageTable m R J lookup)
    (synthProbTable D R B) (synthRatioTable D m B) hImg hPre hProb hRatio
  have hU := hostScaleUBound_le_cardinalityPoly
    (synthImageTable G m R) (synthPreimageTable m R J lookup)
    (synthProbTable D R B) (synthRatioTable D m B) k b j hImg hPre hProb hRatio
  have hL := primitiveCleanupWidthBound_le_cardinalityPoly
    (synthImageTable G m R) (synthPreimageTable m R J lookup)
    (synthProbTable D R B) (synthRatioTable D m B) p k b hImg hPre hProb hRatio
  have hG := primitiveWordGateBound_le_cardinalityPoly
    (synthImageTable G m R) (synthPreimageTable m R J lookup)
    (synthProbTable D R B) (synthRatioTable D m B) p k b hImg hPre hProb hRatio
  have hBemit := primitiveInitialEmitBudgetBound_le_cardinalityPoly
    (synthImageTable G m R) (synthPreimageTable m R J lookup)
    (synthProbTable D R B) (synthRatioTable D m B) p k b j hImg hPre hProb hRatio
  have hBloop := primitiveDriverBudgetBitsBound_le_cardinalityPoly
    (synthImageTable G m R) (synthPreimageTable m R J lookup)
    (synthProbTable D R B) (synthRatioTable D m B) p k b j hImg hPre hProb hRatio
  have hSctrl := maxControllerStepsBound_le_cardinalityPoly
    (synthImageTable G m R) (synthPreimageTable m R J lookup)
    (synthProbTable D R B) (synthRatioTable D m B) p k b j hImg hPre hProb hRatio
  refine ⟨hD, hU, hL, hG, hBemit, hBloop,
    Nat.mul_le_mul (Nat.mul_le_mul_left C_init hSctrl) (Nat.pow_le_pow_left hBemit 12),
    hSctrl,
    Nat.mul_le_mul (Nat.mul_le_mul_left C_loop hSctrl) (Nat.pow_le_pow_left hBloop 3),
    Nat.le_refl 0,
    Nat.mul_le_mul_left j (by omega),
    Nat.le_refl (j * R)⟩

private theorem externalStepRunsBounded_mono {N : ℕ} {qG qM : ℕ}
    {MG : TM0.Machine Symbol (Fin (qG + 1))}
    {MM : TM0.Machine Symbol (Fin (qM + 1))}
    {C B₁ B₂ : ℕ} {W : List FiniteGateCode} {ws : List (Fin N)}
    {V : List FiniteGateCode}
    {ev₁ : Event N} {st₁ : State N} {fb : Option (Fin 2)}
    {k : ℕ} {ev₂ : Event N} {st₂ : State N}
    (h : ExternalStepRunsBounded MG MM C B₁ W ws V ev₁ st₁ fb k ev₂ st₂)
    (hB : B₁ ≤ B₂) :
    ExternalStepRunsBounded MG MM C B₂ W ws V ev₁ st₁ fb k ev₂ st₂ := by
  have hle : C * k * B₁ ^ 3 ≤ C * k * B₂ ^ 3 :=
    Nat.mul_le_mul_left (C * k) (Nat.pow_le_pow_left hB 3)
  cases ev₁ with
  | silent => exact h
  | finish => exact h
  | gate g =>
    cases st₁ with
    | pending _ _ => exact h
    | finished => exact h
    | running ts =>
      cases fb with
      | some _ => exact h
      | none =>
        dsimp only [ExternalStepRunsBounded] at h ⊢
        exact runs_mono h hle hle
  | measure w =>
    cases st₁ with
    | running _ => exact h
    | finished => exact h
    | pending w' tasks =>
      rcases tasks with _ | ⟨t, ts⟩
      · exact h
      · cases t with
        | word _ => exact h
        | «repeat» _ => exact h
        | erase rest =>
          cases fb with
          | none => exact h
          | some o =>
            dsimp only [ExternalStepRunsBounded] at h ⊢
            exact runs_mono h hle hle

private theorem externalTranscriptRunsBounded_mono {N : ℕ} {qG qM : ℕ}
    {MG : TM0.Machine Symbol (Fin (qG + 1))}
    {MM : TM0.Machine Symbol (Fin (qM + 1))}
    {C B₁ B₂ : ℕ} {W : List FiniteGateCode} {ws : List (Fin N)}
    {V : List FiniteGateCode} {j : ℕ}
    {ev₁ : Event N} {st₁ : State N} {fbs : List (Option (Fin 2))}
    {total : ℕ} {ev₂ : Event N} {st₂ : State N}
    (h : ExternalTranscriptRunsBounded MG MM C B₁ W ws V j ev₁ st₁ fbs total ev₂ st₂)
    (hB : B₁ ≤ B₂) :
    ExternalTranscriptRunsBounded MG MM C B₂ W ws V j ev₁ st₁ fbs total ev₂ st₂ := by
  induction h with
  | nil ev st hfuel => exact .nil ev st hfuel
  | cons hstep hfuel hrun _ ih =>
    exact .cons hstep hfuel (externalStepRunsBounded_mono hrun hB) ih

/-- Master Cardinality-Polynomial Total Execution Endpoint:
There exist fixed universal raw TM0 machines `(M_init, ML, MG, MM)` with constants
`C_init, C_loop > 0` such that for any finite classical coupling source `(G, lookup, D)`
fitting in `(m, B, R, J)` bit-widths, any `FirstEvent` and `ExternalTranscript`, and any
quantum trace `tr ∈ observedTraces 1 prog ψ` of the synthesized table-lowered program,
the realized 12-component execution ledger is bounded by the `natBits`-free
`cardinalityExecutionPolyEnvelope m B R J C_init C_loop p k b j`, and all raw TM0 steps,
rolling-table construction costs, and transcript segments execute within that envelope. -/
theorem cardinality_polynomial_total_execution_endpoint :
    ∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop ∧
      ∀ {n κ m B R J p : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S κ)
        (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
        (D : GrandNumericalFields n κ)
        (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
        (_hN : n ≤ 2 ^ m) (_hR : κ ≤ 2 ^ R)
        (_hprob_lt : ∀ r : Fin κ, (D.probability r).1 < 2 ^ B ∧ (D.probability r).2 < 2 ^ B)
        (_hratio_lt : ∀ x a : Fin n, (D.ratio x a).1 < 2 ^ B ∧ (D.ratio x a).2 < 2 ^ B)
        (j : ℕ)
        {k₀ totalSteps : ℕ} {ev₀ evFinal st₀ stFinal}
        {fbs : List (Option (Fin 2))} {ψ tr},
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
        let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes
          (GrandDAGScan.block image pre).nodes
        let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let ws := GrandObserved.seedWires e
        let V := GrandReturned.swapWord e
        let prog := repeatedProgramFromTables κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let env := cardinalityExecutionPolyEnvelope m B R J C_init C_loop p k b j
        let c_roll := fullSourceRollingCost imageT preT probT ratioT k b
        let U_poly := cardinalityHostScalePoly m B R J k b j
        FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
        ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
        tr ∈ observedTraces 1 prog ψ →
        GrandDAGScan.MatchesLookup G lookup image pre ∧
        GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio = D ∧
        c_roll.workSteps ≤ 20000 * U_poly ^ 4 ∧
        c_roll.bitTraffic ≤ 51200200000 * U_poly ^ 8 ∧
        c_roll.peakLiveBits ≤ 12300000000000 * U_poly ^ 8 ∧
        (actualExecutionLedger κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr).Le env ∧
        Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
          (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
          env.initialEmitTM0Steps env.initialEmitTM0Steps ∧
        Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
          (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
          (C_loop * k₀ * env.driverLoopBudgetBits ^ 3)
          (C_loop * k₀ * env.driverLoopBudgetBits ^ 3) ∧
        ExternalTranscriptRunsBounded MG MM C_loop env.driverLoopBudgetBits
          W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
        RegisteredScanControllerStorage.Shape W' ws V j stFinal ∧
        (∃ executedRepeats : ℕ,
          executedRepeats + stateRepeatFuel stFinal = j ∧
          (evFinal = .finish → executedRepeats = j)) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, hMain⟩ := total_host_and_quantum_execution_endpoint
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, ?_⟩
  intro n κ m B R J p S G lookup D k hB hcap b hb hN hR hprob_lt hratio_lt j
    k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr
  dsimp only
  intro h₀ htr htrace
  have hsynth := universal_source_table_synthesis G lookup D hN hR hprob_lt hratio_lt
  have hroll := synth_rollingCost_le_cardinalityPoly (m := m) (B := B) (R := R) G lookup D k b j
  obtain ⟨hLe_prim, hRunInit, hRunML, hTrBounded, hShape, hExecRep⟩ :=
    hMain κ
      (synthImageTable G m R) (synthImageBlock G m R)
      (synthPreimageTable m R J lookup) (synthPreimageBlock m R J lookup)
      (synthProbTable D R B) (synthProbBlock D R B)
      (synthRatioTable D m B) (synthRatioBlock D m B)
      k hB hcap b hb
      (matches_synthImageTable G m R)
      (matches_synthPreimageTable m R J lookup)
      (matches_synthProbTable D R B)
      (matches_synthRatioTable D m B)
      j h₀ htr htrace
  have hEnv_le := synth_primitiveExecutionEnvelope_le_cardinalityPoly (m := m) (B := B) (R := R)
    G lookup D C_init C_loop p k b j
  have hLe_poly := TotalExecutionLedger.Le.trans hLe_prim hEnv_le
  have hInitSteps_le := hEnv_le.2.2.2.2.2.2.1
  have hLoopBits_le := hEnv_le.2.2.2.2.2.1
  have hMLSteps_le :
      C_loop * k₀ *
        (primitiveExecutionEnvelope
          (synthImageTable G m R) (synthPreimageTable m R J lookup)
          (synthProbTable D R B) (synthRatioTable D m B) C_init C_loop p k b j).driverLoopBudgetBits ^ 3 ≤
      C_loop * k₀ * (cardinalityExecutionPolyEnvelope m B R J C_init C_loop p k b j).driverLoopBudgetBits ^ 3 :=
    Nat.mul_le_mul_left (C_loop * k₀) (Nat.pow_le_pow_left hLoopBits_le 3)
  exact ⟨hsynth.2.2.2.2.1,
    hsynth.2.2.2.2.2.1,
    hroll.1,
    hroll.2.1,
    hroll.2.2,
    hLe_poly,
    runs_mono hRunInit hInitSteps_le hInitSteps_le,
    runs_mono hRunML hMLSteps_le hMLSteps_le,
    externalTranscriptRunsBounded_mono hTrBounded hLoopBits_le,
    hShape,
    hExecRep⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCardinalityPolynomialSynthesis

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
export GrandDAGCardinalityPolynomialSynthesis
  (stateCard seedCard slotCard
   stateCard_pos seedCard_pos slotCard_pos stateCard_sq_pos stateCard_le_sq
   synthImageNodePoly synthPreimageNodePoly synthProbNodePoly synthRatioNodePoly
   synthImageNodePoly_eq synthPreimageNodePoly_eq
   synthProbNodePoly_eq synthRatioNodePoly_eq
   synthImageTable_nodes_le_poly synthPreimageTable_nodes_le_poly
   synthProbTable_nodes_le_poly synthRatioTable_nodes_le_poly
   uniformTableNodeEnvelope uniformTableDimEnvelope
   synthImageNodePoly_le_uniform synthPreimageNodePoly_le_uniform
   synthProbNodePoly_le_uniform synthRatioNodePoly_le_uniform
   cardinalityDescriptorBillPoly cardinalityHostScalePoly
   primitiveDescriptorBillBound_le_cardinalityPoly hostScaleUBound_le_cardinalityPoly
   synth_primitiveDescriptorBill_le_poly synth_hostScaleU_le_poly
   synth_rollingCost_le_cardinalityPoly
   cardinalitySlotNodePoly cardinalityLeafArrayNodePoly
   cardinalityScannerNodePoly cardinalityCleanupWidthPoly
   cardinalityWordGatePoly cardinalityDriverBudgetPoly
   cardinalityInitialEmitBudgetPoly cardinalityMaxControllerStepsPoly
   cardinalityExecutionPolyEnvelope
   slotTableNodeBound_le_cardinalityPoly leafArrayTableNodeBound_le_cardinalityPoly
   scannerTableNodeBound_le_cardinalityPoly primitiveCleanupWidthBound_le_cardinalityPoly
   primitiveWordGateBound_le_cardinalityPoly primitiveDriverBudgetBitsBound_le_cardinalityPoly
   primitiveInitialEmitBudgetBound_le_cardinalityPoly maxControllerStepsBound_le_cardinalityPoly
   synth_primitiveExecutionEnvelope_le_cardinalityPoly
   cardinality_polynomial_total_execution_endpoint)
end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCardinalityPolynomialSynthesis
  (stateCard seedCard slotCard
   stateCard_pos seedCard_pos slotCard_pos stateCard_sq_pos stateCard_le_sq
   synthImageNodePoly synthPreimageNodePoly synthProbNodePoly synthRatioNodePoly
   synthImageNodePoly_eq synthPreimageNodePoly_eq
   synthProbNodePoly_eq synthRatioNodePoly_eq
   synthImageTable_nodes_le_poly synthPreimageTable_nodes_le_poly
   synthProbTable_nodes_le_poly synthRatioTable_nodes_le_poly
   uniformTableNodeEnvelope uniformTableDimEnvelope
   synthImageNodePoly_le_uniform synthPreimageNodePoly_le_uniform
   synthProbNodePoly_le_uniform synthRatioNodePoly_le_uniform
   cardinalityDescriptorBillPoly cardinalityHostScalePoly
   primitiveDescriptorBillBound_le_cardinalityPoly hostScaleUBound_le_cardinalityPoly
   synth_primitiveDescriptorBill_le_poly synth_hostScaleU_le_poly
   synth_rollingCost_le_cardinalityPoly
   cardinalitySlotNodePoly cardinalityLeafArrayNodePoly
   cardinalityScannerNodePoly cardinalityCleanupWidthPoly
   cardinalityWordGatePoly cardinalityDriverBudgetPoly
   cardinalityInitialEmitBudgetPoly cardinalityMaxControllerStepsPoly
   cardinalityExecutionPolyEnvelope
   slotTableNodeBound_le_cardinalityPoly leafArrayTableNodeBound_le_cardinalityPoly
   scannerTableNodeBound_le_cardinalityPoly primitiveCleanupWidthBound_le_cardinalityPoly
   primitiveWordGateBound_le_cardinalityPoly primitiveDriverBudgetBitsBound_le_cardinalityPoly
   primitiveInitialEmitBudgetBound_le_cardinalityPoly maxControllerStepsBound_le_cardinalityPoly
   synth_primitiveExecutionEnvelope_le_cardinalityPoly
   cardinality_polynomial_total_execution_endpoint)
end QuantumAlgorithmResearch.CouplingCPCharacterization
