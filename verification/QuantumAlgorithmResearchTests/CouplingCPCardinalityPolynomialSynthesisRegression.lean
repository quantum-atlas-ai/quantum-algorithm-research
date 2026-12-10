import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCardinalityPolynomialSynthesis
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Strict regression tests for `GrandDAGCardinalityPolynomialSynthesis`:
`#check` assertions, concrete numerical evaluations via `decide`,
domination checks on the factored cardinality-polynomial bounds and
`cardinalityExecutionPolyEnvelope`, and axiom checks. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace Tests.CouplingCPCardinalityPolynomialSynthesis
open Matrix Turing

open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingCost
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCardinalityPolynomialSynthesis
open GrandDAGScan GrandObserved
open RegisteredScanMass RegisteredScanCleanupLayout
open RegisteredScanController RegisteredScanFiniteSourcePlan
open RegisteredScanExternalEventStep RegisteredScanExternalTranscript
open RegisteredScanPrimitiveTableBudget GrandDAGTableHostBill
open GrandDAGLookupTableSynthesis GrandDAGTotalHostComplexity
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

-- `#check` assertions on all main declarations
#check @stateCard
#check @seedCard
#check @slotCard
#check @stateCard_pos
#check @seedCard_pos
#check @slotCard_pos
#check @synthImageNodePoly
#check @synthPreimageNodePoly
#check @synthProbNodePoly
#check @synthRatioNodePoly
#check @synthImageNodePoly_eq
#check @synthPreimageNodePoly_eq
#check @synthProbNodePoly_eq
#check @synthRatioNodePoly_eq
#check @synthImageTable_nodes_le_poly
#check @synthPreimageTable_nodes_le_poly
#check @synthProbTable_nodes_le_poly
#check @synthRatioTable_nodes_le_poly
#check @uniformTableNodeEnvelope
#check @uniformTableDimEnvelope
#check @synthImageNodePoly_le_uniform
#check @synthPreimageNodePoly_le_uniform
#check @synthProbNodePoly_le_uniform
#check @synthRatioNodePoly_le_uniform
#check @cardinalityDescriptorBillPoly
#check @cardinalityHostScalePoly
#check @synth_primitiveDescriptorBill_le_poly
#check @synth_hostScaleU_le_poly
#check @synth_rollingCost_le_cardinalityPoly
#check @cardinalitySlotNodePoly
#check @cardinalityLeafArrayNodePoly
#check @cardinalityScannerNodePoly
#check @cardinalityCleanupWidthPoly
#check @cardinalityWordGatePoly
#check @cardinalityDriverBudgetPoly
#check @cardinalityInitialEmitBudgetPoly
#check @cardinalityMaxControllerStepsPoly
#check @cardinalityExecutionPolyEnvelope
#check @synth_primitiveExecutionEnvelope_le_cardinalityPoly
#check @cardinality_polynomial_total_execution_endpoint

-- Concrete numerical evaluation checks at `(m, B, R, J) = (1, 1, 1, 1)`
example :
    stateCard 1 = 2 ∧
    seedCard 1 = 2 ∧
    slotCard 1 = 2 ∧
    synthImageNodePoly 1 1 = 20 ∧
    synthPreimageNodePoly 1 1 1 = 64 ∧
    synthProbNodePoly 1 1 = 16 ∧
    synthRatioNodePoly 1 1 = 32 ∧
    uniformTableNodeEnvelope 1 1 1 1 = 224 ∧
    uniformTableDimEnvelope 1 1 1 1 = 231 ∧
    0 < cardinalityDescriptorBillPoly 1 1 1 1 ∧
    2 < cardinalityHostScalePoly 1 1 1 1 1 1 1 ∧
    (cardinalityExecutionPolyEnvelope 1 1 1 1 2 3 1 1 1 0).quantumQueries = 0 ∧
    (cardinalityExecutionPolyEnvelope 1 1 1 1 2 3 1 1 1 0).quantumGates = 0 ∧
    (cardinalityExecutionPolyEnvelope 1 1 1 1 2 3 1 1 1 0).quantumMeasurements = 0 ∧
    (cardinalityExecutionPolyEnvelope 1 1 1 1 2 3 1 1 1 0).transcriptControllerSteps = 2 := by
  decide

-- Domination checks on synthesized tables and `cardinalityExecutionPolyEnvelope`
example {n κ m B R J : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop p k b j : ℕ) :
    (synthImageTable G m R).nodes ≤ synthImageNodePoly m R ∧
    (synthPreimageTable m R J lookup).nodes ≤ synthPreimageNodePoly m R J ∧
    (synthProbTable D R B).nodes ≤ synthProbNodePoly R B ∧
    (synthRatioTable D m B).nodes ≤ synthRatioNodePoly m B ∧
    primitiveDescriptorBill (synthImageTable G m R) (synthPreimageTable m R J lookup)
      (synthProbTable D R B) (synthRatioTable D m B) ≤
      cardinalityDescriptorBillPoly m B R J ∧
    hostScaleU (synthImageTable G m R) (synthPreimageTable m R J lookup)
      (synthProbTable D R B) (synthRatioTable D m B) k b j ≤
      cardinalityHostScalePoly m B R J k b j ∧
    TotalExecutionLedger.Le
      (primitiveExecutionEnvelope (synthImageTable G m R) (synthPreimageTable m R J lookup)
        (synthProbTable D R B) (synthRatioTable D m B) C_init C_loop p k b j)
      (cardinalityExecutionPolyEnvelope m B R J C_init C_loop p k b j) :=
  ⟨synthImageTable_nodes_le_poly G m R,
   synthPreimageTable_nodes_le_poly m R J lookup,
   synthProbTable_nodes_le_poly D R B,
   synthRatioTable_nodes_le_poly D m B,
   synth_primitiveDescriptorBill_le_poly G lookup D,
   synth_hostScaleU_le_poly G lookup D k b j,
   synth_primitiveExecutionEnvelope_le_cardinalityPoly G lookup D C_init C_loop p k b j⟩

-- Master endpoint machine witness check
example :
    (∃ (q_init : ℕ) (_ : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
       (qL : ℕ) (_ : TM0.Machine Symbol (Fin (qL + 1)))
       (qG : ℕ) (_ : TM0.Machine Symbol (Fin (qG + 1)))
       (qM : ℕ) (_ : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
       0 < C_init ∧ 0 < C_loop) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hC_init, hC_loop, _⟩ :=
    cardinality_polynomial_total_execution_endpoint
  exact ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hC_init, hC_loop⟩

#print axioms stateCard
#print axioms seedCard
#print axioms slotCard
#print axioms synthImageNodePoly
#print axioms synthPreimageNodePoly
#print axioms synthProbNodePoly
#print axioms synthRatioNodePoly
#print axioms synthImageTable_nodes_le_poly
#print axioms synthPreimageTable_nodes_le_poly
#print axioms synthProbTable_nodes_le_poly
#print axioms synthRatioTable_nodes_le_poly
#print axioms uniformTableNodeEnvelope
#print axioms uniformTableDimEnvelope
#print axioms cardinalityDescriptorBillPoly
#print axioms cardinalityHostScalePoly
#print axioms synth_primitiveDescriptorBill_le_poly
#print axioms synth_hostScaleU_le_poly
#print axioms synth_rollingCost_le_cardinalityPoly
#print axioms cardinalityExecutionPolyEnvelope
#print axioms synth_primitiveExecutionEnvelope_le_cardinalityPoly
#print axioms cardinality_polynomial_total_execution_endpoint

end Tests.CouplingCPCardinalityPolynomialSynthesis
