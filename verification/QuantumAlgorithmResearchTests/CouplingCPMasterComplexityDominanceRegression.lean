import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGMasterComplexityDominance
set_option backward.isDefEq.respectTransparency false
/-! Strict regression tests for `GrandDAGMasterComplexityDominance`:
`#check` assertions, concrete numerical evaluations via `decide`,
multi-step `TotalExecutionLedger.Le` transitivity checks, and axiom checks. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace Tests.CouplingCPMasterComplexityDominance
open Matrix Turing

open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGMasterComplexityDominance
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGUniversalHostAndTableSynthesis
open GrandDAGScan GrandObserved
open RegisteredScanMass RegisteredScanCleanupLayout
open RegisteredScanController RegisteredScanFiniteSourcePlan
open RegisteredScanExternalEventStep RegisteredScanExternalTranscript
open RegisteredScanPrimitiveTableBudget GrandDAGTableHostBill
open GrandDAGLookupTableSynthesis GrandDAGTotalHostComplexity
open GrandDAGCardinalityPolynomialSynthesis RegisteredScanPrecisionToComplexity
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

-- `#check` assertions on all main declarations
#check @TotalExecutionLedger.Le.trans3
#check @TotalExecutionLedger.Le.trans4
#check @synthImageNodeBound_eq_poly
#check @synthPreimageNodeBound_eq_poly
#check @synthProbNodeBound_eq_poly
#check @synthRatioNodeBound_eq_poly
#check @universalSlotTableNodeBound_eq_poly
#check @universalLeafArrayTableNodeBound_eq_poly
#check @universalScannerTableNodeBound_eq_poly
#check @universalCleanupWidthBound_eq_poly
#check @universalWordGateBound_eq_poly
#check @universalMaxControllerStepsBound_eq_poly
#check @universalPrimitiveDescriptorBillBound_le_poly
#check @universalHostScaleUBound_le_poly
#check @universalDriverBudgetBitsBound_le_poly
#check @universalInitialEmitBudgetBound_le_poly
#check @universalExecutionEnvelope_le_cardinalityPoly
#check @actualExecutionLedger_le_primitive
#check @master_four_level_ledger_hierarchy
#check @precisionToUniversalEnvelope
#check @precisionToCardinalityPolyEnvelope
#check @precision_envelope_three_level_chain

-- Concrete numerical evaluation checks at `(m, B, R, J) = (1, 1, 1, 1)`
example :
    synthImageNodeBound 1 1 = synthImageNodePoly 1 1 ∧
    synthPreimageNodeBound 1 1 1 = synthPreimageNodePoly 1 1 1 ∧
    synthProbNodeBound 1 1 = synthProbNodePoly 1 1 ∧
    synthRatioNodeBound 1 1 = synthRatioNodePoly 1 1 ∧
    universalSlotTableNodeBound 1 1 1 1 1 = cardinalitySlotNodePoly 1 1 1 1 1 ∧
    universalLeafArrayTableNodeBound 1 1 1 1 1 1 = cardinalityLeafArrayNodePoly 1 1 1 1 1 1 ∧
    universalScannerTableNodeBound 1 1 1 = cardinalityScannerNodePoly 1 1 1 ∧
    universalCleanupWidthBound 1 1 1 1 1 1 1 = cardinalityCleanupWidthPoly 1 1 1 1 1 1 1 ∧
    universalWordGateBound 1 1 1 1 1 1 1 = cardinalityWordGatePoly 1 1 1 1 1 1 1 ∧
    universalMaxControllerStepsBound 1 1 1 1 1 1 1 1 = cardinalityMaxControllerStepsPoly 1 1 1 1 1 1 1 1 ∧
    universalPrimitiveDescriptorBillBound 1 1 1 1 ≤ cardinalityDescriptorBillPoly 1 1 1 1 ∧
    universalHostScaleUBound 1 1 1 1 1 1 1 ≤ cardinalityHostScalePoly 1 1 1 1 1 1 1 ∧
    (precisionToUniversalEnvelope 1 1 1 1 2 3 1 1 1 1 1 1 0).quantumQueries = 0 ∧
    (precisionToCardinalityPolyEnvelope 1 1 1 1 2 3 1 1 1 1 1 1 0).quantumQueries = 0 := by
  decide

-- 3-step and 4-step transitivity checks
example (L₁ L₂ L₃ L₄ L₅ : TotalExecutionLedger)
    (h₁₂ : L₁.Le L₂) (h₂₃ : L₂.Le L₃) (h₃₄ : L₃.Le L₄) (h₄₅ : L₄.Le L₅) :
    L₁.Le L₄ ∧ L₁.Le L₅ :=
  ⟨TotalExecutionLedger.Le.trans3 h₁₂ h₂₃ h₃₄,
   TotalExecutionLedger.Le.trans4 h₁₂ h₂₃ h₃₄ h₄₅⟩

-- Three-level precision envelope chain check
example {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop p k b r_step N_ε B_c K_sched : ℕ) :
    (precisionToComplexityEnvelope m B R J G lookup D C_init C_loop p k b r_step N_ε B_c K_sched).Le
      (precisionToUniversalEnvelope m B R J C_init C_loop p k b r_step N_ε B_c K_sched) ∧
    (precisionToUniversalEnvelope m B R J C_init C_loop p k b r_step N_ε B_c K_sched).Le
      (precisionToCardinalityPolyEnvelope m B R J C_init C_loop p k b r_step N_ε B_c K_sched) ∧
    (precisionToComplexityEnvelope m B R J G lookup D C_init C_loop p k b r_step N_ε B_c K_sched).Le
      (precisionToCardinalityPolyEnvelope m B R J C_init C_loop p k b r_step N_ε B_c K_sched) :=
  precision_envelope_three_level_chain m B R J G lookup D C_init C_loop p k b r_step N_ε B_c K_sched

#print axioms TotalExecutionLedger.Le.trans3
#print axioms TotalExecutionLedger.Le.trans4
#print axioms synthImageNodeBound_eq_poly
#print axioms synthPreimageNodeBound_eq_poly
#print axioms synthProbNodeBound_eq_poly
#print axioms synthRatioNodeBound_eq_poly
#print axioms universalSlotTableNodeBound_eq_poly
#print axioms universalLeafArrayTableNodeBound_eq_poly
#print axioms universalScannerTableNodeBound_eq_poly
#print axioms universalCleanupWidthBound_eq_poly
#print axioms universalWordGateBound_eq_poly
#print axioms universalMaxControllerStepsBound_eq_poly
#print axioms universalPrimitiveDescriptorBillBound_le_poly
#print axioms universalHostScaleUBound_le_poly
#print axioms universalDriverBudgetBitsBound_le_poly
#print axioms universalInitialEmitBudgetBound_le_poly
#print axioms universalExecutionEnvelope_le_cardinalityPoly
#print axioms actualExecutionLedger_le_primitive
#print axioms master_four_level_ledger_hierarchy
#print axioms precisionToUniversalEnvelope
#print axioms precisionToCardinalityPolyEnvelope
#print axioms precision_envelope_three_level_chain

end Tests.CouplingCPMasterComplexityDominance
