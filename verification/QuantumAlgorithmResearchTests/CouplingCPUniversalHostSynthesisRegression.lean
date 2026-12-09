import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGUniversalHostAndTableSynthesis
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Strict regression tests for `GrandDAGUniversalHostAndTableSynthesis`:
`#check` assertions, concrete numerical evaluations via `rfl` / `decide`,
instantiation checks on the dimension-only node bounds, universal cost envelopes,
and the three flagship universal endpoints, plus axiom checks. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace Tests.CouplingCPUniversalHostSynthesis
open Matrix Turing

open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingCost
open QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGUniversalHostAndTableSynthesis
open GrandDAGScan GrandObserved
open RegisteredScanMass RegisteredScanCleanupLayout
open RegisteredScanController RegisteredScanFiniteSourcePlan
open RegisteredScanExternalEventStep RegisteredScanExternalTranscript
open RegisteredScanPrimitiveTableBudget GrandDAGTableHostBill
open GrandDAGLookupTableSynthesis GrandDAGTotalHostComplexity
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

-- `#check` assertions on all main declarations
#check @synthImageNodeBound
#check @synthPreimageNodeBound
#check @synthProbNodeBound
#check @synthRatioNodeBound
#check @nodes_synthImageTable_le
#check @nodes_synthPreimageTable_le
#check @nodes_synthProbTable_le
#check @nodes_synthRatioTable_le
#check @universalPrimitiveDescriptorBillBound
#check @universalHostScaleUBound
#check @universalSlotTableNodeBound
#check @universalLeafArrayTableNodeBound
#check @universalScannerTableNodeBound
#check @universalCountFrameWidthBound
#check @universalCleanupWidthBound
#check @universalWordGateBound
#check @universalDriverBudgetBitsBound
#check @universalInitialEmitBudgetBound
#check @universalMaxControllerStepsBound
#check @universalRollingStepBound
#check @universalRollingWidthBound
#check @universalRollingLiveBitBound
#check @universalExecutionEnvelope
#check @ExternalStepRunsBounded.mono
#check @ExternalTranscriptRunsBounded.mono
#check @synth_primitiveDescriptorBill_le
#check @synth_hostScaleU_le
#check @synth_rollingStepCost_le
#check @synth_rollingWidthCost_le
#check @synth_rollingLiveBitCost_le
#check @synth_fullSourceRollingCost_bounded
#check @synth_primitiveExecutionEnvelope_le
#check @universal_host_bill_and_driver_budget_endpoint
#check @universal_rolling_cost_endpoint
#check @universal_total_host_and_quantum_execution_endpoint

-- Concrete numerical evaluation checks for `m = 1, B = 1, R = 1, J = 1`
example :
    synthImageNodeBound 1 1 = 20 ∧
    synthPreimageNodeBound 1 1 1 = 64 ∧
    synthProbNodeBound 1 1 = 16 ∧
    synthRatioNodeBound 1 1 = 32 ∧
    0 < universalPrimitiveDescriptorBillBound 1 1 1 1 ∧
    2 < universalHostScaleUBound 1 1 1 1 1 1 1 ∧
    0 < universalRollingStepBound 1 1 1 1 1 1 ∧
    0 < universalRollingWidthBound 1 1 1 1 1 1 ∧
    0 < universalRollingLiveBitBound 1 1 1 1 1 1 ∧
    (universalExecutionEnvelope 1 1 1 1 2 3 1 1 1 0).quantumQueries = 0 ∧
    (universalExecutionEnvelope 1 1 1 1 2 3 1 1 1 0).quantumGates = 0 ∧
    (universalExecutionEnvelope 1 1 1 1 2 3 1 1 1 0).quantumMeasurements = 0 ∧
    (universalExecutionEnvelope 1 1 1 1 2 3 1 1 1 0).transcriptControllerSteps = 2 := by
  decide

-- Synth-table domination checks
example {n κ m B R J : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop p k b j : ℕ) :
    (synthImageTable G m R).nodes ≤ synthImageNodeBound m R ∧
    (synthPreimageTable m R J lookup).nodes ≤ synthPreimageNodeBound m R J ∧
    (synthProbTable D R B).nodes ≤ synthProbNodeBound R B ∧
    (synthRatioTable D m B).nodes ≤ synthRatioNodeBound m B ∧
    primitiveDescriptorBill (synthImageTable G m R) (synthPreimageTable m R J lookup)
      (synthProbTable D R B) (synthRatioTable D m B) ≤
      universalPrimitiveDescriptorBillBound m B R J ∧
    hostScaleU (synthImageTable G m R) (synthPreimageTable m R J lookup)
      (synthProbTable D R B) (synthRatioTable D m B) k b j ≤
      universalHostScaleUBound m B R J k b j ∧
    (fullSourceRollingCost (synthImageTable G m R) (synthPreimageTable m R J lookup)
      (synthProbTable D R B) (synthRatioTable D m B) k b).BoundedBy
      (universalRollingStepBound m B R J k b)
      (universalRollingWidthBound m B R J k b)
      (universalRollingLiveBitBound m B R J k b) ∧
    TotalExecutionLedger.Le
      (primitiveExecutionEnvelope (synthImageTable G m R) (synthPreimageTable m R J lookup)
        (synthProbTable D R B) (synthRatioTable D m B) C_init C_loop p k b j)
      (universalExecutionEnvelope m B R J C_init C_loop p k b j) :=
  ⟨nodes_synthImageTable_le G m R,
   nodes_synthPreimageTable_le m R J lookup,
   nodes_synthProbTable_le D R B,
   nodes_synthRatioTable_le D m B,
   synth_primitiveDescriptorBill_le G lookup D,
   synth_hostScaleU_le G lookup D k b j,
   synth_fullSourceRollingCost_bounded G lookup D k b,
   synth_primitiveExecutionEnvelope_le G lookup D C_init C_loop p k b j⟩

-- Universal total execution endpoint machine witness check
example :
    (∃ (q_init : ℕ) (_ : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
       (qL : ℕ) (_ : TM0.Machine Symbol (Fin (qL + 1)))
       (qG : ℕ) (_ : TM0.Machine Symbol (Fin (qG + 1)))
       (qM : ℕ) (_ : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
       0 < C_init ∧ 0 < C_loop) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hC_init, hC_loop, _⟩ :=
    universal_total_host_and_quantum_execution_endpoint
  exact ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hC_init, hC_loop⟩

#print axioms synthImageNodeBound
#print axioms synthPreimageNodeBound
#print axioms synthProbNodeBound
#print axioms synthRatioNodeBound
#print axioms nodes_synthImageTable_le
#print axioms nodes_synthPreimageTable_le
#print axioms nodes_synthProbTable_le
#print axioms nodes_synthRatioTable_le
#print axioms universalPrimitiveDescriptorBillBound
#print axioms universalHostScaleUBound
#print axioms universalRollingStepBound
#print axioms universalRollingWidthBound
#print axioms universalRollingLiveBitBound
#print axioms universalExecutionEnvelope
#print axioms synth_primitiveDescriptorBill_le
#print axioms synth_hostScaleU_le
#print axioms synth_rollingStepCost_le
#print axioms synth_rollingWidthCost_le
#print axioms synth_rollingLiveBitCost_le
#print axioms synth_fullSourceRollingCost_bounded
#print axioms synth_primitiveExecutionEnvelope_le
#print axioms universal_host_bill_and_driver_budget_endpoint
#print axioms universal_rolling_cost_endpoint
#print axioms universal_total_host_and_quantum_execution_endpoint

end Tests.CouplingCPUniversalHostSynthesis
