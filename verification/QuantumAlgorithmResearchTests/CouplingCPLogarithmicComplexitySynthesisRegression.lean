import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGLogarithmicComplexitySynthesis
set_option backward.isDefEq.respectTransparency false
/-!
# Regression Test: Closed-Form Logarithmic Precision Schedules & Monotone Cardinality-Polynomial Envelopes

Verifies all declarations, monotonicity theorems, logarithmic precision/angle schedules,
rounding/rotation error budget theorems, closed-form logarithmic envelopes, four-level
ledger hierarchy, concrete numerical `decide` checks, and axiom footprints from
`GrandDAGLogarithmicComplexitySynthesis`.
-/

namespace QuantumAlgorithmResearchTests.CouplingCPLogarithmicComplexitySynthesisRegression

set_option autoImplicit false
set_option warningAsError true

open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCardinalityPolynomialSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGMasterComplexityDominance
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLogarithmicComplexitySynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

-- 1. Typecheck all declarations
#check @stateCard_mono
#check @seedCard_mono
#check @slotCard_mono
#check @synthImageNodePoly_mono
#check @synthPreimageNodePoly_mono
#check @synthProbNodePoly_mono
#check @synthRatioNodePoly_mono
#check @uniformTableNodeEnvelope_mono
#check @uniformTableDimEnvelope_mono
#check @cardinalityDescriptorBillPoly_mono
#check @cardinalityHostScalePoly_mono
#check @slots_mono
#check @massWidth_mono
#check @bankWidth_mono
#check @chooser_nodeCount_mono
#check @stageGateBound_mono
#check @cardinalitySlotNodePoly_mono
#check @cardinalityLeafArrayNodePoly_mono
#check @cardinalityScannerNodePoly_mono
#check @cardinalityCleanupWidthPoly_mono
#check @cardinalityWordGatePoly_mono
#check @cardinalityDriverBudgetPoly_mono
#check @cardinalityInitialEmitBudgetPoly_mono
#check @cardinalityMaxControllerStepsPoly_mono
#check @cardinalityExecutionPolyEnvelope_mono
#check @quantitativeMixingSteps_mono
#check @multiStepQuantitativeMixingSteps_mono
#check @positiveHeightMixingSchedule_mono
#check @trajectoryCompilationPrecision_mono
#check @multiStepTrajectoryCompilationPrecision_mono
#check @registeredScanLogCountPrecision
#check @registeredScanLogAngleBits
#check @multiStepTrajectoryCompilationPrecision_le_registeredScanLogCountPrecision
#check @registeredScanLogCountPrecision_step_error_budget
#check @two_le_registeredScanLogAngleBits
#check @pos_registeredScanLogAngleBits
#check @registeredScanLogCountPrecision_mono
#check @registeredScanLogAngleBits_mono
#check @registeredScanLogAngleBits_rot_budget
#check @grandRepresentation_pos
#check @registeredScanLogCountPrecision_rounding_mul_le
#check @registeredScanLogCountPrecision_rounding_budget
#check @logarithmicHostScalePoly
#check @logarithmicExecutionPolyEnvelope
#check @logarithmicHostScalePoly_mono
#check @logarithmicExecutionPolyEnvelope_mono
#check @synth_rollingCost_le_logarithmicHostScalePoly
#check @logarithmic_four_level_ledger_hierarchy

-- 2. Concrete numerical decide checks for logarithmic schedules and envelopes
example : positiveHeightMixingSchedule 1 2 1 3 = 18 := by decide

example : multiStepTrajectoryCompilationPrecision 1 2 1 2 3 = 10 := by decide

example : registeredScanLogCountPrecision 2 1 2 1 2 3 = 36 := by decide

example : registeredScanLogAngleBits 2 1 2 1 3 = 16 := by decide

example : 2 ≤ registeredScanLogAngleBits 0 0 0 0 0 := by decide

example :
    registeredScanLogCountPrecision 1 1 2 1 2 3 ≤
      registeredScanLogCountPrecision 2 2 3 2 3 4 := by decide

example :
    registeredScanLogAngleBits 1 1 2 1 3 ≤
      registeredScanLogAngleBits 2 2 3 2 4 := by decide

example :
    logarithmicHostScalePoly 1 1 1 1 1 1 2 1 2 3 ≤
      logarithmicHostScalePoly 2 2 2 2 2 2 3 2 3 4 := by decide

-- 3. Axiom footprint checks
#print axioms stateCard_mono
#print axioms cardinalityExecutionPolyEnvelope_mono
#print axioms positiveHeightMixingSchedule_mono
#print axioms multiStepTrajectoryCompilationPrecision_mono
#print axioms registeredScanLogCountPrecision_step_error_budget
#print axioms registeredScanLogAngleBits_rot_budget
#print axioms registeredScanLogCountPrecision_rounding_mul_le
#print axioms registeredScanLogCountPrecision_rounding_budget
#print axioms logarithmicHostScalePoly_mono
#print axioms logarithmicExecutionPolyEnvelope_mono
#print axioms synth_rollingCost_le_logarithmicHostScalePoly
#print axioms logarithmic_four_level_ledger_hierarchy

end QuantumAlgorithmResearchTests.CouplingCPLogarithmicComplexitySynthesisRegression
