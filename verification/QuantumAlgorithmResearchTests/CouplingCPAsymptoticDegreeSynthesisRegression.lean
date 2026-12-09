import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGAsymptoticDegreeSynthesis
set_option backward.isDefEq.respectTransparency false
/-!
# Regression Test: Asymptotic Host-Scale Power-Law Bounds & Six-Level Execution Complexity Hierarchy

Verifies all declarations, power-law degree bounds, asymptotic host-scale and bivariate
degree envelopes, the six-level execution complexity hierarchy, concrete numerical `decide`
checks, and axiom footprints from `GrandDAGAsymptoticDegreeSynthesis`.
-/

namespace QuantumAlgorithmResearchTests.CouplingCPAsymptoticDegreeSynthesisRegression

set_option autoImplicit false
set_option warningAsError true

open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCardinalityPolynomialSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGMasterComplexityDominance
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGAsymptoticDegreeSynthesis

-- 1. Typecheck all declarations
#check @seed_mul_slot_le_uniformTableNodeEnvelope
#check @five_le_uniformTableNodeEnvelope
#check @six_le_uniformTableDimEnvelope
#check @nineteen_le_cardinalityHostScalePoly
#check @two_le_cardinalityHostScalePoly
#check @nineteen_mul_hostScale_le_sq
#check @hostScale_pow_chain
#check @uniformTableNodeEnvelope_le_cardinalityHostScalePoly
#check @params_le_cardinalityHostScalePoly
#check @slots_le_cardinalityHostScalePoly
#check @cardinalitySlotNodePoly_le_hostScale_sq
#check @cardinalityLeafArrayNodePoly_le_hostScale_cube
#check @cardinalityScannerNodePoly_le_hostScale_sq
#check @massWidth_le_three_hostScale
#check @bankWidth_le_three_hostScale_sq
#check @chooser_nodeCount_le_hostScale_sq
#check @arith_cubic_term_le_hostScale_cube
#check @cardinalityCleanupWidthPoly_le_hostScale_cube
#check @stageGateBound_le_hostScale_cube
#check @cardinalityWordGatePoly_le_hostScale_pow4
#check @cardinalityDriverBudgetPoly_le_hostScale_pow7
#check @cardinalityInitialEmitBudgetPoly_le_hostScale_pow7
#check @cardinalityMaxControllerStepsPoly_le_hostScale_pow5
#check @asymptoticHostScaleEnvelope
#check @asymptoticHostScaleEnvelope_mono
#check @cardinalityExecutionPolyEnvelope_le_asymptoticHostScale
#check @bivariateHostScaleBound
#check @bivariateExecutionDegreeEnvelope
#check @cardinalityDescriptorBillPoly_le_quad_dim
#check @cardinalityHostScalePoly_le_bivariate
#check @asymptoticHostScaleEnvelope_le_bivariate
#check @cardinalityExecutionPolyEnvelope_le_bivariateDegree
#check @TotalExecutionLedger.Le.trans5
#check @master_six_level_ledger_hierarchy

-- 2. Concrete numerical decide checks
example : 6 ≤ uniformTableDimEnvelope 0 0 0 0 := by decide

example : 19 ≤ cardinalityHostScalePoly 0 0 0 0 0 0 0 := by decide

example :
    cardinalityDescriptorBillPoly 1 1 1 1 ≤
      61 * (uniformTableDimEnvelope 1 1 1 1) ^ 2 := by decide

example :
    cardinalityHostScalePoly 1 1 1 1 2 2 3 ≤
      bivariateHostScaleBound 1 1 1 1 2 2 3 := by decide

example :
    cardinalitySlotNodePoly 1 1 1 1 2 ≤
      300 * (cardinalityHostScalePoly 1 1 1 1 2 2 3) ^ 2 := by decide

example :
    cardinalityScannerNodePoly 1 1 1 ≤
      12 * (cardinalityHostScalePoly 1 1 1 1 2 2 3) ^ 2 := by decide

-- 3. Axiom footprint checks
#print axioms six_le_uniformTableDimEnvelope
#print axioms nineteen_le_cardinalityHostScalePoly
#print axioms hostScale_pow_chain
#print axioms params_le_cardinalityHostScalePoly
#print axioms slots_le_cardinalityHostScalePoly
#print axioms cardinalitySlotNodePoly_le_hostScale_sq
#print axioms cardinalityLeafArrayNodePoly_le_hostScale_cube
#print axioms cardinalityCleanupWidthPoly_le_hostScale_cube
#print axioms stageGateBound_le_hostScale_cube
#print axioms cardinalityWordGatePoly_le_hostScale_pow4
#print axioms cardinalityDriverBudgetPoly_le_hostScale_pow7
#print axioms cardinalityInitialEmitBudgetPoly_le_hostScale_pow7
#print axioms cardinalityMaxControllerStepsPoly_le_hostScale_pow5
#print axioms asymptoticHostScaleEnvelope_mono
#print axioms cardinalityExecutionPolyEnvelope_le_asymptoticHostScale
#print axioms cardinalityDescriptorBillPoly_le_quad_dim
#print axioms cardinalityHostScalePoly_le_bivariate
#print axioms cardinalityExecutionPolyEnvelope_le_bivariateDegree
#print axioms TotalExecutionLedger.Le.trans5
#print axioms master_six_level_ledger_hierarchy

end QuantumAlgorithmResearchTests.CouplingCPAsymptoticDegreeSynthesisRegression
