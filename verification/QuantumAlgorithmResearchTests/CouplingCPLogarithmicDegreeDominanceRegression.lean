import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGLogarithmicDegreeDominance
set_option backward.isDefEq.respectTransparency false
/-!
# Regression Test: Closed-Form Logarithmic-Schedule Degree Dominance & Six-Level Execution Hierarchy

Verifies all declarations, monotonicity theorems, five-level and six-level logarithmic
execution complexity hierarchies, rolling cost bounds, the self-contained universal
synthesized-table endpoint `logarithmic_degree_dominance_total_execution_endpoint`,
concrete numerical `decide` checks, and axiom footprints from
`GrandDAGLogarithmicDegreeDominance`.
-/

namespace QuantumAlgorithmResearchTests.CouplingCPLogarithmicDegreeDominanceRegression

set_option autoImplicit false
set_option warningAsError true

open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCardinalityPolynomialSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGMasterComplexityDominance
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLogarithmicComplexitySynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGAsymptoticDegreeSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLogarithmicDegreeDominance

-- 1. Typecheck all declarations
#check @asymptoticLogHostScaleEnvelope
#check @bivariateLogHostScaleBound
#check @bivariateLogDegreeEnvelope
#check @bivariateHostScaleBound_mono
#check @bivariateExecutionDegreeEnvelope_mono
#check @asymptoticLogHostScaleEnvelope_mono
#check @bivariateLogHostScaleBound_mono
#check @bivariateLogDegreeEnvelope_mono
#check @logarithmicHostScalePoly_le_bivariateLogHostScaleBound
#check @logarithmicExecutionPolyEnvelope_le_asymptoticLogHostScale
#check @asymptoticLogHostScaleEnvelope_le_bivariateLogDegree
#check @logarithmicExecutionPolyEnvelope_le_bivariateLogDegree
#check @TotalExecutionLedger.Le.trans6
#check @TotalExecutionLedger.Le.trans7
#check @logarithmic_envelope_five_level_chain
#check @logarithmic_six_level_ledger_hierarchy
#check @synth_rollingCost_le_bivariateLogHostScaleBound
#check @logarithmic_degree_dominance_total_execution_endpoint

-- 2. Concrete numerical decide checks
example :
    logarithmicHostScalePoly 1 1 1 1 1 1 2 1 2 3 ≤
      bivariateLogHostScaleBound 1 1 1 1 1 1 2 1 2 3 := by decide

example :
    bivariateLogHostScaleBound 1 1 1 1 1 1 2 1 2 3 ≤
      bivariateLogHostScaleBound 2 2 2 2 2 2 3 2 3 4 := by decide

example :
    (asymptoticLogHostScaleEnvelope 1 1 1 1 1 1 1 1 2 1 2 3).layoutWidth ≤
      (bivariateLogDegreeEnvelope 1 1 1 1 1 1 1 1 2 1 2 3).layoutWidth := by decide

example :
    (asymptoticLogHostScaleEnvelope 1 1 1 1 1 1 1 1 2 1 2 3).wordGates ≤
      (bivariateLogDegreeEnvelope 1 1 1 1 1 1 1 1 2 1 2 3).wordGates := by decide

-- 3. Axiom footprint checks
#print axioms bivariateHostScaleBound_mono
#print axioms bivariateExecutionDegreeEnvelope_mono
#print axioms asymptoticLogHostScaleEnvelope_mono
#print axioms bivariateLogHostScaleBound_mono
#print axioms bivariateLogDegreeEnvelope_mono
#print axioms logarithmicHostScalePoly_le_bivariateLogHostScaleBound
#print axioms logarithmicExecutionPolyEnvelope_le_asymptoticLogHostScale
#print axioms asymptoticLogHostScaleEnvelope_le_bivariateLogDegree
#print axioms logarithmicExecutionPolyEnvelope_le_bivariateLogDegree
#print axioms TotalExecutionLedger.Le.trans6
#print axioms TotalExecutionLedger.Le.trans7
#print axioms logarithmic_envelope_five_level_chain
#print axioms logarithmic_six_level_ledger_hierarchy
#print axioms synth_rollingCost_le_bivariateLogHostScaleBound
#print axioms logarithmic_degree_dominance_total_execution_endpoint

end QuantumAlgorithmResearchTests.CouplingCPLogarithmicDegreeDominanceRegression
