import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGPrecisionToGateAndBitCostBridge
set_option backward.isDefEq.respectTransparency false
/-!
# Regression Test: Target Precision (`K`) to Gate and Bit-Cost Scaling Bridge

Verifies all declarations, `K`-monotonicity theorems, exact closed-form horizon identities,
marginal per-bit step and precision bit-width increments, five-level cross-precision envelope
chains, joint `(B, N_ε, K)` cross-regime dominance, concrete numerical `decide` checks across
`K ∈ {1, 2, 3, 4}`, and axiom footprints from `GrandDAGPrecisionToGateAndBitCostBridge`.
-/

namespace QuantumAlgorithmResearchTests.CouplingCPPrecisionToGateCostRegression

set_option autoImplicit false
set_option warningAsError true

open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCardinalityPolynomialSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGMasterComplexityDominance
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLogarithmicComplexitySynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGAsymptoticDegreeSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLogarithmicDegreeDominance
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCanonicalParameterElimination
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLazyRefreshAndMultiRegimeLedger
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGPrecisionToGateAndBitCostBridge

-- 1. Typecheck all exported declarations
#check @positiveHeightMixingSchedule_mono_K
#check @multiStepTrajectoryCompilationPrecision_mono_K
#check @registeredScanLogCountPrecision_mono_K
#check @registeredScanLogAngleBits_mono_K
#check @registeredScanLogCountPrecision_add_three_le_succ_K
#check @registeredScanLogAngleBits_add_one_le_succ_K
#check @logarithmicHostScalePoly_mono_K
#check @bivariateLogHostScaleBound_mono_K
#check @logarithmicPrimitiveEnvelope_mono_K
#check @logarithmicUniversalEnvelope_mono_K
#check @logarithmicExecutionPolyEnvelope_mono_K
#check @asymptoticLogHostScaleEnvelope_mono_K
#check @bivariateLogDegreeEnvelope_mono_K
#check @logarithmic_five_level_cross_precision_chain
#check @positiveHeightMixingSchedule_eq
#check @positiveHeightMixingSchedule_succ_K
#check @canonicalCoalescingMixingSteps_eq
#check @canonicalCoalescingMixingSteps_zero_eq_two
#check @two_le_canonicalCoalescingMixingSteps
#check @pos_canonicalCoalescingMixingSteps
#check @canonicalCoalescingMixingSteps_succ_K
#check @canonicalSwapRefresh3MixingSteps_eq
#check @canonicalLazyRefresh3MixingSteps_eq
#check @pos_canonicalSwapRefresh3MixingSteps
#check @pos_canonicalLazyRefresh3MixingSteps
#check @canonicalSwapRefresh3MixingSteps_succ_K
#check @canonicalLazyRefresh3MixingSteps_succ_K
#check @rationalRefreshHorizonMixingSteps_eq
#check @rationalRefreshHorizonMixingSteps_succ_K
#check @pos_rationalRefreshHorizonMixingSteps
#check @canonicalCoalescingMixingSteps_mono_K
#check @canonicalCoalescingCountPrecision_mono_K
#check @canonicalCoalescingAngleBits_mono_K
#check @canonicalCoalescingLogHostScale_mono_K
#check @canonicalCoalescingBivariateScale_mono_K
#check @canonicalCoalescingPrimitiveEnvelope_mono_K
#check @canonicalCoalescingUniversalEnvelope_mono_K
#check @canonicalCoalescingPolyEnvelope_mono_K
#check @canonicalCoalescingAsymptoticEnvelope_mono_K
#check @canonicalCoalescingBivariateEnvelope_mono_K
#check @canonicalSwapRefresh3MixingSteps_mono_K
#check @canonicalSwapRefresh3CountPrecision_mono_K
#check @canonicalSwapRefresh3AngleBits_mono_K
#check @canonicalSwapRefresh3LogHostScale_mono_K
#check @canonicalSwapRefresh3BivariateScale_mono_K
#check @canonicalSwapRefresh3PrimitiveEnvelope_mono_K
#check @canonicalSwapRefresh3UniversalEnvelope_mono_K
#check @canonicalSwapRefresh3PolyEnvelope_mono_K
#check @canonicalSwapRefresh3AsymptoticEnvelope_mono_K
#check @canonicalSwapRefresh3BivariateEnvelope_mono_K
#check @canonicalLazyRefresh3MixingSteps_mono_K
#check @canonicalLazyRefresh3CountPrecision_mono_K
#check @canonicalLazyRefresh3AngleBits_mono_K
#check @canonicalLazyRefresh3LogHostScale_mono_K
#check @canonicalLazyRefresh3BivariateScale_mono_K
#check @canonicalLazyRefresh3PrimitiveEnvelope_mono_K
#check @canonicalLazyRefresh3UniversalEnvelope_mono_K
#check @canonicalLazyRefresh3PolyEnvelope_mono_K
#check @canonicalLazyRefresh3AsymptoticEnvelope_mono_K
#check @canonicalLazyRefresh3BivariateEnvelope_mono_K
#check @rationalRefreshHorizonMixingSteps_mono_K
#check @rationalRefreshHorizonCountPrecision_mono_K
#check @rationalRefreshHorizonAngleBits_mono_K
#check @rationalRefreshHorizonLogHostScale_mono_K
#check @rationalRefreshHorizonBivariateScale_mono_K
#check @rationalRefreshHorizonPrimitiveEnvelope_mono_K
#check @rationalRefreshHorizonUniversalEnvelope_mono_K
#check @rationalRefreshHorizonPolyEnvelope_mono_K
#check @rationalRefreshHorizonAsymptoticEnvelope_mono_K
#check @rationalRefreshHorizonBivariateEnvelope_mono_K
#check @canonicalSwapRefresh3_le_lazyRefresh3_of_le
#check @grandDAG_precision_to_gate_and_bit_cost_master_synthesis

-- 2. Concrete numerical evaluations across K ∈ {1, 2, 3, 4}
example :
    canonicalCoalescingMixingSteps 0 0 = 2 ∧
    canonicalCoalescingMixingSteps 2 1 = 6 ∧
    canonicalCoalescingMixingSteps 2 2 = 8 ∧
    canonicalCoalescingMixingSteps 2 3 = 10 ∧
    canonicalCoalescingMixingSteps 2 4 = 12 := by
  decide

example :
    canonicalSwapRefresh3MixingSteps 5 1 = 30 ∧
    canonicalSwapRefresh3MixingSteps 5 2 = 40 ∧
    canonicalSwapRefresh3MixingSteps 5 3 = 50 ∧
    canonicalSwapRefresh3MixingSteps 5 4 = 60 ∧
    canonicalLazyRefresh3MixingSteps 5 1 = 30 ∧
    canonicalLazyRefresh3MixingSteps 5 2 = 40 ∧
    canonicalLazyRefresh3MixingSteps 5 3 = 50 ∧
    canonicalLazyRefresh3MixingSteps 5 4 = 60 := by
  decide

example :
    canonicalSwapRefresh3CountPrecision 5 1 + 3 ≤ canonicalSwapRefresh3CountPrecision 5 2 ∧
    canonicalSwapRefresh3CountPrecision 5 2 + 3 ≤ canonicalSwapRefresh3CountPrecision 5 3 ∧
    canonicalSwapRefresh3CountPrecision 5 3 + 3 ≤ canonicalSwapRefresh3CountPrecision 5 4 ∧
    canonicalLazyRefresh3AngleBits 5 1 + 1 ≤ canonicalLazyRefresh3AngleBits 5 2 ∧
    canonicalLazyRefresh3AngleBits 5 2 + 1 ≤ canonicalLazyRefresh3AngleBits 5 3 ∧
    canonicalLazyRefresh3AngleBits 5 3 + 1 ≤ canonicalLazyRefresh3AngleBits 5 4 := by
  decide

example :
    (canonicalSwapRefresh3PolyEnvelope 1 1 2 3 1).wordGates <
      (canonicalSwapRefresh3PolyEnvelope 1 1 2 3 2).wordGates ∧
    (canonicalSwapRefresh3PolyEnvelope 1 1 2 3 2).wordGates <
      (canonicalLazyRefresh3PolyEnvelope 1 1 4 5 3).wordGates ∧
    (canonicalSwapRefresh3BivariateEnvelope 1 1 2 3 1).wordGates <
      (canonicalLazyRefresh3BivariateEnvelope 1 1 4 5 4).wordGates := by
  decide

-- 3. Axiom footprint checks
#print axioms positiveHeightMixingSchedule_mono_K
#print axioms registeredScanLogCountPrecision_mono_K
#print axioms registeredScanLogAngleBits_mono_K
#print axioms registeredScanLogCountPrecision_add_three_le_succ_K
#print axioms registeredScanLogAngleBits_add_one_le_succ_K
#print axioms logarithmicPrimitiveEnvelope_mono_K
#print axioms logarithmicUniversalEnvelope_mono_K
#print axioms logarithmicExecutionPolyEnvelope_mono_K
#print axioms asymptoticLogHostScaleEnvelope_mono_K
#print axioms bivariateLogDegreeEnvelope_mono_K
#print axioms logarithmic_five_level_cross_precision_chain
#print axioms positiveHeightMixingSchedule_eq
#print axioms positiveHeightMixingSchedule_succ_K
#print axioms canonicalCoalescingMixingSteps_eq
#print axioms canonicalCoalescingMixingSteps_succ_K
#print axioms canonicalSwapRefresh3MixingSteps_eq
#print axioms canonicalLazyRefresh3MixingSteps_eq
#print axioms canonicalSwapRefresh3MixingSteps_succ_K
#print axioms canonicalLazyRefresh3MixingSteps_succ_K
#print axioms rationalRefreshHorizonMixingSteps_eq
#print axioms rationalRefreshHorizonMixingSteps_succ_K
#print axioms canonicalCoalescingPrimitiveEnvelope_mono_K
#print axioms canonicalSwapRefresh3PrimitiveEnvelope_mono_K
#print axioms canonicalLazyRefresh3PrimitiveEnvelope_mono_K
#print axioms rationalRefreshHorizonPrimitiveEnvelope_mono_K
#print axioms canonicalSwapRefresh3_le_lazyRefresh3_of_le
#print axioms grandDAG_precision_to_gate_and_bit_cost_master_synthesis

end QuantumAlgorithmResearchTests.CouplingCPPrecisionToGateCostRegression
