import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCesaroCumulativeGateAndHostEnvelope
set_option backward.isDefEq.respectTransparency false
/-!
# Regression Test: Cumulative Cesàro Ensemble Execution Envelopes, Scalar-Multiplied Ledgers, and Subtrajectory Sum Bounds

Verifies all declarations, scalar-multiplied and `Finset`-summed ledger combinators, five-level
cumulative Cesàro execution hierarchies, `(d, K)`-monotonicity theorems, `Finset.range (j_mix + 1)`
subtrajectory sum bounds, canonical `d = 1` (`SwapRefresh3`) vs. `d = 2` (`LazyRefresh3`)
cumulative dominance, concrete `decide` checks, and axiom footprints from
`GrandDAGCesaroCumulativeGateAndHostEnvelope`.
-/

namespace QuantumAlgorithmResearchTests.CouplingCPCesaroCumulativeEnvelopeRegression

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
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGTwoWayMixtureAndConvexScheduleLedger
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCesaroHorizonAndTotalBitBudget
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCesaroCumulativeGateAndHostEnvelope

-- 1. Typecheck all exported declarations
#check @scaleExecutionLedger
#check @scaleExecutionLedger_zero
#check @scaleExecutionLedger_one
#check @scaleExecutionLedger_mul
#check @scaleExecutionLedger_mono_left
#check @scaleExecutionLedger_mono_right
#check @scaleExecutionLedger_mono
#check @le_scaleExecutionLedger_of_pos
#check @finsetSumExecutionLedger
#check @finsetSumExecutionLedger_le_scaleExecutionLedger
#check @finsetSumExecutionLedger_range_succ_le_scaleExecutionLedger
#check @iteratedConvexMixtureCesaroCumulativePrimitiveEnvelope
#check @iteratedConvexMixtureCesaroCumulativeUniversalEnvelope
#check @iteratedConvexMixtureCesaroCumulativePolyEnvelope
#check @iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope
#check @iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
#check @iteratedConvexMixturePrimitive_le_cesaroCumulative
#check @iteratedConvexMixtureUniversal_le_cesaroCumulative
#check @iteratedConvexMixturePoly_le_cesaroCumulative
#check @iteratedConvexMixtureAsymptotic_le_cesaroCumulative
#check @iteratedConvexMixtureBivariate_le_cesaroCumulative
#check @iteratedConvexMixture_cesaroCumulative_five_level_chain
#check @iteratedConvexMixtureCesaroCumulativeUniversalEnvelope_mono_d
#check @iteratedConvexMixtureCesaroCumulativePolyEnvelope_mono_d
#check @iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope_mono_d
#check @iteratedConvexMixtureCesaroCumulativeBivariateEnvelope_mono_d
#check @iteratedConvexMixtureCesaroCumulativePrimitiveEnvelope_mono_K
#check @iteratedConvexMixtureCesaroCumulativeUniversalEnvelope_mono_K
#check @iteratedConvexMixtureCesaroCumulativePolyEnvelope_mono_K
#check @iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope_mono_K
#check @iteratedConvexMixtureCesaroCumulativeBivariateEnvelope_mono_K
#check @subtrajectory_finsetSum_le_cesaroCumulativePrimitive
#check @subtrajectory_finsetSum_le_cesaroCumulativeUniversal
#check @subtrajectory_finsetSum_le_cesaroCumulativePoly
#check @subtrajectory_finsetSum_le_cesaroCumulativeAsymptotic
#check @subtrajectory_finsetSum_le_cesaroCumulativeBivariate
#check @subtrajectory_component_sums_le_cesaroCumulativeBivariate
#check @canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope
#check @canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope
#check @iteratedConvexMixture_d1_cesaroCumulativeBivariate_eq_canonicalSwapRefresh3
#check @iteratedConvexMixture_d2_cesaroCumulativeBivariate_eq_canonicalLazyRefresh3
#check @canonicalSwapRefresh3CesaroCumulative_le_lazyRefresh3
#check @grandDAG_cesaro_cumulative_gate_and_host_envelope_master_synthesis

-- 2. Concrete numerical evaluations across (d, N_ε, K) and subtrajectory sums
example :
    (canonicalSwapRefresh3BivariateEnvelope 1 1 4 5 1).wordGates <
      (canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope 1 1 4 5 1).wordGates ∧
    (canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope 1 1 4 5 1).wordGates =
      31 * (canonicalSwapRefresh3BivariateEnvelope 1 1 4 5 1).wordGates ∧
    (canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope 1 1 4 5 1).wordGates <
      (canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope 1 1 4 5 1).wordGates ∧
    (canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope 1 1 4 5 1).wordGates <
      (canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope 1 1 4 5 2).wordGates := by
  decide

example :
    (finsetSumExecutionLedger
      (Finset.range (iteratedConvexMixtureCesaroSampleCount 1 2 2 1))
      (fun s => iteratedConvexMixtureSubtrajectoryPolyEnvelope 2 2 1 0 0 1 1 1 1 2 2 4 1 s)).quantumGates ≤
      (iteratedConvexMixtureCesaroCumulativePolyEnvelope 2 2 1 0 0 1 1 1 1 2 2 4 1).quantumGates ∧
    (finsetSumExecutionLedger
      (Finset.range (iteratedConvexMixtureCesaroSampleCount 1 2 2 1))
      (fun s => iteratedConvexMixtureSubtrajectoryPolyEnvelope 2 2 1 0 0 1 1 1 1 2 2 4 1 s)).quantumMeasurements ≤
      (iteratedConvexMixtureCesaroCumulativePolyEnvelope 2 2 1 0 0 1 1 1 1 2 2 4 1).quantumMeasurements := by
  decide

-- 3. Axiom footprint checks
#print axioms scaleExecutionLedger_zero
#print axioms scaleExecutionLedger_one
#print axioms scaleExecutionLedger_mul
#print axioms scaleExecutionLedger_mono_left
#print axioms scaleExecutionLedger_mono_right
#print axioms scaleExecutionLedger_mono
#print axioms le_scaleExecutionLedger_of_pos
#print axioms finsetSumExecutionLedger_le_scaleExecutionLedger
#print axioms finsetSumExecutionLedger_range_succ_le_scaleExecutionLedger
#print axioms iteratedConvexMixturePrimitive_le_cesaroCumulative
#print axioms iteratedConvexMixtureUniversal_le_cesaroCumulative
#print axioms iteratedConvexMixturePoly_le_cesaroCumulative
#print axioms iteratedConvexMixtureAsymptotic_le_cesaroCumulative
#print axioms iteratedConvexMixtureBivariate_le_cesaroCumulative
#print axioms iteratedConvexMixture_cesaroCumulative_five_level_chain
#print axioms iteratedConvexMixtureCesaroCumulativeUniversalEnvelope_mono_d
#print axioms iteratedConvexMixtureCesaroCumulativePolyEnvelope_mono_d
#print axioms iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope_mono_d
#print axioms iteratedConvexMixtureCesaroCumulativeBivariateEnvelope_mono_d
#print axioms iteratedConvexMixtureCesaroCumulativePrimitiveEnvelope_mono_K
#print axioms iteratedConvexMixtureCesaroCumulativeUniversalEnvelope_mono_K
#print axioms iteratedConvexMixtureCesaroCumulativePolyEnvelope_mono_K
#print axioms iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope_mono_K
#print axioms iteratedConvexMixtureCesaroCumulativeBivariateEnvelope_mono_K
#print axioms subtrajectory_finsetSum_le_cesaroCumulativePrimitive
#print axioms subtrajectory_finsetSum_le_cesaroCumulativeUniversal
#print axioms subtrajectory_finsetSum_le_cesaroCumulativePoly
#print axioms subtrajectory_finsetSum_le_cesaroCumulativeAsymptotic
#print axioms subtrajectory_finsetSum_le_cesaroCumulativeBivariate
#print axioms subtrajectory_component_sums_le_cesaroCumulativeBivariate
#print axioms canonicalSwapRefresh3CesaroCumulative_le_lazyRefresh3
#print axioms grandDAG_cesaro_cumulative_gate_and_host_envelope_master_synthesis

end QuantumAlgorithmResearchTests.CouplingCPCesaroCumulativeEnvelopeRegression
