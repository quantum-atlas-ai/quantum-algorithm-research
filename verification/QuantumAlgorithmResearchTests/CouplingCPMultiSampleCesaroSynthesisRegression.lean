import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGMultiSampleCesaroBitAndGateSynthesis
set_option backward.isDefEq.respectTransparency false
/-!
# Regression Test: Multi-Sample Cesàro Ledger Addition, Four-Regime Cumulative Envelopes, and Marginal Decomposition

Verifies all declarations, componentwise ledger addition combinators (`zeroExecutionLedger`,
`addExecutionLedger`), distributivity of `scaleExecutionLedger` over addition, range-sum step
recursion (`finsetSumExecutionLedger_range_succ`), canonical coalescing `(m, K)` and rational
refresh-horizon `(den, K)` cumulative Cesàro envelopes, marginal sample-increment decompositions,
the four-regime cumulative Cesàro monotonic chain, concrete `decide` checks, and axiom footprints
from `GrandDAGMultiSampleCesaroBitAndGateSynthesis`.
-/

namespace QuantumAlgorithmResearchTests.CouplingCPMultiSampleCesaroSynthesisRegression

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
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGMultiSampleCesaroBitAndGateSynthesis

-- 1. Typecheck all exported declarations
#check @zeroExecutionLedger
#check @addExecutionLedger
#check @addExecutionLedger_zero_left
#check @addExecutionLedger_zero_right
#check @addExecutionLedger_comm
#check @addExecutionLedger_assoc
#check @addExecutionLedger_mono
#check @le_addExecutionLedger_left
#check @le_addExecutionLedger_right
#check @scaleExecutionLedger_add
#check @scaleExecutionLedger_succ
#check @finsetSumExecutionLedger_range_zero
#check @finsetSumExecutionLedger_range_succ
#check @canonicalCoalescingCesaroSampleCount
#check @canonicalCoalescingCesaroSampleCount_eq
#check @canonicalCoalescingCesaroSampleCount_succ_K
#check @pos_canonicalCoalescingCesaroSampleCount
#check @canonicalCoalescingCesaroSampleCount_mono
#check @canonicalCoalescingCesaroCumulativePrimitiveEnvelope
#check @canonicalCoalescingCesaroCumulativeUniversalEnvelope
#check @canonicalCoalescingCesaroCumulativePolyEnvelope
#check @canonicalCoalescingCesaroCumulativeAsymptoticEnvelope
#check @canonicalCoalescingCesaroCumulativeBivariateEnvelope
#check @canonicalCoalescingPrimitive_le_cesaroCumulative
#check @canonicalCoalescingUniversal_le_cesaroCumulative
#check @canonicalCoalescingPoly_le_cesaroCumulative
#check @canonicalCoalescingAsymptotic_le_cesaroCumulative
#check @canonicalCoalescingBivariate_le_cesaroCumulative
#check @canonicalCoalescing_cesaroCumulative_five_level_chain
#check @canonicalCoalescingCesaroCumulativeBivariateEnvelope_mono
#check @canonicalCoalescingCesaroCumulativeBivariateEnvelope_mono_m
#check @canonicalCoalescingCesaroCumulativeBivariateEnvelope_mono_K
#check @rationalRefreshHorizonCesaroSampleCount
#check @rationalRefreshHorizonCesaroSampleCount_eq
#check @pos_rationalRefreshHorizonCesaroSampleCount
#check @rationalRefreshHorizonCesaroSampleCount_mono_den
#check @rationalRefreshHorizonCesaroSampleCount_mono_K
#check @canonicalSwapRefresh3CesaroSampleCount
#check @canonicalSwapRefresh3CesaroSampleCount_eq
#check @canonicalLazyRefresh3CesaroSampleCount
#check @canonicalLazyRefresh3CesaroSampleCount_eq
#check @rationalRefreshHorizonCesaroCumulativePrimitiveEnvelope
#check @rationalRefreshHorizonCesaroCumulativeUniversalEnvelope
#check @rationalRefreshHorizonCesaroCumulativePolyEnvelope
#check @rationalRefreshHorizonCesaroCumulativeAsymptoticEnvelope
#check @rationalRefreshHorizonCesaroCumulativeBivariateEnvelope
#check @rationalRefreshHorizonPrimitive_le_cesaroCumulative
#check @rationalRefreshHorizonUniversal_le_cesaroCumulative
#check @rationalRefreshHorizonPoly_le_cesaroCumulative
#check @rationalRefreshHorizonAsymptotic_le_cesaroCumulative
#check @rationalRefreshHorizonBivariate_le_cesaroCumulative
#check @rationalRefreshHorizon_cesaroCumulative_five_level_chain
#check @rationalRefreshHorizonCesaroCumulativeBivariateEnvelope_mono_den
#check @rationalRefreshHorizonCesaroCumulativeBivariateEnvelope_mono_K
#check @canonicalCoalescingCesaroCumulative_le_rationalRefreshHorizon
#check @scaleExecutionLedger_iteratedConvexMixtureCesaroSampleCount_succ_K
#check @scaleExecutionLedger_canonicalCoalescingCesaroSampleCount_succ_K
#check @grandDAG_four_canonical_regimes_cesaroCumulative_chain
#check @grandDAG_multiSample_cesaro_bit_and_gate_master_synthesis

-- 2. Concrete numerical evaluations of sample counts, additive decomposition, and 4-regime dominance
example :
    canonicalCoalescingCesaroSampleCount 2 1 = 7 ∧
    canonicalCoalescingCesaroSampleCount 2 2 = 9 ∧
    rationalRefreshHorizonCesaroSampleCount 1 3 2 1 = 19 ∧
    canonicalSwapRefresh3CesaroSampleCount 5 1 = 31 ∧
    canonicalLazyRefresh3CesaroSampleCount 5 1 = 31 ∧
    (scaleExecutionLedger (canonicalCoalescingCesaroSampleCount 2 2)
      (canonicalCoalescingBivariateEnvelope 1 1 2 1)).wordGates =
      (addExecutionLedger
        (scaleExecutionLedger (canonicalCoalescingCesaroSampleCount 2 1)
          (canonicalCoalescingBivariateEnvelope 1 1 2 1))
        (scaleExecutionLedger 2
          (canonicalCoalescingBivariateEnvelope 1 1 2 1))).wordGates := by
  decide

example :
    (canonicalCoalescingCesaroCumulativeBivariateEnvelope 1 1 2 1).wordGates <
      (rationalRefreshHorizonCesaroCumulativeBivariateEnvelope 2 2 2 0 1 1 1 1 3 2 4 1).wordGates ∧
    (canonicalCoalescingCesaroCumulativeBivariateEnvelope 1 1 2 1).quantumGates <
      (rationalRefreshHorizonCesaroCumulativeBivariateEnvelope 2 2 2 0 1 1 1 1 3 2 4 1).quantumGates ∧
    (canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope 1 1 4 5 1).wordGates <
      (canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope 1 1 4 5 1).wordGates ∧
    (finsetSumExecutionLedger (Finset.range 4)
      (fun s => iteratedConvexMixtureSubtrajectoryPolyEnvelope 2 2 1 0 0 1 1 1 1 2 2 4 1 s)).quantumGates =
      (addExecutionLedger
        (finsetSumExecutionLedger (Finset.range 3)
          (fun s => iteratedConvexMixtureSubtrajectoryPolyEnvelope 2 2 1 0 0 1 1 1 1 2 2 4 1 s))
        (iteratedConvexMixtureSubtrajectoryPolyEnvelope 2 2 1 0 0 1 1 1 1 2 2 4 1 3)).quantumGates := by
  decide

-- 3. Axiom footprint checks
#print axioms addExecutionLedger_zero_left
#print axioms addExecutionLedger_zero_right
#print axioms addExecutionLedger_comm
#print axioms addExecutionLedger_assoc
#print axioms addExecutionLedger_mono
#print axioms le_addExecutionLedger_left
#print axioms le_addExecutionLedger_right
#print axioms scaleExecutionLedger_add
#print axioms scaleExecutionLedger_succ
#print axioms finsetSumExecutionLedger_range_zero
#print axioms finsetSumExecutionLedger_range_succ
#print axioms canonicalCoalescingCesaroSampleCount_eq
#print axioms canonicalCoalescingCesaroSampleCount_succ_K
#print axioms pos_canonicalCoalescingCesaroSampleCount
#print axioms canonicalCoalescingCesaroSampleCount_mono
#print axioms canonicalCoalescingPrimitive_le_cesaroCumulative
#print axioms canonicalCoalescingUniversal_le_cesaroCumulative
#print axioms canonicalCoalescingPoly_le_cesaroCumulative
#print axioms canonicalCoalescingAsymptotic_le_cesaroCumulative
#print axioms canonicalCoalescingBivariate_le_cesaroCumulative
#print axioms canonicalCoalescing_cesaroCumulative_five_level_chain
#print axioms canonicalCoalescingCesaroCumulativeBivariateEnvelope_mono
#print axioms canonicalCoalescingCesaroCumulativeBivariateEnvelope_mono_m
#print axioms canonicalCoalescingCesaroCumulativeBivariateEnvelope_mono_K
#print axioms rationalRefreshHorizonCesaroSampleCount_eq
#print axioms pos_rationalRefreshHorizonCesaroSampleCount
#print axioms rationalRefreshHorizonCesaroSampleCount_mono_den
#print axioms rationalRefreshHorizonCesaroSampleCount_mono_K
#print axioms canonicalSwapRefresh3CesaroSampleCount_eq
#print axioms canonicalLazyRefresh3CesaroSampleCount_eq
#print axioms rationalRefreshHorizonPrimitive_le_cesaroCumulative
#print axioms rationalRefreshHorizonUniversal_le_cesaroCumulative
#print axioms rationalRefreshHorizonPoly_le_cesaroCumulative
#print axioms rationalRefreshHorizonAsymptotic_le_cesaroCumulative
#print axioms rationalRefreshHorizonBivariate_le_cesaroCumulative
#print axioms rationalRefreshHorizon_cesaroCumulative_five_level_chain
#print axioms rationalRefreshHorizonCesaroCumulativeBivariateEnvelope_mono_den
#print axioms rationalRefreshHorizonCesaroCumulativeBivariateEnvelope_mono_K
#print axioms canonicalCoalescingCesaroCumulative_le_rationalRefreshHorizon
#print axioms scaleExecutionLedger_iteratedConvexMixtureCesaroSampleCount_succ_K
#print axioms scaleExecutionLedger_canonicalCoalescingCesaroSampleCount_succ_K
#print axioms grandDAG_four_canonical_regimes_cesaroCumulative_chain
#print axioms grandDAG_multiSample_cesaro_bit_and_gate_master_synthesis

end QuantumAlgorithmResearchTests.CouplingCPMultiSampleCesaroSynthesisRegression
