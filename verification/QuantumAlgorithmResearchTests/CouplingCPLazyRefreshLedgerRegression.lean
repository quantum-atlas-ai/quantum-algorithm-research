import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGLazyRefreshAndMultiRegimeLedger
set_option backward.isDefEq.respectTransparency false
/-!
# Regression Test: Rational Refresh-Horizon Schedules, 3-State Lazy-Refresh Hierarchy, and Multi-Regime Dominance

Verifies all declarations, `den`-monotonicity theorems, five-level and six-level canonical
3-state lazy-refresh execution complexity hierarchies, cross-regime monotonic comparison
theorems (`SwapRefresh3 ≤ LazyRefresh3` and `Coalescing(N_ε = 1) ≤ RefreshHorizon(den)`),
concrete numerical `decide` checks at `(B = 4, N_ε = 5, K = 1)`, and axiom footprints from
`GrandDAGLazyRefreshAndMultiRegimeLedger`.
-/

namespace QuantumAlgorithmResearchTests.CouplingCPLazyRefreshLedgerRegression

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

-- 1. Typecheck all declarations
#check @primitiveExecutionEnvelope_mono
#check @logarithmicPrimitiveEnvelope_mono
#check @universalExecutionEnvelope_mono
#check @logarithmicUniversalEnvelope_mono
#check @rationalRefreshHorizonMixingSteps
#check @rationalRefreshHorizonCountPrecision
#check @rationalRefreshHorizonAngleBits
#check @pos_rationalRefreshHorizonAngleBits
#check @rationalRefreshHorizonLogHostScale
#check @rationalRefreshHorizonBivariateScale
#check @rationalRefreshHorizonPrimitiveEnvelope
#check @rationalRefreshHorizonUniversalEnvelope
#check @rationalRefreshHorizonPolyEnvelope
#check @rationalRefreshHorizonAsymptoticEnvelope
#check @rationalRefreshHorizonBivariateEnvelope
#check @rationalRefreshHorizonMixingSteps_mono_den
#check @rationalRefreshHorizonCountPrecision_mono_den
#check @rationalRefreshHorizonAngleBits_mono_den
#check @rationalRefreshHorizonLogHostScale_mono_den
#check @rationalRefreshHorizonBivariateScale_mono_den
#check @rationalRefreshHorizonPrimitiveEnvelope_mono_den
#check @rationalRefreshHorizonUniversalEnvelope_mono_den
#check @rationalRefreshHorizonPolyEnvelope_mono_den
#check @rationalRefreshHorizonAsymptoticEnvelope_mono_den
#check @rationalRefreshHorizonBivariateEnvelope_mono_den
#check @rationalRefreshHorizonLogHostScale_le_bivariateScale
#check @rationalRefreshHorizon_envelope_five_level_chain
#check @canonicalLazyRefresh3CountPrecision
#check @canonicalLazyRefresh3AngleBits
#check @pos_canonicalLazyRefresh3AngleBits
#check @canonicalLazyRefresh3MixingSteps
#check @canonicalLazyRefresh3LogHostScale
#check @canonicalLazyRefresh3BivariateScale
#check @canonicalLazyRefresh3PrimitiveEnvelope
#check @canonicalLazyRefresh3UniversalEnvelope
#check @canonicalLazyRefresh3PolyEnvelope
#check @canonicalLazyRefresh3AsymptoticEnvelope
#check @canonicalLazyRefresh3BivariateEnvelope
#check @canonicalLazyRefresh3CountPrecision_mono
#check @canonicalLazyRefresh3AngleBits_mono
#check @canonicalLazyRefresh3MixingSteps_mono
#check @canonicalLazyRefresh3LogHostScale_mono
#check @canonicalLazyRefresh3BivariateScale_mono
#check @canonicalLazyRefresh3PrimitiveEnvelope_mono
#check @canonicalLazyRefresh3UniversalEnvelope_mono
#check @canonicalLazyRefresh3PolyEnvelope_mono
#check @canonicalLazyRefresh3AsymptoticEnvelope_mono
#check @canonicalLazyRefresh3BivariateEnvelope_mono
#check @canonicalLazyRefresh3LogHostScale_le_bivariateScale
#check @canonicalLazyRefresh3_envelope_five_level_chain
#check @canonicalLazyRefresh3_six_level_parameter_eliminated_hierarchy
#check @canonicalSwapRefresh3MixingSteps_eq_lazyRefresh3
#check @canonicalSwapRefresh3MixingSteps_le_lazyRefresh3
#check @canonicalSwapRefresh3CountPrecision_le_lazyRefresh3
#check @canonicalSwapRefresh3AngleBits_le_lazyRefresh3
#check @canonicalSwapRefresh3LogHostScale_le_lazyRefresh3
#check @canonicalSwapRefresh3BivariateScale_le_lazyRefresh3
#check @canonicalSwapRefresh3UniversalEnvelope_le_lazyRefresh3
#check @canonicalSwapRefresh3PrimitiveEnvelope_le_lazyRefresh3Universal
#check @canonicalSwapRefresh3PolyEnvelope_le_lazyRefresh3
#check @canonicalSwapRefresh3AsymptoticEnvelope_le_lazyRefresh3
#check @canonicalSwapRefresh3BivariateEnvelope_le_lazyRefresh3
#check @canonicalCoalescing_le_rationalRefreshHorizon
#check @grandDAG_four_canonical_regimes_monotonic_chain
#check @grandDAG_lazyRefresh_and_multiRegime_master_synthesis

-- 2. Concrete numerical decide tests comparing SwapRefresh3 (R = 2, p = 1) vs. LazyRefresh3 (R = 3, p = 2) at (B = 4, N_ε = 5, K = 1)
example : canonicalSwapRefresh3MixingSteps 5 1 = 30 ∧
    canonicalLazyRefresh3MixingSteps 5 1 = 30 := by decide

example : canonicalSwapRefresh3CountPrecision 5 1 < canonicalLazyRefresh3CountPrecision 5 1 := by
  decide

example : canonicalSwapRefresh3AngleBits 5 1 ≤ canonicalLazyRefresh3AngleBits 5 1 ∧
    canonicalLazyRefresh3AngleBits 5 1 < canonicalLazyRefresh3AngleBits 20 1 := by
  decide

example : canonicalSwapRefresh3LogHostScale 4 5 1 < canonicalLazyRefresh3LogHostScale 4 5 1 ∧
    canonicalLazyRefresh3LogHostScale 4 5 1 ≤ canonicalLazyRefresh3BivariateScale 4 5 1 ∧
    canonicalSwapRefresh3BivariateScale 4 5 1 < canonicalLazyRefresh3BivariateScale 4 5 1 := by
  decide

example :
    (canonicalSwapRefresh3PolyEnvelope 1 1 4 5 1).wordGates <
      (canonicalLazyRefresh3PolyEnvelope 1 1 4 5 1).wordGates ∧
    (canonicalLazyRefresh3PolyEnvelope 1 1 4 5 1).wordGates ≤
      (canonicalLazyRefresh3AsymptoticEnvelope 1 1 4 5 1).wordGates ∧
    (canonicalLazyRefresh3AsymptoticEnvelope 1 1 4 5 1).wordGates ≤
      (canonicalLazyRefresh3BivariateEnvelope 1 1 4 5 1).wordGates ∧
    (canonicalSwapRefresh3BivariateEnvelope 1 1 4 5 1).wordGates <
      (canonicalLazyRefresh3BivariateEnvelope 1 1 4 5 1).wordGates ∧
    (canonicalLazyRefresh3BivariateEnvelope 1 1 4 5 1).wordGates <
      (canonicalLazyRefresh3BivariateEnvelope 1 1 4 10 1).wordGates := by
  decide

-- 3. Axiom footprint checks
#print axioms primitiveExecutionEnvelope_mono
#print axioms logarithmicPrimitiveEnvelope_mono
#print axioms universalExecutionEnvelope_mono
#print axioms logarithmicUniversalEnvelope_mono
#print axioms rationalRefreshHorizonPrimitiveEnvelope_mono_den
#print axioms rationalRefreshHorizonUniversalEnvelope_mono_den
#print axioms rationalRefreshHorizonPolyEnvelope_mono_den
#print axioms rationalRefreshHorizonAsymptoticEnvelope_mono_den
#print axioms rationalRefreshHorizonBivariateEnvelope_mono_den
#print axioms rationalRefreshHorizon_envelope_five_level_chain
#print axioms canonicalLazyRefresh3PrimitiveEnvelope_mono
#print axioms canonicalLazyRefresh3UniversalEnvelope_mono
#print axioms canonicalLazyRefresh3PolyEnvelope_mono
#print axioms canonicalLazyRefresh3AsymptoticEnvelope_mono
#print axioms canonicalLazyRefresh3BivariateEnvelope_mono
#print axioms canonicalLazyRefresh3_envelope_five_level_chain
#print axioms canonicalLazyRefresh3_six_level_parameter_eliminated_hierarchy
#print axioms canonicalSwapRefresh3UniversalEnvelope_le_lazyRefresh3
#print axioms canonicalSwapRefresh3PrimitiveEnvelope_le_lazyRefresh3Universal
#print axioms canonicalSwapRefresh3PolyEnvelope_le_lazyRefresh3
#print axioms canonicalSwapRefresh3AsymptoticEnvelope_le_lazyRefresh3
#print axioms canonicalSwapRefresh3BivariateEnvelope_le_lazyRefresh3
#print axioms canonicalCoalescing_le_rationalRefreshHorizon
#print axioms grandDAG_four_canonical_regimes_monotonic_chain
#print axioms grandDAG_lazyRefresh_and_multiRegime_master_synthesis

end QuantumAlgorithmResearchTests.CouplingCPLazyRefreshLedgerRegression
