import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCanonicalParameterElimination
set_option backward.isDefEq.respectTransparency false
/-!
# Regression Test: Canonical Parameter Elimination & $(m, K)$ / $(B, N_\varepsilon, K)$ Six-Level Complexity Envelopes

Verifies all declarations, monotonicity theorems, five-level and six-level parameter-eliminated
execution complexity hierarchies, canonical G2 endpoints, concrete numerical `decide` checks,
and axiom footprints from `GrandDAGCanonicalParameterElimination`.
-/

namespace QuantumAlgorithmResearchTests.CouplingCPCanonicalParameterEliminationRegression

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

-- 1. Typecheck all declarations
#check @canonicalCoalescingCountPrecision
#check @canonicalCoalescingAngleBits
#check @pos_canonicalCoalescingAngleBits
#check @canonicalCoalescingMixingSteps
#check @canonicalCoalescingLogHostScale
#check @canonicalCoalescingBivariateScale
#check @canonicalCoalescingPrimitiveEnvelope
#check @canonicalCoalescingUniversalEnvelope
#check @canonicalCoalescingPolyEnvelope
#check @canonicalCoalescingAsymptoticEnvelope
#check @canonicalCoalescingBivariateEnvelope
#check @canonicalCoalescingCountPrecision_mono
#check @canonicalCoalescingAngleBits_mono
#check @canonicalCoalescingMixingSteps_mono
#check @canonicalCoalescingLogHostScale_mono
#check @canonicalCoalescingBivariateScale_mono
#check @canonicalCoalescingPolyEnvelope_mono
#check @canonicalCoalescingAsymptoticEnvelope_mono
#check @canonicalCoalescingBivariateEnvelope_mono
#check @canonicalCoalescingLogHostScale_le_bivariateScale
#check @canonicalCoalescing_envelope_five_level_chain
#check @canonicalCoalescing_six_level_parameter_eliminated_hierarchy
#check @canonicalSwapRefresh3CountPrecision
#check @canonicalSwapRefresh3AngleBits
#check @pos_canonicalSwapRefresh3AngleBits
#check @canonicalSwapRefresh3MixingSteps
#check @canonicalSwapRefresh3LogHostScale
#check @canonicalSwapRefresh3BivariateScale
#check @canonicalSwapRefresh3PrimitiveEnvelope
#check @canonicalSwapRefresh3UniversalEnvelope
#check @canonicalSwapRefresh3PolyEnvelope
#check @canonicalSwapRefresh3AsymptoticEnvelope
#check @canonicalSwapRefresh3BivariateEnvelope
#check @canonicalSwapRefresh3CountPrecision_mono
#check @canonicalSwapRefresh3AngleBits_mono
#check @canonicalSwapRefresh3MixingSteps_mono
#check @canonicalSwapRefresh3LogHostScale_mono
#check @canonicalSwapRefresh3BivariateScale_mono
#check @canonicalSwapRefresh3PolyEnvelope_mono
#check @canonicalSwapRefresh3AsymptoticEnvelope_mono
#check @canonicalSwapRefresh3BivariateEnvelope_mono
#check @canonicalSwapRefresh3LogHostScale_le_bivariateScale
#check @canonicalSwapRefresh3_envelope_five_level_chain
#check @canonicalSwapRefresh3_six_level_parameter_eliminated_hierarchy
#check @uniformCoalescingSource_parameter_eliminated_six_level_endpoint
#check @swapRefresh3_B_pos
#check @swapRefreshSource3_parameter_eliminated_six_level_endpoint
#check @grandDAG_canonical_parameter_elimination_master_synthesis

-- 2. Concrete numerical decide checks
example : canonicalCoalescingLogHostScale 1 2 ≤ canonicalCoalescingBivariateScale 1 2 := by
  decide

example : canonicalCoalescingLogHostScale 1 2 ≤ canonicalCoalescingLogHostScale 2 3 := by
  decide

example : canonicalSwapRefresh3LogHostScale 2 3 2 ≤ canonicalSwapRefresh3BivariateScale 2 3 2 := by
  decide

example : canonicalSwapRefresh3LogHostScale 2 3 2 ≤ canonicalSwapRefresh3LogHostScale 3 4 3 := by
  decide

example :
    (canonicalCoalescingPolyEnvelope 1 1 1 2).wordGates ≤
      (canonicalCoalescingAsymptoticEnvelope 1 1 1 2).wordGates := by
  decide

example :
    (canonicalSwapRefresh3PolyEnvelope 1 1 2 3 2).wordGates ≤
      (canonicalSwapRefresh3AsymptoticEnvelope 1 1 2 3 2).wordGates := by
  decide

-- 3. Axiom footprint checks
#print axioms canonicalCoalescingLogHostScale_mono
#print axioms canonicalCoalescingBivariateScale_mono
#print axioms canonicalCoalescingPolyEnvelope_mono
#print axioms canonicalCoalescingAsymptoticEnvelope_mono
#print axioms canonicalCoalescingBivariateEnvelope_mono
#print axioms canonicalCoalescing_envelope_five_level_chain
#print axioms canonicalCoalescing_six_level_parameter_eliminated_hierarchy
#print axioms canonicalSwapRefresh3LogHostScale_mono
#print axioms canonicalSwapRefresh3BivariateScale_mono
#print axioms canonicalSwapRefresh3PolyEnvelope_mono
#print axioms canonicalSwapRefresh3AsymptoticEnvelope_mono
#print axioms canonicalSwapRefresh3BivariateEnvelope_mono
#print axioms canonicalSwapRefresh3_envelope_five_level_chain
#print axioms canonicalSwapRefresh3_six_level_parameter_eliminated_hierarchy
#print axioms uniformCoalescingSource_parameter_eliminated_six_level_endpoint
#print axioms swapRefreshSource3_parameter_eliminated_six_level_endpoint
#print axioms grandDAG_canonical_parameter_elimination_master_synthesis

end QuantumAlgorithmResearchTests.CouplingCPCanonicalParameterEliminationRegression
