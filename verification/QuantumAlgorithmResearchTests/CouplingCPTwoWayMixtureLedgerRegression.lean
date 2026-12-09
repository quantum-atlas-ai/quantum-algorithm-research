import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGTwoWayMixtureAndConvexScheduleLedger
set_option backward.isDefEq.respectTransparency false
/-!
# Regression Test: Two-Way Convex Mixture & Iterated Seed-Extension Complexity Ledger

Verifies all declarations, zero-extension reduction identities (`d = 0`), marginal per-mixture-bit
(`d ↦ d + 1`) and per-accuracy-bit (`K ↦ K + 1`) growth bounds, `(d, K)`-monotonicity theorems,
five-level and six-level `iteratedConvexMixture` hierarchies, exact `d = 1` (`SwapRefresh3`) and
`d = 2` (`LazyRefresh3`) unification identities, concrete `decide` evaluations across
`d ∈ {0, 1, 2, 3}`, and axiom footprints from `GrandDAGTwoWayMixtureAndConvexScheduleLedger`.
-/

namespace QuantumAlgorithmResearchTests.CouplingCPTwoWayMixtureLedgerRegression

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

-- 1. Typecheck all exported declarations
#check @capacity_of_iteratedConvexMixture
#check @iteratedConvexMixtureMixingSteps
#check @iteratedConvexMixtureCountPrecision
#check @iteratedConvexMixtureAngleBits
#check @pos_iteratedConvexMixtureAngleBits
#check @iteratedConvexMixtureLogHostScale
#check @iteratedConvexMixtureBivariateScale
#check @iteratedConvexMixturePrimitiveEnvelope
#check @iteratedConvexMixtureUniversalEnvelope
#check @iteratedConvexMixturePolyEnvelope
#check @iteratedConvexMixtureAsymptoticEnvelope
#check @iteratedConvexMixtureBivariateEnvelope
#check @iteratedConvexMixtureCountPrecision_zero
#check @iteratedConvexMixtureAngleBits_zero
#check @iteratedConvexMixtureLogHostScale_zero
#check @iteratedConvexMixtureBivariateScale_zero
#check @iteratedConvexMixturePrimitiveEnvelope_zero
#check @iteratedConvexMixtureUniversalEnvelope_zero
#check @iteratedConvexMixturePolyEnvelope_zero
#check @iteratedConvexMixtureAsymptoticEnvelope_zero
#check @iteratedConvexMixtureBivariateEnvelope_zero
#check @iteratedConvexMixtureCountPrecision_add_d
#check @iteratedConvexMixtureCountPrecision_succ_d
#check @iteratedConvexMixtureCountPrecision_add_one_le_succ_d
#check @iteratedConvexMixtureAngleBits_le_succ_d
#check @iteratedConvexMixtureCountPrecision_add_three_le_succ_K
#check @iteratedConvexMixtureAngleBits_add_one_le_succ_K
#check @iteratedConvexMixtureCountPrecision_mono_d
#check @iteratedConvexMixtureAngleBits_mono_d
#check @iteratedConvexMixtureLogHostScale_mono_d
#check @iteratedConvexMixtureBivariateScale_mono_d
#check @iteratedConvexMixtureUniversalEnvelope_mono_d
#check @iteratedConvexMixturePolyEnvelope_mono_d
#check @iteratedConvexMixtureAsymptoticEnvelope_mono_d
#check @iteratedConvexMixtureBivariateEnvelope_mono_d
#check @iteratedConvexMixtureMixingSteps_mono_K
#check @iteratedConvexMixtureCountPrecision_mono_K
#check @iteratedConvexMixtureAngleBits_mono_K
#check @iteratedConvexMixtureLogHostScale_mono_K
#check @iteratedConvexMixtureBivariateScale_mono_K
#check @iteratedConvexMixturePrimitiveEnvelope_mono_K
#check @iteratedConvexMixtureUniversalEnvelope_mono_K
#check @iteratedConvexMixturePolyEnvelope_mono_K
#check @iteratedConvexMixtureAsymptoticEnvelope_mono_K
#check @iteratedConvexMixtureBivariateEnvelope_mono_K
#check @iteratedConvexMixtureLogHostScale_le_bivariateScale
#check @iteratedConvexMixture_envelope_five_level_chain
#check @iteratedConvexMixture_cross_depth_precision_chain
#check @iteratedConvexMixture_six_level_ledger_hierarchy
#check @iteratedConvexMixture_d1_eq_canonicalSwapRefresh3MixingSteps
#check @iteratedConvexMixture_d1_eq_canonicalSwapRefresh3CountPrecision
#check @iteratedConvexMixture_d1_eq_canonicalSwapRefresh3AngleBits
#check @iteratedConvexMixture_d1_eq_canonicalSwapRefresh3LogHostScale
#check @iteratedConvexMixture_d1_eq_canonicalSwapRefresh3BivariateScale
#check @iteratedConvexMixture_d1_eq_canonicalSwapRefresh3PrimitiveEnvelope
#check @iteratedConvexMixture_d1_eq_canonicalSwapRefresh3UniversalEnvelope
#check @iteratedConvexMixture_d1_eq_canonicalSwapRefresh3PolyEnvelope
#check @iteratedConvexMixture_d1_eq_canonicalSwapRefresh3AsymptoticEnvelope
#check @iteratedConvexMixture_d1_eq_canonicalSwapRefresh3BivariateEnvelope
#check @iteratedConvexMixture_d2_eq_canonicalLazyRefresh3MixingSteps
#check @iteratedConvexMixture_d2_eq_canonicalLazyRefresh3CountPrecision
#check @iteratedConvexMixture_d2_eq_canonicalLazyRefresh3AngleBits
#check @iteratedConvexMixture_d2_eq_canonicalLazyRefresh3LogHostScale
#check @iteratedConvexMixture_d2_eq_canonicalLazyRefresh3BivariateScale
#check @iteratedConvexMixture_d2_eq_canonicalLazyRefresh3PrimitiveEnvelope
#check @iteratedConvexMixture_d2_eq_canonicalLazyRefresh3UniversalEnvelope
#check @iteratedConvexMixture_d2_eq_canonicalLazyRefresh3PolyEnvelope
#check @iteratedConvexMixture_d2_eq_canonicalLazyRefresh3AsymptoticEnvelope
#check @iteratedConvexMixture_d2_eq_canonicalLazyRefresh3BivariateEnvelope
#check @canonicalLazyRefresh3CountPrecision_eq_swapRefresh3_add_one
#check @grandDAG_twoWay_mixture_and_convex_schedule_master_synthesis

-- 2. Concrete numerical evaluations across extension depths d ∈ {0, 1, 2, 3}
example :
    iteratedConvexMixtureCountPrecision 0 1 1 5 2 4 1 =
      iteratedConvexMixtureCountPrecision 0 0 1 5 2 4 1 + 1 ∧
    iteratedConvexMixtureCountPrecision 0 2 1 5 2 4 1 =
      iteratedConvexMixtureCountPrecision 0 1 1 5 2 4 1 + 1 ∧
    iteratedConvexMixtureCountPrecision 0 3 1 5 2 4 1 =
      iteratedConvexMixtureCountPrecision 0 2 1 5 2 4 1 + 1 ∧
    iteratedConvexMixtureCountPrecision 0 1 1 5 2 4 1 =
      canonicalSwapRefresh3CountPrecision 5 1 ∧
    iteratedConvexMixtureCountPrecision 0 2 1 5 2 4 1 =
      canonicalLazyRefresh3CountPrecision 5 1 := by
  decide

example :
    iteratedConvexMixtureLogHostScale 2 4 1 0 0 0 1 5 2 4 1 <
      iteratedConvexMixtureLogHostScale 2 4 1 0 0 1 1 5 2 4 1 ∧
    iteratedConvexMixtureLogHostScale 2 4 1 0 0 1 1 5 2 4 1 <
      iteratedConvexMixtureLogHostScale 2 4 1 0 0 2 1 5 2 4 1 ∧
    iteratedConvexMixtureLogHostScale 2 4 1 0 0 2 1 5 2 4 1 <
      iteratedConvexMixtureLogHostScale 2 4 1 0 0 3 1 5 2 4 1 := by
  decide

example :
    (iteratedConvexMixturePolyEnvelope 2 4 1 0 0 0 1 1 1 5 2 4 1).wordGates <
      (iteratedConvexMixturePolyEnvelope 2 4 1 0 0 1 1 1 1 5 2 4 1).wordGates ∧
    (iteratedConvexMixturePolyEnvelope 2 4 1 0 0 1 1 1 1 5 2 4 1).wordGates <
      (iteratedConvexMixturePolyEnvelope 2 4 1 0 0 2 1 1 1 5 2 4 1).wordGates ∧
    (iteratedConvexMixturePolyEnvelope 2 4 1 0 0 2 1 1 1 5 2 4 1).wordGates <
      (iteratedConvexMixturePolyEnvelope 2 4 1 0 0 3 1 1 1 5 2 4 1).wordGates ∧
    (iteratedConvexMixtureBivariateEnvelope 2 4 1 0 0 1 1 1 1 5 2 4 1).wordGates =
      (canonicalSwapRefresh3BivariateEnvelope 1 1 4 5 1).wordGates ∧
    (iteratedConvexMixtureBivariateEnvelope 2 4 1 0 0 2 1 1 1 5 2 4 1).wordGates =
      (canonicalLazyRefresh3BivariateEnvelope 1 1 4 5 1).wordGates := by
  decide

-- 3. Axiom footprint checks
#print axioms capacity_of_iteratedConvexMixture
#print axioms iteratedConvexMixtureCountPrecision_add_d
#print axioms iteratedConvexMixtureCountPrecision_succ_d
#print axioms iteratedConvexMixtureCountPrecision_add_one_le_succ_d
#print axioms iteratedConvexMixtureAngleBits_le_succ_d
#print axioms iteratedConvexMixtureCountPrecision_add_three_le_succ_K
#print axioms iteratedConvexMixtureAngleBits_add_one_le_succ_K
#print axioms iteratedConvexMixtureCountPrecision_mono_d
#print axioms iteratedConvexMixtureAngleBits_mono_d
#print axioms iteratedConvexMixtureLogHostScale_mono_d
#print axioms iteratedConvexMixtureBivariateScale_mono_d
#print axioms iteratedConvexMixtureUniversalEnvelope_mono_d
#print axioms iteratedConvexMixturePolyEnvelope_mono_d
#print axioms iteratedConvexMixtureAsymptoticEnvelope_mono_d
#print axioms iteratedConvexMixtureBivariateEnvelope_mono_d
#print axioms iteratedConvexMixturePrimitiveEnvelope_mono_K
#print axioms iteratedConvexMixtureUniversalEnvelope_mono_K
#print axioms iteratedConvexMixturePolyEnvelope_mono_K
#print axioms iteratedConvexMixtureAsymptoticEnvelope_mono_K
#print axioms iteratedConvexMixtureBivariateEnvelope_mono_K
#print axioms iteratedConvexMixture_envelope_five_level_chain
#print axioms iteratedConvexMixture_cross_depth_precision_chain
#print axioms iteratedConvexMixture_six_level_ledger_hierarchy
#print axioms canonicalLazyRefresh3CountPrecision_eq_swapRefresh3_add_one
#print axioms grandDAG_twoWay_mixture_and_convex_schedule_master_synthesis

end QuantumAlgorithmResearchTests.CouplingCPTwoWayMixtureLedgerRegression
