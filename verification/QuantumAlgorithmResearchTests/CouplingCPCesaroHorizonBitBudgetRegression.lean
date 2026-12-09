import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCesaroHorizonAndTotalBitBudget
set_option backward.isDefEq.respectTransparency false
/-!
# Regression Test: Cesàro Horizon Sample Counts, Total Per-Slot Bit-Width Budgets, and Subtrajectory Uniform Horizon Dominance

Verifies all declarations, Cesàro sample-count formulas, two-sided per-mixture-bit and
per-accuracy-bit total bit-width sandwich bounds, canonical 3-state refresh vs. lazy-refresh total
bit-width identities, five-level Cesàro subtrajectory horizon dominance, concrete `decide`
numerical checks, and axiom footprints from `GrandDAGCesaroHorizonAndTotalBitBudget`.
-/

namespace QuantumAlgorithmResearchTests.CouplingCPCesaroHorizonBitBudgetRegression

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

-- 1. Typecheck all exported declarations
#check @iteratedConvexMixtureMixingSteps_eq
#check @iteratedConvexMixtureMixingSteps_succ_K
#check @iteratedConvexMixtureMixingSteps_mono_N_ε
#check @iteratedConvexMixtureCesaroSampleCount
#check @iteratedConvexMixtureCesaroSampleCount_eq
#check @iteratedConvexMixtureCesaroSampleCount_succ_K
#check @pos_iteratedConvexMixtureCesaroSampleCount
#check @iteratedConvexMixtureCesaroSampleCount_mono_K
#check @iteratedConvexMixtureCesaroSampleCount_mono_N_ε
#check @nat_size_succ_le
#check @iteratedConvexMixtureAngleBits_le_succ_d_add_one
#check @iteratedConvexMixtureTotalBitWidth
#check @pos_iteratedConvexMixtureTotalBitWidth
#check @iteratedConvexMixtureTotalBitWidth_zero
#check @iteratedConvexMixtureTotalBitWidth_add_one_le_succ_d
#check @iteratedConvexMixtureTotalBitWidth_le_succ_d_add_two
#check @iteratedConvexMixtureTotalBitWidth_add_four_le_succ_K
#check @iteratedConvexMixtureTotalBitWidth_mono_d
#check @iteratedConvexMixtureTotalBitWidth_mono_K
#check @canonicalCoalescingTotalBitWidth
#check @canonicalSwapRefresh3TotalBitWidth
#check @canonicalLazyRefresh3TotalBitWidth
#check @canonicalCoalescingTotalBitWidth_mono
#check @canonicalSwapRefresh3TotalBitWidth_mono
#check @canonicalLazyRefresh3TotalBitWidth_mono
#check @iteratedConvexMixture_d1_totalBitWidth_eq_canonicalSwapRefresh3
#check @iteratedConvexMixture_d2_totalBitWidth_eq_canonicalLazyRefresh3
#check @canonicalSwapRefresh3TotalBitWidth_add_one_le_lazyRefresh3
#check @canonicalLazyRefresh3TotalBitWidth_le_swapRefresh3_add_two
#check @iteratedConvexMixtureSubtrajectoryPrimitiveEnvelope
#check @iteratedConvexMixtureSubtrajectoryUniversalEnvelope
#check @iteratedConvexMixtureSubtrajectoryPolyEnvelope
#check @iteratedConvexMixtureSubtrajectoryAsymptoticEnvelope
#check @iteratedConvexMixtureSubtrajectoryBivariateEnvelope
#check @subtrajectory_le_iteratedConvexMixturePrimitiveEnvelope
#check @subtrajectory_le_iteratedConvexMixtureUniversalEnvelope
#check @subtrajectory_le_iteratedConvexMixturePolyEnvelope
#check @subtrajectory_le_iteratedConvexMixtureAsymptoticEnvelope
#check @subtrajectory_le_iteratedConvexMixtureBivariateEnvelope
#check @subtrajectory_five_level_horizon_dominance
#check @grandDAG_cesaro_horizon_and_total_bit_budget_master_synthesis

-- 2. Concrete numerical evaluations across (d, N_ε, K) and subtrajectory lengths s
example :
    iteratedConvexMixtureCesaroSampleCount 1 5 2 1 = 31 ∧
    iteratedConvexMixtureCesaroSampleCount 1 5 2 2 = 41 ∧
    iteratedConvexMixtureCesaroSampleCount 1 5 2 3 = 51 ∧
    iteratedConvexMixtureCesaroSampleCount 1 5 2 4 = 61 := by
  decide

example :
    iteratedConvexMixtureTotalBitWidth 0 0 1 5 2 4 1 + 1 ≤
      iteratedConvexMixtureTotalBitWidth 0 1 1 5 2 4 1 ∧
    iteratedConvexMixtureTotalBitWidth 0 1 1 5 2 4 1 ≤
      iteratedConvexMixtureTotalBitWidth 0 0 1 5 2 4 1 + 2 ∧
    iteratedConvexMixtureTotalBitWidth 0 1 1 5 2 4 1 =
      canonicalSwapRefresh3TotalBitWidth 5 1 ∧
    iteratedConvexMixtureTotalBitWidth 0 2 1 5 2 4 1 =
      canonicalLazyRefresh3TotalBitWidth 5 1 ∧
    canonicalSwapRefresh3TotalBitWidth 5 1 + 1 ≤
      canonicalLazyRefresh3TotalBitWidth 5 1 ∧
    canonicalLazyRefresh3TotalBitWidth 5 1 ≤
      canonicalSwapRefresh3TotalBitWidth 5 1 + 2 ∧
    canonicalSwapRefresh3TotalBitWidth 5 1 + 4 ≤
      canonicalSwapRefresh3TotalBitWidth 5 2 := by
  decide

example :
    (iteratedConvexMixtureSubtrajectoryPolyEnvelope 2 4 1 0 0 2 1 1 1 5 2 4 1 0).quantumGates <
      (iteratedConvexMixtureSubtrajectoryPolyEnvelope 2 4 1 0 0 2 1 1 1 5 2 4 1 15).quantumGates ∧
    (iteratedConvexMixtureSubtrajectoryPolyEnvelope 2 4 1 0 0 2 1 1 1 5 2 4 1 15).quantumGates <
      (iteratedConvexMixturePolyEnvelope 2 4 1 0 0 2 1 1 1 5 2 4 1).quantumGates ∧
    (iteratedConvexMixtureSubtrajectoryBivariateEnvelope 2 4 1 0 0 2 1 1 1 5 2 4 1 15).driverLoopBudgetBits <
      (iteratedConvexMixtureBivariateEnvelope 2 4 1 0 0 2 1 1 1 5 2 4 1).driverLoopBudgetBits := by
  decide

-- 3. Axiom footprint checks
#print axioms iteratedConvexMixtureMixingSteps_eq
#print axioms iteratedConvexMixtureMixingSteps_succ_K
#print axioms iteratedConvexMixtureCesaroSampleCount_eq
#print axioms iteratedConvexMixtureCesaroSampleCount_succ_K
#print axioms iteratedConvexMixtureCesaroSampleCount_mono_K
#print axioms iteratedConvexMixtureCesaroSampleCount_mono_N_ε
#print axioms nat_size_succ_le
#print axioms iteratedConvexMixtureAngleBits_le_succ_d_add_one
#print axioms iteratedConvexMixtureTotalBitWidth_add_one_le_succ_d
#print axioms iteratedConvexMixtureTotalBitWidth_le_succ_d_add_two
#print axioms iteratedConvexMixtureTotalBitWidth_add_four_le_succ_K
#print axioms iteratedConvexMixtureTotalBitWidth_mono_d
#print axioms iteratedConvexMixtureTotalBitWidth_mono_K
#print axioms canonicalSwapRefresh3TotalBitWidth_add_one_le_lazyRefresh3
#print axioms canonicalLazyRefresh3TotalBitWidth_le_swapRefresh3_add_two
#print axioms subtrajectory_le_iteratedConvexMixturePrimitiveEnvelope
#print axioms subtrajectory_le_iteratedConvexMixtureUniversalEnvelope
#print axioms subtrajectory_le_iteratedConvexMixturePolyEnvelope
#print axioms subtrajectory_le_iteratedConvexMixtureAsymptoticEnvelope
#print axioms subtrajectory_le_iteratedConvexMixtureBivariateEnvelope
#print axioms subtrajectory_five_level_horizon_dominance
#print axioms grandDAG_cesaro_horizon_and_total_bit_budget_master_synthesis

end QuantumAlgorithmResearchTests.CouplingCPCesaroHorizonBitBudgetRegression
