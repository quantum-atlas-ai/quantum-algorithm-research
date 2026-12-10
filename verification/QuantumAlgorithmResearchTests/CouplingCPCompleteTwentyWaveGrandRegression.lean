import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanCompleteTwentyWaveGrandSynthesis
set_option backward.isDefEq.respectTransparency false
namespace QuantumAlgorithmResearchTests.CouplingCPCompleteTwentyWaveGrandRegression

set_option autoImplicit false
set_option warningAsError true


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGUniversalRegisteredScan
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLazyRefreshAndMultiRegimeLedger
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGPrecisionToGateAndBitCostBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGTwoWayMixtureAndConvexScheduleLedger
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCesaroHorizonAndTotalBitBudget
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCesaroCumulativeGateAndHostEnvelope
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSpectralContractionAndVarianceBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralCesaroMixingAndProjectorSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumCoherenceDecayAndSpectralProjector
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralConvexMixturePoincareAndErgodicSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralMultiStepDirichletAndCesaroVarianceBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleRayleighQuotientAndSpectralGap
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleEvenPowerPositivityAndDirichlet
open Matrix
open scoped BigOperators ComplexOrder

/-! ## 1. Typecheck all exported Wave 21C master endpoints -/

#check @cesaroCumulative_envelope_and_sharedRational_rayleigh_endpoint
#check @reversible_evenPower_dirichlet_and_swapLazyRefresh3_cumulative_endpoint
#check @registered_scan_complete_twenty_wave_ten_pillar_grand_synthesis

/-! ## 2. Concrete specializations of cesaroCumulative_envelope_and_sharedRational_rayleigh_endpoint -/

theorem check_cesaroCumulative_envelope_and_sharedRational_rayleigh_endpoint
    (C_init C_loop B N_ε K : ℕ) :
    iteratedConvexMixtureCesaroCumulativeBivariateEnvelope 2 B 1 0 0 1 C_init C_loop 1 N_ε 2 4 K =
      canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope C_init C_loop B N_ε K ∧
    iteratedConvexMixtureCesaroCumulativeBivariateEnvelope 2 B 1 0 0 2 C_init C_loop 1 N_ε 2 4 K =
      canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope C_init C_loop B N_ε K ∧
    (canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope C_init C_loop B N_ε K).Le
      (canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope C_init C_loop B N_ε K) := by
  exact cesaroCumulative_envelope_and_sharedRational_rayleigh_endpoint.1.2.2
    C_init C_init C_loop C_loop B B N_ε N_ε K K
    (le_refl C_init) (le_refl C_loop) (le_refl B) (le_refl N_ε) (le_refl K)

/-! ## 3. Concrete specializations of reversible_evenPower_dirichlet_and_swapLazyRefresh3_cumulative_endpoint -/

theorem check_reversible_evenPower_dirichlet_and_swapLazyRefresh3_cumulative_endpoint
    (t C_init C_loop B N_ε K : ℕ) (f : Fin 3 → ℝ) :
    0 ≤ stationaryInner swapLaw3.prob f (iterKernelAct swapSource3 (2 * t) f) ∧
    (stationaryExpectation swapLaw3.prob f) ^ 2 ≤
      stationaryInner swapLaw3.prob f (iterKernelAct swapSource3 (2 * t) f) ∧
    stationaryInner swapLaw3.prob f (iterKernelAct swapSource3 (2 * t) f) ≤
      stationaryInner swapLaw3.prob f f ∧
    iterDirichletEnergy swapSource3 swapLaw3.prob (2 * t) f =
      stationaryVariance swapLaw3.prob f -
        stationaryVariance swapLaw3.prob (iterKernelAct swapSource3 t f) ∧
    (1 - (1 - (1 / 2 : ℝ)) ^ (2 * t)) * stationaryVariance swapLaw3.prob f ≤
      iterDirichletEnergy
        (lazyRefreshSource swapSource3 swapLaw3 (1 / 3 : ℝ) (1 / 2 : ℝ)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        swapLaw3.prob (2 * t) f ∧
    cesaroDirichletEnergy swapSource3 swapLaw3.prob t f =
      (t + 1 : ℝ)⁻¹ *
        ∑ k ∈ Finset.range (t + 1), iterDirichletEnergy swapSource3 swapLaw3.prob k f ∧
    (canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope C_init C_loop B N_ε K).Le
      (canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope C_init C_loop B N_ε K) := by
  have hSwap := reversible_evenPower_dirichlet_and_swapLazyRefresh3_cumulative_endpoint.2.1
    (1 / 3 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_refl t) f
  have hCum := reversible_evenPower_dirichlet_and_swapLazyRefresh3_cumulative_endpoint.2.2.1
    2 B 1 0 0 1 C_init C_init C_loop C_loop B B N_ε N_ε K K 1 N_ε 2 4 K
    (le_refl C_init) (le_refl C_loop) (le_refl B) (le_refl N_ε) (le_refl K)
  exact ⟨hSwap.1, hSwap.2.1, hSwap.2.2.1, hSwap.2.2.2.2.1,
    hSwap.2.2.2.2.2.2.2.1, hSwap.2.2.2.2.2.2.2.2, hCum.2.2.1⟩

/-! ## 4. Concrete specializations of registered_scan_complete_twenty_wave_ten_pillar_grand_synthesis -/

theorem check_registered_scan_complete_twenty_wave_ten_pillar_grand_synthesis
    (t C_init C_loop B N_ε K : ℕ) (f : Fin 3 → ℝ) :
    GeneralChannelEndpoint ∧
    0 ≤ stationaryInner swapLaw3.prob f (iterKernelAct swapSource3 (2 * t) f) ∧
    iterDirichletEnergy swapSource3 swapLaw3.prob (2 * t) f =
      stationaryVariance swapLaw3.prob f -
        stationaryVariance swapLaw3.prob (iterKernelAct swapSource3 t f) ∧
    cesaroDirichletEnergy swapSource3 swapLaw3.prob t f =
      (t + 1 : ℝ)⁻¹ *
        ∑ k ∈ Finset.range (t + 1), iterDirichletEnergy swapSource3 swapLaw3.prob k f ∧
    (canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope C_init C_loop B N_ε K).Le
      (canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope C_init C_loop B N_ε K) := by
  obtain ⟨hP1, _, _, _, _, _, _, _, _, hP10⟩ :=
    registered_scan_complete_twenty_wave_ten_pillar_grand_synthesis
  have hSwap := hP10.2.2.2.1
    (1 / 3 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_refl t) f
  have hCum := hP10.1.2.2 C_init C_init C_loop C_loop B B N_ε N_ε K K
    (le_refl C_init) (le_refl C_loop) (le_refl B) (le_refl N_ε) (le_refl K)
  exact ⟨hP1.1, hSwap.1, hSwap.2.2.2.2.1, hSwap.2.2.2.2.2.2.2.2, hCum.2.2⟩

theorem check_namespace_exports :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan.cesaroCumulative_envelope_and_sharedRational_rayleigh_endpoint =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.cesaroCumulative_envelope_and_sharedRational_rayleigh_endpoint ∧
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan.cesaroCumulative_envelope_and_sharedRational_rayleigh_endpoint =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.cesaroCumulative_envelope_and_sharedRational_rayleigh_endpoint ∧
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan.reversible_evenPower_dirichlet_and_swapLazyRefresh3_cumulative_endpoint =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.reversible_evenPower_dirichlet_and_swapLazyRefresh3_cumulative_endpoint ∧
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan.registered_scan_complete_twenty_wave_ten_pillar_grand_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.registered_scan_complete_twenty_wave_ten_pillar_grand_synthesis :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 5. Axiom footprint checks -/

#print axioms cesaroCumulative_envelope_and_sharedRational_rayleigh_endpoint
#print axioms reversible_evenPower_dirichlet_and_swapLazyRefresh3_cumulative_endpoint
#print axioms registered_scan_complete_twenty_wave_ten_pillar_grand_synthesis
#print axioms check_cesaroCumulative_envelope_and_sharedRational_rayleigh_endpoint
#print axioms check_reversible_evenPower_dirichlet_and_swapLazyRefresh3_cumulative_endpoint
#print axioms check_registered_scan_complete_twenty_wave_ten_pillar_grand_synthesis
#print axioms check_namespace_exports

end QuantumAlgorithmResearchTests.CouplingCPCompleteTwentyWaveGrandRegression
