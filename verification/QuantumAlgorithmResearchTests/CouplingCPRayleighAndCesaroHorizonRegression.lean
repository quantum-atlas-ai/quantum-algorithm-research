import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanRayleighAndCesaroHorizonSynthesis
set_option backward.isDefEq.respectTransparency false
namespace QuantumAlgorithmResearchTests.CouplingCPRayleighAndCesaroHorizonRegression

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
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSpectralContractionAndVarianceBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralCesaroMixingAndProjectorSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumCoherenceDecayAndSpectralProjector
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralConvexMixturePoincareAndErgodicSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralMultiStepDirichletAndCesaroVarianceBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleRayleighQuotientAndSpectralGap
open Matrix
open scoped BigOperators ComplexOrder

/-! ## 1. Typecheck all exported Wave 20C master endpoints -/

#check @cesaroHorizon_bitBudget_and_compiled_observable_endpoint
#check @reversible_rayleigh_quotient_and_swapLazyRefresh3_endpoint
#check @registered_scan_rayleigh_and_cesaro_horizon_nine_pillar_synthesis

/-! ## 2. Concrete specializations of cesaroHorizon_bitBudget_and_compiled_observable_endpoint -/

theorem check_cesaroHorizon_bitBudget_and_compiled_observable_endpoint
    (p d r_step N_ε B_c B_M K : ℕ) :
    iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K =
      r_step * N_ε * (B_c + 2 * (K + 1)) + 1 ∧
    iteratedConvexMixtureTotalBitWidth p d r_step N_ε B_c B_M K + 1 ≤
      iteratedConvexMixtureTotalBitWidth p (d + 1) r_step N_ε B_c B_M K ∧
    iteratedConvexMixtureTotalBitWidth p (d + 1) r_step N_ε B_c B_M K ≤
      iteratedConvexMixtureTotalBitWidth p d r_step N_ε B_c B_M K + 2 ∧
    canonicalSwapRefresh3TotalBitWidth N_ε K + 1 ≤
      canonicalLazyRefresh3TotalBitWidth N_ε K ∧
    canonicalLazyRefresh3TotalBitWidth N_ε K ≤
      canonicalSwapRefresh3TotalBitWidth N_ε K + 2 := by
  have h1 := cesaroHorizon_bitBudget_and_compiled_observable_endpoint.1
  exact ⟨(h1.1 r_step N_ε B_c K).1,
    (h1.2.1 p d r_step N_ε B_c B_M K).1,
    (h1.2.1 p d r_step N_ε B_c B_M K).2.1,
    (h1.2.2.1 N_ε K).2.2.1,
    (h1.2.2.1 N_ε K).2.2.2⟩

/-! ## 3. Concrete specializations of reversible_rayleigh_quotient_and_swapLazyRefresh3_endpoint -/

theorem check_reversible_rayleigh_quotient_and_swapLazyRefresh3_endpoint
    (γ : ℝ) (t C_init C_loop K : ℕ) (f g : Fin 3 → ℝ) :
    swapSource3.DetailedBalanced swapLaw3.prob ∧
    stationaryInner swapLaw3.prob f (kernelAct swapSource3 g) =
      stationaryInner swapLaw3.prob (kernelAct swapSource3 f) g ∧
    stationaryInner swapLaw3.prob (iterKernelAct swapSource3 t f) (iterKernelAct swapSource3 t f) =
      stationaryInner swapLaw3.prob f (iterKernelAct swapSource3 (2 * t) f) ∧
    (γ * stationaryVariance swapLaw3.prob f ≤ dirichletForm swapSource3 swapLaw3.prob f ↔
      stationaryInner swapLaw3.prob f (kernelAct swapSource3 f) -
          (stationaryExpectation swapLaw3.prob f) ^ 2 ≤
        (1 - γ) * stationaryVariance swapLaw3.prob f) ∧
    iteratedConvexMixturePolyEnvelope 2 3 1 0 0 1 C_init C_loop 1 2 2 4 K =
      canonicalSwapRefresh3PolyEnvelope C_init C_loop 3 2 K ∧
    iteratedConvexMixturePolyEnvelope 2 3 1 0 0 2 C_init C_loop 1 2 2 4 K =
      canonicalLazyRefresh3PolyEnvelope C_init C_loop 3 2 K := by
  have h2 := reversible_rayleigh_quotient_and_swapLazyRefresh3_endpoint.2.1 γ t f g
  have h3 := reversible_rayleigh_quotient_and_swapLazyRefresh3_endpoint.2.2.1
    swapGrandRep (swapWeightedSlots3 (2 ^ 0)).lookup swapNumericalFields3
    C_init C_loop 3 2 K
  exact ⟨h2.1, h2.2.1, h2.2.2.2.1, h2.2.2.2.2.2.2,
    h3.1.2.2.2.2.2.2.2.1, h3.2.1.2.2.2.2.2.2.2.1⟩

/-! ## 4. Concrete specializations of registered_scan_rayleigh_and_cesaro_horizon_nine_pillar_synthesis -/

theorem check_registered_scan_rayleigh_and_cesaro_horizon_nine_pillar_synthesis
    (γ : ℝ) (N_ε K t : ℕ) (f g : Fin 3 → ℝ) :
    GeneralChannelEndpoint ∧
    iteratedConvexMixtureCesaroSampleCount 1 N_ε 2 K = N_ε * (2 + 2 * (K + 1)) + 1 ∧
    canonicalSwapRefresh3TotalBitWidth N_ε K + 1 ≤ canonicalLazyRefresh3TotalBitWidth N_ε K ∧
    stationaryInner swapLaw3.prob f (cesaroKernelAct swapSource3 t g) =
      stationaryInner swapLaw3.prob (cesaroKernelAct swapSource3 t f) g ∧
    (γ * stationaryVariance swapLaw3.prob f ≤ dirichletForm swapSource3 swapLaw3.prob f ↔
      stationaryInner swapLaw3.prob f (kernelAct swapSource3 f) -
          (stationaryExpectation swapLaw3.prob f) ^ 2 ≤
        (1 - γ) * stationaryVariance swapLaw3.prob f) := by
  obtain ⟨hP1, _, _, _, _, _, _, _, hP9⟩ :=
    registered_scan_rayleigh_and_cesaro_horizon_nine_pillar_synthesis
  have hCes := hP9.1.1 1 N_ε 2 K
  have hBit := hP9.1.2.2.1 N_ε K
  have hSwap := hP9.2.2.2.1 γ t f g
  exact ⟨hP1.1, by simpa [one_mul] using hCes.1, hBit.2.2.1,
    hSwap.2.2.2.2.1, hSwap.2.2.2.2.2.2⟩

theorem check_namespace_exports :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan.cesaroHorizon_bitBudget_and_compiled_observable_endpoint =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.cesaroHorizon_bitBudget_and_compiled_observable_endpoint ∧
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan.cesaroHorizon_bitBudget_and_compiled_observable_endpoint =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.cesaroHorizon_bitBudget_and_compiled_observable_endpoint ∧
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan.reversible_rayleigh_quotient_and_swapLazyRefresh3_endpoint =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.reversible_rayleigh_quotient_and_swapLazyRefresh3_endpoint ∧
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan.registered_scan_rayleigh_and_cesaro_horizon_nine_pillar_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.registered_scan_rayleigh_and_cesaro_horizon_nine_pillar_synthesis :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 5. Axiom footprint checks -/

#print axioms cesaroHorizon_bitBudget_and_compiled_observable_endpoint
#print axioms reversible_rayleigh_quotient_and_swapLazyRefresh3_endpoint
#print axioms registered_scan_rayleigh_and_cesaro_horizon_nine_pillar_synthesis
#print axioms check_cesaroHorizon_bitBudget_and_compiled_observable_endpoint
#print axioms check_reversible_rayleigh_quotient_and_swapLazyRefresh3_endpoint
#print axioms check_registered_scan_rayleigh_and_cesaro_horizon_nine_pillar_synthesis
#print axioms check_namespace_exports

end QuantumAlgorithmResearchTests.CouplingCPRayleighAndCesaroHorizonRegression
