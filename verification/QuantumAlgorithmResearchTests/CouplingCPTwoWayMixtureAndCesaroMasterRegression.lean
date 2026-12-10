import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanTwoWayMixtureAndCesaroMasterEndpoint
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

namespace QuantumAlgorithmResearchTests.CouplingCPTwoWayMixtureAndCesaroMasterRegression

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
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumCoherenceDecayAndSpectralProjector
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralConvexMixturePoincareAndErgodicSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralMultiStepDirichletAndCesaroVarianceBridge
open Matrix
open scoped BigOperators ComplexOrder

/-! ## 1. Typecheck all exported Wave 19C master endpoints -/

#check @dFoldConvexMixture_and_cesaro_variance_endpoint
#check @swapAndLazyRefresh3_unified_cesaro_master_endpoint
#check @registered_scan_twoWay_mixture_and_cesaro_eight_pillar_master_endpoint

/-! ## 2. Concrete specializations of dFoldConvexMixture_and_cesaro_variance_endpoint -/

theorem check_dFoldConvexMixture_and_cesaro_variance_endpoint
    (p d r_step N_ε B_c B_M K t : ℕ) (f : Fin 3 → ℝ) (a : Fin 3) :
    iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K =
      registeredScanLogCountPrecision p r_step N_ε B_c B_M K + d ∧
    iteratedConvexMixtureCountPrecision p (d + 1) r_step N_ε B_c B_M K =
      iteratedConvexMixtureCountPrecision p d r_step N_ε B_c B_M K + 1 ∧
    cesaroLift swapSource3 swapLaw3 t
        (Matrix.diagonal (fun y : Fin 3 => (swapLaw3.prob y : ℂ) * (f y : ℂ))) a a =
      ((swapLaw3.prob a * cesaroKernelAct swapSource3 t f a : ℝ) : ℂ) ∧
    stationaryVariance swapLaw3.prob (cesaroKernelAct swapSource3 t f) ≤
      stationaryVariance swapLaw3.prob f := by
  have h1 := dFoldConvexMixture_and_cesaro_variance_endpoint.1.1 p d r_step N_ε B_c B_M K
  have h3 := dFoldConvexMixture_and_cesaro_variance_endpoint.2.2 swapSource3 swapLaw3
    (1 / 3 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) t f
  exact ⟨h1.1, h1.2.1, h3.2.1.1 a, h3.2.2.1.2.2⟩

/-! ## 3. Concrete specializations of swapAndLazyRefresh3_unified_cesaro_master_endpoint -/

theorem check_swapAndLazyRefresh3_unified_cesaro_master_endpoint
    (C_init C_loop K t : ℕ) (f : Fin 3 → ℝ) (a : Fin 3) :
    iteratedConvexMixturePolyEnvelope 2 3 1 0 0 1 C_init C_loop 1 2 2 4 K =
      canonicalSwapRefresh3PolyEnvelope C_init C_loop 3 2 K ∧
    iteratedConvexMixturePolyEnvelope 2 3 1 0 0 2 C_init C_loop 1 2 2 4 K =
      canonicalLazyRefresh3PolyEnvelope C_init C_loop 3 2 K ∧
    canonicalLazyRefresh3CountPrecision 2 K =
      canonicalSwapRefresh3CountPrecision 2 K + 1 ∧
    (canonicalSwapRefresh3BivariateEnvelope C_init C_loop 3 2 K).Le
      (canonicalLazyRefresh3BivariateEnvelope C_init C_loop 3 2 K) ∧
    stationaryVariance swapLaw3.prob
        (cesaroKernelAct
          (lazyRefreshSource swapSource3 swapLaw3 ((1 / 3 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) t f) ≤
      ((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - ((1 / 2 : ℚ) : ℝ)) ^ (2 * s)) *
        stationaryVariance swapLaw3.prob f ∧
    cesaroLift swapSource3 swapLaw3 t
        (Matrix.diagonal (fun y : Fin 3 => (swapLaw3.prob y : ℂ) * (f y : ℂ))) a a =
      ((swapLaw3.prob a * cesaroKernelAct swapSource3 t f a : ℝ) : ℂ) := by
  have h1 := swapAndLazyRefresh3_unified_cesaro_master_endpoint.1
    swapGrandRep (swapWeightedSlots3 (2 ^ 0)).lookup swapNumericalFields3
    C_init C_loop 3 2 K
  have h2 := swapAndLazyRefresh3_unified_cesaro_master_endpoint.2.2
    (1 / 3 : ℚ) (1 / 2 : ℚ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (num_ref := 1) (den_ref := 2) (B := 3) (by decide) (by decide) (by decide)
    C_init C_loop K t f 0
  exact ⟨h1.1.2.2.2.2.2.2.2.1, h1.2.1.2.2.2.2.2.2.2.1, h1.2.2,
    h2.1.2, h2.2.2.1.2, (h2.2.2.2.1 a).1⟩

/-! ## 4. Concrete specializations of registered_scan_twoWay_mixture_and_cesaro_eight_pillar_master_endpoint -/

theorem check_registered_scan_twoWay_mixture_and_cesaro_eight_pillar_master_endpoint
    (t : ℕ) (f : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    GeneralChannelEndpoint ∧
    (∀ (n : ℕ) (S : CouplingSource (Fin n)) (π : StationaryLaw S)
      (_hi : Irreducible S) (o : Fin n),
      (CompletelyPositive (weightedMap S π) ∧
        ∀ B, IsPureDensityOperator B → weightedLift S π B = B → B = sourceTarget π) ↔
        (reshuffled S).PosSemidef ∧ phaseLattice S o = ⊤) ∧
    frobeniusNormSq
        (offDiagPart
          (weightedLift
            (twoWaySource swapSource3 swapSource3 (1 / 2 : ℝ) (by norm_num) (by norm_num))
            (twoWayLaw swapSource3 swapSource3 (1 / 2 : ℝ) (by norm_num) (by norm_num)
              swapLaw3 swapLaw3 rfl) A)) ≤
      (1 - (1 / 2 : ℝ)) * frobeniusNormSq (offDiagPart (weightedLift swapSource3 swapLaw3 A)) +
        (1 / 2 : ℝ) * frobeniusNormSq (offDiagPart (weightedLift swapSource3 swapLaw3 A)) ∧
    diagPart (cesaroLift swapSource3 swapLaw3 t
        (Matrix.diagonal (fun y : Fin 3 => (swapLaw3.prob y : ℂ) * (f y : ℂ)))) =
      Matrix.diagonal (fun a : Fin 3 => ((swapLaw3.prob a * cesaroKernelAct swapSource3 t f a : ℝ) : ℂ)) := by
  obtain ⟨hP1, _, _, _, _, _, hP7, hP8⟩ :=
    registered_scan_twoWay_mixture_and_cesaro_eight_pillar_master_endpoint
  have h7 := hP7 swapSource3 swapSource3 (1 / 2 : ℝ) (by norm_num) (by norm_num)
    swapLaw3 swapLaw3 rfl f A
  have h8 := hP8 swapSource3 swapLaw3 0 0 (le_refl 0) zero_le_one (le_refl 0) zero_le_one t f
  exact ⟨hP1.1, hP1.2, h7.2.2.2.2, h8.2.1.2⟩

theorem check_namespace_exports :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan.dFoldConvexMixture_and_cesaro_variance_endpoint =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.dFoldConvexMixture_and_cesaro_variance_endpoint ∧
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan.dFoldConvexMixture_and_cesaro_variance_endpoint =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.dFoldConvexMixture_and_cesaro_variance_endpoint ∧
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan.swapAndLazyRefresh3_unified_cesaro_master_endpoint =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.swapAndLazyRefresh3_unified_cesaro_master_endpoint ∧
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan.registered_scan_twoWay_mixture_and_cesaro_eight_pillar_master_endpoint =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.registered_scan_twoWay_mixture_and_cesaro_eight_pillar_master_endpoint :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 5. Axiom footprint checks -/

#print axioms dFoldConvexMixture_and_cesaro_variance_endpoint
#print axioms swapAndLazyRefresh3_unified_cesaro_master_endpoint
#print axioms registered_scan_twoWay_mixture_and_cesaro_eight_pillar_master_endpoint
#print axioms check_dFoldConvexMixture_and_cesaro_variance_endpoint
#print axioms check_swapAndLazyRefresh3_unified_cesaro_master_endpoint
#print axioms check_registered_scan_twoWay_mixture_and_cesaro_eight_pillar_master_endpoint
#print axioms check_namespace_exports

end QuantumAlgorithmResearchTests.CouplingCPTwoWayMixtureAndCesaroMasterRegression
