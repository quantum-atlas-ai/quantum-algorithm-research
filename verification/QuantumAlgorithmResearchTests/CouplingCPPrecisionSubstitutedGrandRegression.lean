import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPrecisionSubstitutedGrandSynthesis
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

namespace QuantumAlgorithmResearchTests.CouplingCPPrecisionSubstitutedGrandRegression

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
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumCoherenceDecayAndSpectralProjector
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralConvexMixturePoincareAndErgodicSynthesis
open scoped ComplexOrder

/-! ## 1. Verify precision-substituted multi-regime cross-precision endpoint -/

theorem check_precisionSubstituted_multiRegime_cross_precision_endpoint
    (C_init C_loop K₁ K₂ : ℕ) (hK : K₁ ≤ K₂) :
    canonicalCoalescingMixingSteps 3 K₁ = 3 + 2 * (K₁ + 1) ∧
    canonicalSwapRefresh3MixingSteps 2 K₁ = 2 * 2 * (K₁ + 2) ∧
    canonicalLazyRefresh3MixingSteps 2 K₁ = 2 * 2 * (K₁ + 2) ∧
    rationalRefreshHorizonMixingSteps 1 2 2 K₁ = 1 * 2 * (2 + 2 * (K₁ + 1)) ∧
    registeredScanLogCountPrecision 5 1 1 3 6 K₁ + 3 ≤
      registeredScanLogCountPrecision 5 1 1 3 6 (K₁ + 1) ∧
    registeredScanLogAngleBits 5 1 1 3 K₁ + 1 ≤
      registeredScanLogAngleBits 5 1 1 3 (K₁ + 1) ∧
    (canonicalSwapRefresh3PrimitiveEnvelope swapGrandRep
        (swapWeightedSlots3 (2 ^ 0)).lookup swapNumericalFields3
        C_init C_loop 3 2 K₁).Le
      (canonicalLazyRefresh3UniversalEnvelope C_init C_loop 3 2 K₂) ∧
    (canonicalSwapRefresh3BivariateEnvelope C_init C_loop 3 2 K₁).Le
      (canonicalLazyRefresh3BivariateEnvelope C_init C_loop 3 2 K₂) := by
  have h1 := precisionSubstituted_multiRegime_cross_precision_endpoint.1.1 3 2 1 2 2 K₁
  have h2 := precisionSubstituted_multiRegime_cross_precision_endpoint.1.2 5 1 1 3 6 K₁
  have h3 := precisionSubstituted_multiRegime_cross_precision_endpoint.2.2.1
    swapGrandRep (swapWeightedSlots3 (2 ^ 0)).lookup swapNumericalFields3
    (le_refl C_init) (le_refl C_loop) (le_refl 3) (le_refl 2) hK
  exact ⟨h1.1, h1.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.2.1,
    h2.1, h2.2, h3.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.2⟩

/-! ## 2. Verify two-way convex mixture Poincaré and compiled coherence endpoint -/

theorem check_twoWayMixture_poincare_and_compiled_coherence_endpoint
    (f : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    let S_mix := twoWaySource swapSource3 swapSource3 (1 / 2 : ℝ) (by norm_num) (by norm_num)
    let π_mix := twoWayLaw swapSource3 swapSource3 (1 / 2 : ℝ) (by norm_num) (by norm_num)
      swapLaw3 swapLaw3 rfl
    stationaryExpectation swapLaw3.prob (kernelAct S_mix f) =
      stationaryExpectation swapLaw3.prob f ∧
    offDiagPart (weightedLift S_mix π_mix A) =
      ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) • offDiagPart (weightedLift swapSource3 swapLaw3 A) +
        ((1 / 2 : ℝ) : ℂ) • offDiagPart (weightedLift swapSource3 swapLaw3 A) := by
  have h := twoWayMixture_poincare_and_compiled_coherence_endpoint.1
    swapSource3 swapSource3 (1 / 2 : ℝ) (by norm_num) (by norm_num)
    swapLaw3 swapLaw3 rfl f A
  exact ⟨h.1.1, h.2.2.2.1⟩

/-! ## 3. Verify flagship seven-pillar precision-substituted synthesis and namespace exports -/

theorem check_registered_scan_precision_substituted_seven_pillar_grand_synthesis :
    GeneralChannelEndpoint ∧
    (∀ (n : ℕ) (S : CouplingSource (Fin n)) (π : StationaryLaw S)
      (_hi : Irreducible S) (o : Fin n),
      (CompletelyPositive (weightedMap S π) ∧
        ∀ A, IsPureDensityOperator A → weightedLift S π A = A → A = sourceTarget π) ↔
        (reshuffled S).PosSemidef ∧ phaseLattice S o = ⊤) ∧
    (∀ (m N_ε r_step den B_c K : ℕ),
      canonicalCoalescingMixingSteps m (K + 1) = canonicalCoalescingMixingSteps m K + 2 ∧
      canonicalSwapRefresh3MixingSteps N_ε (K + 1) =
        canonicalSwapRefresh3MixingSteps N_ε K + 2 * N_ε ∧
      rationalRefreshHorizonMixingSteps r_step den B_c (K + 1) =
        rationalRefreshHorizonMixingSteps r_step den B_c K + 2 * r_step * den) ∧
    (∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
      (A : Matrix (Fin n) (Fin n) ℂ),
      diagPart A + offDiagPart A = A ∧
      stationaryProjector π (offDiagPart A) = 0) := by
  obtain ⟨hP1, _, hP3, _, _, _, hP7⟩ :=
    registered_scan_precision_substituted_seven_pillar_grand_synthesis
  refine ⟨hP1.1, hP1.2, ?_, ?_⟩
  · intro m N_ε r_step den B_c K
    have h := hP3.1 m N_ε r_step den B_c K
    exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2⟩
  · intro n S π A
    have h7 := hP7.2 S π 0 (le_refl 0) zero_le_one 0 A A
    exact ⟨h7.1.1, h7.2.2.1.1⟩

theorem check_namespace_exports :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan.registered_scan_precision_substituted_seven_pillar_grand_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.registered_scan_precision_substituted_seven_pillar_grand_synthesis ∧
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan.precisionSubstituted_multiRegime_cross_precision_endpoint =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.precisionSubstituted_multiRegime_cross_precision_endpoint ∧
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan.twoWayMixture_poincare_and_compiled_coherence_endpoint =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.twoWayMixture_poincare_and_compiled_coherence_endpoint :=
  ⟨rfl, rfl, rfl⟩

end QuantumAlgorithmResearchTests.CouplingCPPrecisionSubstitutedGrandRegression
