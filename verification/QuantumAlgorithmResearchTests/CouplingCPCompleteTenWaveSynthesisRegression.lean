import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanCompleteTenWaveSynthesis
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

namespace QuantumAlgorithmResearchTests.CouplingCPCompleteTenWaveSynthesisRegression

set_option autoImplicit false
set_option warningAsError true


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLazyRefreshAndMultiRegimeLedger
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumCoherenceDecayAndSpectralProjector
open scoped ComplexOrder

/-! ## 1. Verify parameter-eliminated coalescing & swap-refresh coherence endpoints -/

theorem check_uniformCoalescingSource_coherence_and_parameterEliminated_endpoint :
    ∃ (q_init : ℕ) (_M_init : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (_ML : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qL + 1)))
      (qG : ℕ) (_MG : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qG + 1)))
      (qM : ℕ) (_MM : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hCi, hCl, _⟩ :=
    uniformCoalescingSource_coherence_and_parameterEliminated_endpoint
  exact ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hCi, hCl⟩

theorem check_swapRefreshSource3_coherence_and_parameterEliminated_endpoint :
    ∃ (q_init : ℕ) (_M_init : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (_ML : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qL + 1)))
      (qG : ℕ) (_MG : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qG + 1)))
      (qM : ℕ) (_MM : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hCi, hCl, _⟩ :=
    swapRefreshSource3_coherence_and_parameterEliminated_endpoint
  exact ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hCi, hCl⟩

/-! ## 2. Verify concrete instantiation of lazyRefreshSwap3_parameterEliminated_master_endpoint -/

theorem check_lazyRefreshSwap3_parameterEliminated_master_endpoint (C_init C_loop K : ℕ) :
    (canonicalSwapRefresh3UniversalEnvelope C_init C_loop 3 2 K).Le
      (canonicalLazyRefresh3UniversalEnvelope C_init C_loop 3 2 K) ∧
    (canonicalSwapRefresh3BivariateEnvelope C_init C_loop 3 2 K).Le
      (canonicalLazyRefresh3BivariateEnvelope C_init C_loop 3 2 K) ∧
    ∀ (t : ℕ) (A : Operator 3),
      diagPart (cesaroLift
        (lazyRefreshSource swapSource3 swapLaw3 ((1 / 3 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (lazyRefreshLaw swapSource3 swapLaw3 ((1 / 3 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        t (offDiagPart A)) = 0 := by
  have h := lazyRefreshSwap3_parameterEliminated_master_endpoint
    (1 / 3 : ℚ) (1 / 2 : ℚ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (num_ref := 1) (den_ref := 2) (B := 3) (by decide) (by decide) (by decide)
    C_init C_loop K
  exact ⟨h.2.1.1, h.2.1.2.2.2, fun t A => (h.2.2.2 t A).2.2.2.1⟩

/-! ## 3. Verify flagship six-pillar synthesis and namespace exports -/

theorem check_registered_scan_complete_multi_regime_and_coherence_master_synthesis :
    GeneralChannelEndpoint ∧
    (∀ (n : ℕ) (S : CouplingSource (Fin n)) (π : StationaryLaw S)
      (_hi : Irreducible S) (o : Fin n),
      (CompletelyPositive (weightedMap S π) ∧
        ∀ A, IsPureDensityOperator A → weightedLift S π A = A → A = sourceTarget π) ↔
        (reshuffled S).PosSemidef ∧ phaseLattice S o = ⊤) ∧
    (∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
      (A : Matrix (Fin n) (Fin n) ℂ),
      diagPart A + offDiagPart A = A ∧
      stationaryProjector π (offDiagPart A) = 0) := by
  obtain ⟨hP1, _, _, _, _, hP6⟩ :=
    registered_scan_complete_multi_regime_and_coherence_master_synthesis
  refine ⟨hP1.1, hP1.2, ?_⟩
  intro n S π A
  have h6 := hP6 S π 0 (le_refl 0) zero_le_one 0 A A
  exact ⟨h6.1.1, h6.2.2.1.1⟩

theorem check_namespace_exports :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan.registered_scan_complete_multi_regime_and_coherence_master_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.registered_scan_complete_multi_regime_and_coherence_master_synthesis ∧
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan.uniformCoalescingSource_coherence_and_parameterEliminated_endpoint =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.uniformCoalescingSource_coherence_and_parameterEliminated_endpoint ∧
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan.swapRefreshSource3_coherence_and_parameterEliminated_endpoint =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.swapRefreshSource3_coherence_and_parameterEliminated_endpoint ∧
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan.lazyRefreshSwap3_parameterEliminated_master_endpoint =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.lazyRefreshSwap3_parameterEliminated_master_endpoint :=
  ⟨rfl, rfl, rfl, rfl⟩

end QuantumAlgorithmResearchTests.CouplingCPCompleteTenWaveSynthesisRegression
