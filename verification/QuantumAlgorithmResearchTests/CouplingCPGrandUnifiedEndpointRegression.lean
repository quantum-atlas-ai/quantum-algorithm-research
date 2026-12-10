import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanGrandUnifiedEndpoint
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

namespace QuantumAlgorithmResearchTests.CouplingCPGrandUnifiedEndpointRegression

set_option autoImplicit false
set_option warningAsError true


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanGrandUnifiedEndpoint
open scoped ComplexOrder

/-! ## 1. Verify positive-height Cesàro, Poincaré & six-level degree endpoint -/

theorem check_g2_cesaro_poincare_and_six_level_degree_endpoint :
    ∃ (q_init : ℕ) (_M_init : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (_ML : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qL + 1)))
      (qG : ℕ) (_MG : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qG + 1)))
      (qM : ℕ) (_MM : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hCi, hCl, _⟩ :=
    g2_cesaro_poincare_and_six_level_degree_endpoint
  exact ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hCi, hCl⟩

/-! ## 2. Verify canonical coalescing & swap-refresh grand endpoints -/

theorem check_uniformCoalescingSource_cesaro_and_degree_grand_endpoint :
    ∃ (q_init : ℕ) (_M_init : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (_ML : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qL + 1)))
      (qG : ℕ) (_MG : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qG + 1)))
      (qM : ℕ) (_MM : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hCi, hCl, _⟩ :=
    uniformCoalescingSource_cesaro_and_degree_grand_endpoint
  exact ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hCi, hCl⟩

theorem check_swapRefreshSource3_cesaro_poincare_and_kms_grand_endpoint :
    ∃ (q_init : ℕ) (_M_init : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (_ML : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qL + 1)))
      (qG : ℕ) (_MG : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qG + 1)))
      (qM : ℕ) (_MM : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hCi, hCl, _⟩ :=
    swapRefreshSource3_cesaro_poincare_and_kms_grand_endpoint
  exact ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hCi, hCl⟩

/-! ## 3. Verify flagship five-pillar grand unified G1 + G2 endpoint and re-exports -/

theorem check_grand_unified_pillar1_and_pillar5 :
    GeneralChannelEndpoint ∧
    (∀ (n : ℕ) (S : CouplingSource (Fin n)) (π : StationaryLaw S)
      (_hi : Irreducible S) (o : Fin n),
      (CompletelyPositive (weightedMap S π) ∧
        ∀ A, IsPureDensityOperator A → weightedLift S π A = A → A = sourceTarget π) ↔
        (reshuffled S).PosSemidef ∧ phaseLattice S o = ⊤) ∧
    (∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
      (t : ℕ) (A : Operator n),
      stationaryProjector π (sourceTarget π) = sourceTarget π ∧
      cesaroLift S π t A - weightedLift S π (cesaroLift S π t A) =
        (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A - ((weightedLift S π)^[t + 1] A))) := by
  obtain ⟨hP1, _, _, _, hP5⟩ :=
    coupling_cp_characterization_and_registered_scan_grand_unified_endpoint
  refine ⟨hP1.1, hP1.2, ?_⟩
  intro n S π t A
  have h5 := hP5 S π 0 (le_refl 0) zero_le_one t A
  exact ⟨h5.1.1, h5.2.1.2.2.2.2.2.2⟩

theorem check_namespace_exports :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanGrandUnifiedEndpoint.coupling_cp_characterization_and_registered_scan_grand_unified_endpoint =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.coupling_cp_characterization_and_registered_scan_grand_unified_endpoint ∧
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanGrandUnifiedEndpoint.g2_cesaro_poincare_and_six_level_degree_endpoint =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.g2_cesaro_poincare_and_six_level_degree_endpoint ∧
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanGrandUnifiedEndpoint.uniformCoalescingSource_cesaro_and_degree_grand_endpoint =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.uniformCoalescingSource_cesaro_and_degree_grand_endpoint ∧
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanGrandUnifiedEndpoint.swapRefreshSource3_cesaro_poincare_and_kms_grand_endpoint =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.swapRefreshSource3_cesaro_poincare_and_kms_grand_endpoint :=
  ⟨rfl, rfl, rfl, rfl⟩

end QuantumAlgorithmResearchTests.CouplingCPGrandUnifiedEndpointRegression
