import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanParameterEliminatedMasterSynthesis
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

namespace QuantumAlgorithmResearchTests.CouplingCPParameterEliminatedMasterRegression

set_option autoImplicit false
set_option warningAsError true


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
open scoped ComplexOrder

/-! ## 1. Verify parameter-eliminated uniformCoalescingSource & swapRefreshSource3 master endpoints -/

theorem check_uniformCoalescingSource_parameterEliminated_master_endpoint :
    ∃ (q_init : ℕ) (_M_init : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (_ML : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qL + 1)))
      (qG : ℕ) (_MG : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qG + 1)))
      (qM : ℕ) (_MM : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hCi, hCl, _⟩ :=
    uniformCoalescingSource_parameterEliminated_master_endpoint
  exact ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hCi, hCl⟩

theorem check_swapRefreshSource3_parameterEliminated_cesaro_master_endpoint :
    ∃ (q_init : ℕ) (_M_init : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (_ML : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qL + 1)))
      (qG : ℕ) (_MG : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qG + 1)))
      (qM : ℕ) (_MM : Turing.TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hCi, hCl, _⟩ :=
    swapRefreshSource3_parameterEliminated_cesaro_master_endpoint
  exact ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hCi, hCl⟩

/-! ## 2. Verify parameter-eliminated swapSource3 master endpoint -/

theorem check_swapSource3_parameterEliminated_master_endpoint (C_init C_loop N_ε K : ℕ) :
    let G := swapGrandRep
    let lookup := (swapWeightedSlots3 (2 ^ 0)).lookup
    let D := swapNumericalFields3
    let π := swapLaw3
    let prim := canonicalSwapRefresh3PrimitiveEnvelope G lookup D C_init C_loop 2 N_ε K
    let bivar := canonicalSwapRefresh3BivariateEnvelope C_init C_loop 2 N_ε K
    prim.Le bivar ∧
    swapSource3.DetailedBalanced π.prob ∧
    swapSource3.AmplitudeReversible π.prob ∧
    (∀ (t : ℕ) (A : Operator 3),
      cesaroLift swapSource3 π t A - weightedLift swapSource3 π (cesaroLift swapSource3 π t A) =
        (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A - ((weightedLift swapSource3 π)^[t + 1] A))) := by
  have h := swapSource3_parameterEliminated_master_endpoint C_init C_loop N_ε K
  exact ⟨h.1.2.2.2.2.2, h.2.2.1, h.2.2.2.1, fun t A => (h.2.2.2.2.2 t A).2.2⟩

/-! ## 3. Verify flagship five-pillar parameter-eliminated synthesis and namespace exports -/

theorem check_registered_scan_parameter_eliminated_five_pillar_synthesis :
    GeneralChannelEndpoint ∧
    (∀ (n : ℕ) (S : CouplingSource (Fin n)) (π : StationaryLaw S)
      (_hi : Irreducible S) (o : Fin n),
      (CompletelyPositive (weightedMap S π) ∧
        ∀ A, IsPureDensityOperator A → weightedLift S π A = A → A = sourceTarget π) ↔
        (reshuffled S).PosSemidef ∧ phaseLattice S o = ⊤) ∧
    (∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
      (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
      (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1),
      (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1).prob = π.prob) := by
  obtain ⟨hP1, _, _, _, hP5⟩ :=
    registered_scan_parameter_eliminated_five_pillar_synthesis
  refine ⟨hP1.1, hP1.2, ?_⟩
  intro n S π α_lazy α_ref hl0 hl1 hr0 hr1
  exact (hP5 S π α_lazy α_ref hl0 hl1 hr0 hr1).1.1

theorem check_namespace_exports :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan.registered_scan_parameter_eliminated_five_pillar_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.registered_scan_parameter_eliminated_five_pillar_synthesis ∧
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan.uniformCoalescingSource_parameterEliminated_master_endpoint =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.uniformCoalescingSource_parameterEliminated_master_endpoint ∧
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan.swapSource3_parameterEliminated_master_endpoint =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.swapSource3_parameterEliminated_master_endpoint ∧
    @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan.swapRefreshSource3_parameterEliminated_cesaro_master_endpoint =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.swapRefreshSource3_parameterEliminated_cesaro_master_endpoint :=
  ⟨rfl, rfl, rfl, rfl⟩

end QuantumAlgorithmResearchTests.CouplingCPParameterEliminatedMasterRegression
