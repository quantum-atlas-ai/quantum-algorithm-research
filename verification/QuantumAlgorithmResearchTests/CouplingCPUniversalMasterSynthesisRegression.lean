import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUniversalMasterSynthesis
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Strict regression tests for `RegisteredScanUniversalMasterSynthesis`:
literal type restatements for `one_le_multiStepQuantitativeMixingSteps_succ`,
`g2_universal_height_zero_one_step_synthesis`,
`g2_universal_height_zero_multi_step_doeblin_synthesis`,
`g2_universal_positive_height_one_step_synthesis`,
`g2_universal_positive_height_multi_step_doeblin_synthesis`,
`g2_universal_shared_rational_channel_synthesis`, and
`g2_universal_three_regime_master_theorem`, namespace re-export identity checks,
concrete finite-instance checks across all three G2 regimes, and `#check` /
`#print axioms` checks. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace QuantumAlgorithmResearchTests.CouplingCPUniversalMasterSynthesisRegression

open Turing

open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix GrandDAGScan FixedAngle GrandObserved
open RegisteredScanMass RegisteredScanCleanupLayout
open RegisteredScanController RegisteredScanFiniteSourcePlan RegisteredScanExternalEventStep
open RegisteredScanExternalTranscript RegisteredScan
open RegisteredScanPrimitiveTableBudget
open RegisteredScanTranscriptSemantics RegisteredScanTranscriptCompletion
open GrandDAGTableHostBill GrandSingletonTableEndpoint DyadicPattern
open GrandDAGConcreteTableInstances GrandDAGLookupTableSynthesis
open RegisteredScanUnifiedG2 RegisteredScanQuantitativeSchedule
open RegisteredScanUniversalMasterSynthesis
open RegisteredScanDriverLoopTrace (FirstEvent)
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## 1. Literal Type Restatements (Regime I & Helper) -/

example {r : ℕ} (hr : 1 ≤ r) {γ : ℝ} (hγ0 : 0 ≤ γ)
    {N_ε : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ) (B_c K : ℕ) :
    1 ≤ multiStepQuantitativeMixingSteps r N_ε B_c (K + 1) :=
  one_le_multiStepQuantitativeMixingSteps_succ hr hγ0 hN B_c K

example
    {n m L : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hN_cap : n ≤ 2 ^ m)
    (e : GrandDAGWord.Wires m 0 0 (synthPreimageBlock m 0 0 P.lookup).nodes
      (GrandDAGScan.block (synthImageBlock G m 0) (synthPreimageBlock m 0 0 P.lookup)).nodes ↪ Fin L)
    (π : StationaryLaw S) (bg : Reg L)
    (N_ε B_c K : ℕ) :
    let imageT := synthImageTable G m 0
    let image := synthImageBlock G m 0
    let preT := synthPreimageTable m 0 0 P.lookup
    let pre := synthPreimageBlock m 0 0 P.lookup
    let himage := matches_synthImageTable G m 0
    let hpre := matches_synthPreimageTable m 0 0 P.lookup
    let t := quantitativeMixingSteps N_ε B_c K
    let W := GrandSingletonTableEndpoint.wordFromTables imageT image preT pre e himage hpre
    let Wt := GrandSingletonTableEndpoint.repeatedWordFromTables imageT image preT pre e himage hpre t
    let prog1 := GrandSingletonTableEndpoint.stepProgramFromTables imageT image preT pre e himage hpre
    let prog := GrandSingletonTableEndpoint.repeatedProgramFromTables imageT image preT pre e himage hpre t
    let chan := GrandSingletonTableEndpoint.repeatedChannelFromTables imageT image preT pre e himage hpre t
    (imageT.nodes ≤ 2 ^ (m + 0) * (3 * m + 2) ∧
      preT.nodes ≤ 2 ^ (m + 0 + 0) * (3 * (m + 1) + 2) ∧
      t = N_ε * (B_c + 2 * K) ∧
      W = GrandSingletonWord.word image pre e ∧
      prog1 = GrandSingletonWord.stepProgram image pre e ∧
      Wt = GrandSingletonWord.repeatedWord image pre e t ∧
      prog = GrandSingletonWord.repeatedProgram image pre e t ∧
      chan.map = (GrandSingletonWord.repeatedChannel image pre e t).map) ∧
    ((GrandDAGScan.blockTable (J := 0) imageT preT).nodes =
        imageT.nodes + preT.nodes + 3 * m + 5 ∧
      descriptorBitBound imageT ≤ tableBlockBitBill (m + 0) imageT.nodes m ∧
      descriptorBitBound preT ≤ tableBlockBitBill (m + 0 + 0) preT.nodes (m + 1) ∧
      descriptorBitBound (GrandDAGScan.copyTable preT) ≤
        tableBlockBitBill (m + 0 + 0) preT.nodes m ∧
      descriptorBitBound (GrandDAGScan.blockTable (J := 0) imageT preT) ≤
        tableBlockBitBill (m + 0) (scannerTableNodeBound imageT preT) (m + 0) ∧
      Data.descriptorBitBound (copyTableData image preT pre e hpre) ≤
        dataBitBill (m + 0 + 0) preT.nodes m L ∧
      Data.descriptorBitBound (clearTableData imageT image preT pre e himage hpre) ≤
        dataBitBill (m + 0) (scannerTableNodeBound imageT preT) (m + 0) L) ∧
    (finiteWordLegal L Wt = true ∧
      QueryCount (finiteCodeCircuit L Wt) = 0 ∧
      GateCount (finiteCodeCircuit L Wt) = t * W.length ∧
      Wt.length ≤ t * (30 * (imageT.nodes + 2 * preT.nodes + 3 * m + 5) + 5 * m) ∧
      (∀ a : Fin n,
        ApplyGate (finiteCodeWordMatrix L W)
          (Qatlib.Foundations.PureStateMath.Ket (GrandSingletonWord.inputBasis image pre e bg a)) =
          Qatlib.Foundations.PureStateMath.Ket (GrandSingletonWord.inputBasis image pre e bg
            ((GrandSingletonSource.imageEquiv G P).symm a))) ∧
      (∀ (q : ℕ) (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ),
        tensorLeft (labelQuantumMap prog)
          (GrandSingletonWord.embedReference image pre e bg X) =
          GrandSingletonWord.embedReference image pre e bg
            (((fun Y => tensorLeft (weightedMap S π) Y)^[t]) X))) ∧
    (∀ (ρ : Operator n), IsDensityOperator ρ →
      ∀ (c γ : ℝ), 0 ≤ c → c ≤ (2 : ℝ) ^ B_c → 0 ≤ γ → γ ≤ 1 →
        (1 : ℝ) ≤ (N_ε : ℝ) * γ →
        (∀ x : Fin n, 1 ≤ c * π.prob x) →
        (∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ) →
        let Y := chan.map (GrandSingletonWord.embed image pre e bg ρ)
        Real.sqrt c * Real.sqrt ((1 - γ) ^ t) ≤ (1 / 2 : ℝ) ^ K ∧
        IsDensityOperator Y ∧
        Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤
          Real.sqrt (c * (1 - γ) ^ t) ∧
        Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤
          (1 / 2 : ℝ) ^ K ∧
        observedWellFormed prog ∧
        (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
          tr.queries = 0 ∧
          tr.gates = t * W.length ∧
          tr.gates ≤ t * (30 * (imageT.nodes + 2 * preT.nodes + 3 * m + 5) + 5 * m) ∧
          tr.measurements = 0)) :=
  g2_universal_height_zero_one_step_synthesis G P hN_cap e π bg N_ε B_c K

example
    {n m L : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hN_cap : n ≤ 2 ^ m)
    (e : GrandDAGWord.Wires m 0 0 (synthPreimageBlock m 0 0 P.lookup).nodes
      (GrandDAGScan.block (synthImageBlock G m 0) (synthPreimageBlock m 0 0 P.lookup)).nodes ↪ Fin L)
    (π : StationaryLaw S) (bg : Reg L)
    (r N_ε B_c K : ℕ) :
    let imageT := synthImageTable G m 0
    let image := synthImageBlock G m 0
    let preT := synthPreimageTable m 0 0 P.lookup
    let pre := synthPreimageBlock m 0 0 P.lookup
    let himage := matches_synthImageTable G m 0
    let hpre := matches_synthPreimageTable m 0 0 P.lookup
    let t := multiStepQuantitativeMixingSteps r N_ε B_c K
    let chan := GrandSingletonTableEndpoint.repeatedChannelFromTables imageT image preT pre e himage hpre t
    ∀ (ρ : Operator n), IsDensityOperator ρ →
      ∀ (c γ : ℝ), 0 ≤ c → c ≤ (2 : ℝ) ^ B_c → 0 ≤ γ → γ ≤ 1 →
        (1 : ℝ) ≤ (N_ε : ℝ) * γ →
        (∀ x : Fin n, 1 ≤ c * π.prob x) →
        (∀ x y : Fin n, x ≠ y → SourcePair.survival S r x y ≤ 1 - γ) →
        let Y := chan.map (GrandSingletonWord.embed image pre e bg ρ)
        (∀ x y : Fin n, SourcePair.survival S t x y ≤ (1 / 2 : ℝ) ^ (B_c + 2 * K)) ∧
        IsDensityOperator Y ∧
        Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤
          (1 / 2 : ℝ) ^ K := by
  dsimp only
  have h := g2_universal_height_zero_multi_step_doeblin_synthesis G P hN_cap e π bg r N_ε B_c K
  intro ρ hρ c γ hc0 hcB hγ0 hγ1 hN hmass hstep_r
  have hc := h.2.2.2 ρ hρ c γ hc0 hcB hγ0 hγ1 hN hmass hstep_r
  exact ⟨hc.1, hc.2.2.1, hc.2.2.2.2.1⟩

/-! ## 2. Literal Type Restatements (Regime II, Regime III & Master Theorem) -/

example :
    ∃ (q_init : ℕ) (_ : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (_ : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (_ : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (_ : TM0.Machine Symbol (Fin (qM + 1)))
      (C_raw : ℕ),
      0 < C_init ∧ 0 < C_raw := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_raw, hC_init, hC_raw, _⟩ :=
    g2_universal_positive_height_one_step_synthesis
  exact ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_raw, hC_init, hC_raw⟩

example :
    ∃ (q_init : ℕ) (_ : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (_ : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (_ : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (_ : TM0.Machine Symbol (Fin (qM + 1)))
      (C_raw : ℕ),
      0 < C_init ∧ 0 < C_raw := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_raw, hC_init, hC_raw, _⟩ :=
    g2_universal_positive_height_multi_step_doeblin_synthesis
  exact ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_raw, hC_init, hC_raw⟩

example
    {R_ref : Type*} [Fintype R_ref] [DecidableEq R_ref]
    {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hCP : CompletelyPositive (weightedMap S π))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits n T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn_s : n ≤ 2 ^ s)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
    (r_step N_ε B_c K : ℕ) (γ c : ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hstep_r : ∀ x y : Fin n, x ≠ y → SourcePair.survival S r_step x y ≤ 1 - γ)
    (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
    (hc0 : 0 ≤ c) (hcB : c ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ c * π.prob x) :
    let r := T.registerBits
    let hn_r : n ≤ 2 ^ r := (compileTargets_endpoint n C P k T hT).2.2.2.2.1
    let w := allStatesBankWord s r q checked
    let U := allStatesBankIdealMatrix s r q checked
    let t_K := multiStepQuantitativeMixingSteps r_step N_ε B_c K
    let t_K1 := multiStepQuantitativeMixingSteps r_step N_ε B_c (K + 1)
    ((∀ A : Matrix (Fin n) (Fin n) ℂ,
        stepKrausChannel (idealStepKraus S π P T) A = weightedLift S π A) ∧
      (∀ j : Fin (2 ^ r),
        sharedBankStepKraus S π s r q hn_r U j = compiledStepKraus S π hn_r checked j) ∧
      (∀ o' o : Fin (2 ^ s),
        ‖(sharedSectorBlock s r q o'.val o.val (finiteCodeWordMatrix (sharedWidth s r q) w) -
            sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R_ref R_ref ℂ)‖ ≤
          1 / (2 : ℝ) ^ (k + 2)) ∧
      (∀ a b x y : Fin n,
        |(∑ j : Fin (2 ^ r),
            (Real.sqrt (S.kernel a x) *
              emittedProduct (checked x).block.directions
                (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j
                ⟨a.val, a.isLt.trans_le hn_r⟩) *
            (Real.sqrt (S.kernel b y) *
              emittedProduct (checked y).block.directions
                (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j
                ⟨b.val, b.isLt.trans_le hn_r⟩)) -
          S.coupling a b x y| ≤ 1 / (2 : ℝ) ^ (k + 2))) ∧
    ((∀ x y : Fin n, SourcePair.survival S t_K x y ≤ (1 / 2 : ℝ) ^ (B_c + 2 * K)) ∧
      (∀ x y : Fin n, SourcePair.survival S t_K1 x y ≤ (1 / 2 : ℝ) ^ (B_c + 2 * (K + 1))) ∧
      (∀ ρ : Operator n, IsDensityOperator ρ →
        Matrix.traceNorm (((weightedLift S π)^[t_K]) ρ - sourceTarget π) / 2 ≤
          (1 / 2 : ℝ) ^ K ∧
        Matrix.traceNorm (((weightedLift S π)^[t_K1]) ρ - sourceTarget π) / 2 ≤
          (1 / 2 : ℝ) ^ (K + 1)) ∧
      (∀ {D_dim : ℕ} (Enc : Operator n →ₗ[ℂ] Operator D_dim),
        (∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B) →
        ∀ (ρ : Operator n), IsDensityOperator ρ →
        ∀ (Φ_phys : Operator D_dim) (δ_step : ℝ),
          Matrix.traceNorm (Φ_phys - Enc (((weightedLift S π)^[t_K1]) ρ)) / 2 ≤
            (t_K1 : ℝ) * δ_step →
          (t_K1 : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) →
          Matrix.traceNorm (Φ_phys - Enc (sourceTarget π)) / 2 ≤ (1 / 2 : ℝ) ^ K)) :=
  g2_universal_shared_rational_channel_synthesis
    S π hCP C P hC hP k T hT s q hq hs hn_s checked hchk
    r_step N_ε B_c K γ c hγ0 hγ1 hstep_r hN hc0 hcB hmass

/-! ## 3. Namespace Re-Export Checks -/

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUniversalMasterSynthesis.one_le_multiStepQuantitativeMixingSteps_succ =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUniversalMasterSynthesis.one_le_multiStepQuantitativeMixingSteps_succ := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUniversalMasterSynthesis.g2_universal_height_zero_one_step_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUniversalMasterSynthesis.g2_universal_height_zero_one_step_synthesis := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUniversalMasterSynthesis.g2_universal_height_zero_multi_step_doeblin_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUniversalMasterSynthesis.g2_universal_height_zero_multi_step_doeblin_synthesis := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUniversalMasterSynthesis.g2_universal_positive_height_one_step_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUniversalMasterSynthesis.g2_universal_positive_height_one_step_synthesis := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUniversalMasterSynthesis.g2_universal_positive_height_multi_step_doeblin_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUniversalMasterSynthesis.g2_universal_positive_height_multi_step_doeblin_synthesis := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUniversalMasterSynthesis.g2_universal_shared_rational_channel_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUniversalMasterSynthesis.g2_universal_shared_rational_channel_synthesis := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUniversalMasterSynthesis.g2_universal_three_regime_master_theorem =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUniversalMasterSynthesis.g2_universal_three_regime_master_theorem := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUniversalMasterSynthesis.g2_universal_three_regime_master_theorem =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUniversalMasterSynthesis.g2_universal_three_regime_master_theorem := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.g2_universal_three_regime_master_theorem =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUniversalMasterSynthesis.g2_universal_three_regime_master_theorem := rfl

/-! ## 4. Concrete Finite-Instance Checks -/

/-- Concrete multi-step schedule arithmetic at `r = 3`, `γ = 1 / 4`, `N_ε = 4`, `B_c = 2`, `K = 3`:
`multiStepQuantitativeMixingSteps 3 4 2 3 = 96` and `multiStepQuantitativeMixingSteps 3 4 2 4 = 120`. -/
example :
    multiStepQuantitativeMixingSteps 3 4 2 3 = 96 ∧
      multiStepQuantitativeMixingSteps 3 4 2 4 = 120 ∧
      1 ≤ multiStepQuantitativeMixingSteps 3 4 2 (3 + 1) :=
  ⟨rfl, rfl,
    one_le_multiStepQuantitativeMixingSteps_succ
      (by norm_num : 1 ≤ 3) (γ := (1 / 4 : ℝ)) (by norm_num) (by norm_num) 2 3⟩

/-! ## 5. `#check` & `#print axioms` Audit -/

#check @one_le_multiStepQuantitativeMixingSteps_succ
#check @g2_universal_height_zero_one_step_synthesis
#check @g2_universal_height_zero_multi_step_doeblin_synthesis
#check @g2_universal_positive_height_one_step_synthesis
#check @g2_universal_positive_height_multi_step_doeblin_synthesis
#check @g2_universal_shared_rational_channel_synthesis
#check @g2_universal_three_regime_master_theorem

#print axioms one_le_multiStepQuantitativeMixingSteps_succ
#print axioms g2_universal_height_zero_one_step_synthesis
#print axioms g2_universal_height_zero_multi_step_doeblin_synthesis
#print axioms g2_universal_positive_height_one_step_synthesis
#print axioms g2_universal_positive_height_multi_step_doeblin_synthesis
#print axioms g2_universal_shared_rational_channel_synthesis
#print axioms g2_universal_three_regime_master_theorem

end QuantumAlgorithmResearchTests.CouplingCPUniversalMasterSynthesisRegression
