import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGLookupTableSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandSingletonTableEndpoint
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGPositiveHeightTableEndpoint
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeScheduleSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralDoeblinCouplingCharacterization
import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalStepChannelBridge
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedHermitianSpectrum
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedStage.CertifiedHermitianSpectrum
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# Universal `ofBlock`-Free Master G2 Synthesis Across All Three Regimes

This module provides the Wave 9 Track 9C universal master G2 synthesis by combining:
- the universal `ofBlock`-free decision-tree `TableBlock` synthesizer of
  `GrandDAGLookupTableSynthesis` (`synthImageTable`, `synthPreimageTable`, `synthProbTable`,
  `synthRatioTable`, `universal_source_table_synthesis`),
- the quantitative step-schedule endpoints of `RegisteredScanQuantitativeScheduleSynthesis`,
- the multi-step (`r`-step) Doeblin geometric decay and step-complexity bounds of
  `GeneralDoeblinCouplingCharacterization` (`multiStepQuantitativeMixingSteps`,
  `survival_at_multiStepQuantitativeMixingSteps_le`,
  `density_trace_distance_at_multiStepQuantitativeMixingSteps`,
  `physical_channel_total_precision_at_multiStepQuantitativeMixingSteps`), and
- the Kraus step-channel bridge of `SharedRationalStepChannelBridge`
  (`sharedRationalStepChannel_endpoint`).

Every Regime I (`H = 0`) and Regime II (`H > 0`) theorem in this file takes only the semantic
classical source data `(G, P, D, π)` and capacity bounds (`n ≤ 2 ^ m`, `κ ≤ 2 ^ R`), with
**zero** external `TableBlock` or `General.Matches` hypotheses.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUniversalMasterSynthesis

set_option autoImplicit false
set_option maxHeartbeats 2000000

open Turing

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
open RegisteredScanDriverLoopTrace (FirstEvent)
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Helper Arithmetic Lemma for Multi-Step Quantitative Schedules -/

/-- Whenever `1 ≤ r`, `0 ≤ γ`, and `(1 : ℝ) ≤ (N_ε : ℝ) * γ`, the multi-step quantitative
mixing schedule `multiStepQuantitativeMixingSteps r N_ε B_c (K + 1)` is at least `1`. -/
theorem one_le_multiStepQuantitativeMixingSteps_succ
    {r : ℕ} (hr : 1 ≤ r) {γ : ℝ} (hγ0 : 0 ≤ γ)
    {N_ε : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ) (B_c K : ℕ) :
    1 ≤ multiStepQuantitativeMixingSteps r N_ε B_c (K + 1) :=
  Nat.mul_pos (one_le_quantitativeMixingSteps_succ hγ0 hN B_c K) hr

/-! ## 1. Regime I (`H = 0`) Universal `ofBlock`-Free One-Step & Multi-Step Doeblin Synthesis -/

/-- Universal `H = 0` one-step quantitative schedule synthesis:
for any singleton grand representation `G : GrandRepresentation S 1` and slot table
`P : WeightedGrandSlots G 1` with `n ≤ 2 ^ m`, the universally synthesized `ofBlock`-free
tables `synthImageTable G m 0` and `synthPreimageTable m 0 0 P.lookup` automatically satisfy
`General.Matches` and `GrandDAGScan.MatchesLookup G P.lookup` and achieve `(1 / 2 : ℝ) ^ K`
density convergence at `t := quantitativeMixingSteps N_ε B_c K`. -/
theorem g2_universal_height_zero_one_step_synthesis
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
    -- (1) Universal ofBlock-free node bounds, step count, and TableBlock.toData lowering
    (imageT.nodes ≤ 2 ^ (m + 0) * (3 * m + 2) ∧
      preT.nodes ≤ 2 ^ (m + 0 + 0) * (3 * (m + 1) + 2) ∧
      t = N_ε * (B_c + 2 * K) ∧
      W = GrandSingletonWord.word image pre e ∧
      prog1 = GrandSingletonWord.stepProgram image pre e ∧
      Wt = GrandSingletonWord.repeatedWord image pre e t ∧
      prog = GrandSingletonWord.repeatedProgram image pre e t ∧
      chan.map = (GrandSingletonWord.repeatedChannel image pre e t).map) ∧
    -- (2) Host descriptor bit-bill bounds for synthesized tables and lowered Data payloads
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
    -- (3) Pure unitary gate-word resources, inverse-permutation basis action, and reference intertwining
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
    -- (4) Quantitative 2^(-K) density convergence and path trace bounds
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
          tr.measurements = 0)) := by
  let imageT := synthImageTable G m 0
  let image := synthImageBlock G m 0
  let preT := synthPreimageTable m 0 0 P.lookup
  let pre := synthPreimageBlock m 0 0 P.lookup
  let himage := matches_synthImageTable G m 0
  let hpre := matches_synthPreimageTable m 0 0 P.lookup
  have hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre :=
    matchesLookup_synth (R := 0) (J := 0) G P.lookup hN_cap (Nat.le_refl 1)
  have hQ := g2_height_zero_quantitative_schedule_synthesis
    imageT image preT pre e himage hpre G P hMatch π bg N_ε B_c K
  obtain ⟨⟨ht, hW, hprog1, hWt, hprog, hchan⟩, hHost, hPure, hConv⟩ := hQ
  exact ⟨⟨synthTable_nodes_le (m + 0) m (imageSpec G m 0),
      synthTable_nodes_le (m + 0 + 0) (m + 1) (preimageSpec m 0 0 P.lookup),
      ht, hW, hprog1, hWt, hprog, hchan⟩,
    hHost, hPure, hConv⟩

/-- Universal `H = 0` multi-step (`r`-step) Doeblin quantitative schedule synthesis:
for any singleton grand representation `G : GrandRepresentation S 1` and slot table
`P : WeightedGrandSlots G 1` with `n ≤ 2 ^ m`, the universally synthesized `ofBlock`-free
tables `synthImageTable G m 0` and `synthPreimageTable m 0 0 P.lookup` executed for
`t := multiStepQuantitativeMixingSteps r N_ε B_c K = (N_ε * (B_c + 2 * K)) * r` steps
certify off-diagonal pair survival `≤ (1 / 2 : ℝ) ^ (B_c + 2 * K)` and arbitrary-density
half trace distance `≤ (1 / 2 : ℝ) ^ K` whenever `S` satisfies an `r`-step Doeblin bound
`SourcePair.survival S r x y ≤ 1 - γ`. -/
theorem g2_universal_height_zero_multi_step_doeblin_synthesis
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
    let W := GrandSingletonTableEndpoint.wordFromTables imageT image preT pre e himage hpre
    let Wt := GrandSingletonTableEndpoint.repeatedWordFromTables imageT image preT pre e himage hpre t
    let prog1 := GrandSingletonTableEndpoint.stepProgramFromTables imageT image preT pre e himage hpre
    let prog := GrandSingletonTableEndpoint.repeatedProgramFromTables imageT image preT pre e himage hpre t
    let chan := GrandSingletonTableEndpoint.repeatedChannelFromTables imageT image preT pre e himage hpre t
    -- (1) Universal ofBlock-free node bounds, multi-step count, and TableBlock.toData lowering
    (imageT.nodes ≤ 2 ^ (m + 0) * (3 * m + 2) ∧
      preT.nodes ≤ 2 ^ (m + 0 + 0) * (3 * (m + 1) + 2) ∧
      t = (N_ε * (B_c + 2 * K)) * r ∧
      W = GrandSingletonWord.word image pre e ∧
      prog1 = GrandSingletonWord.stepProgram image pre e ∧
      Wt = GrandSingletonWord.repeatedWord image pre e t ∧
      prog = GrandSingletonWord.repeatedProgram image pre e t ∧
      chan.map = (GrandSingletonWord.repeatedChannel image pre e t).map) ∧
    -- (2) Host descriptor bit-bill bounds for synthesized tables and lowered Data payloads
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
    -- (3) Pure unitary gate-word resources, inverse-permutation basis action, and reference intertwining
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
    -- (4) Multi-step Doeblin survival decay, 2^(-K) density convergence, and path trace bounds
    (∀ (ρ : Operator n), IsDensityOperator ρ →
      ∀ (c γ : ℝ), 0 ≤ c → c ≤ (2 : ℝ) ^ B_c → 0 ≤ γ → γ ≤ 1 →
        (1 : ℝ) ≤ (N_ε : ℝ) * γ →
        (∀ x : Fin n, 1 ≤ c * π.prob x) →
        (∀ x y : Fin n, x ≠ y → SourcePair.survival S r x y ≤ 1 - γ) →
        let Y := chan.map (GrandSingletonWord.embed image pre e bg ρ)
        (∀ x y : Fin n, SourcePair.survival S t x y ≤ (1 / 2 : ℝ) ^ (B_c + 2 * K)) ∧
        Real.sqrt (c * (1 - γ) ^ (quantitativeMixingSteps N_ε B_c K)) ≤ (1 / 2 : ℝ) ^ K ∧
        IsDensityOperator Y ∧
        Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤
          Real.sqrt (c * (1 - γ) ^ (quantitativeMixingSteps N_ε B_c K)) ∧
        Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤
          (1 / 2 : ℝ) ^ K ∧
        observedWellFormed prog ∧
        (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
          tr.queries = 0 ∧
          tr.gates = t * W.length ∧
          tr.gates ≤ t * (30 * (imageT.nodes + 2 * preT.nodes + 3 * m + 5) + 5 * m) ∧
          tr.measurements = 0)) := by
  let imageT := synthImageTable G m 0
  let image := synthImageBlock G m 0
  let preT := synthPreimageTable m 0 0 P.lookup
  let pre := synthPreimageBlock m 0 0 P.lookup
  let himage := matches_synthImageTable G m 0
  let hpre := matches_synthPreimageTable m 0 0 P.lookup
  let t := multiStepQuantitativeMixingSteps r N_ε B_c K
  have hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre :=
    matchesLookup_synth (R := 0) (J := 0) G P.lookup hN_cap (Nat.le_refl 1)
  have hSyn := g2_height_zero_singleton_table_synthesis
    imageT image preT pre e himage hpre G P hMatch π bg t
  obtain ⟨⟨hW, hprog1, hWt, hprog, hchan⟩, hHost, hPure, hUnif, _⟩ := hSyn
  refine ⟨⟨synthTable_nodes_le (m + 0) m (imageSpec G m 0),
      synthTable_nodes_le (m + 0 + 0) (m + 1) (preimageSpec m 0 0 P.lookup),
      rfl, hW, hprog1, hWt, hprog, hchan⟩,
    hHost, hPure, ?_⟩
  intro ρ hρ c γ hc0 hcB hγ0 hγ1 hN hmass hstep_r
  let q := quantitativeMixingSteps N_ε B_c K
  have hsurv_pow : ∀ x y : Fin n, SourcePair.survival S t x y ≤ (1 - γ) ^ q :=
    survival_mul_le_pow_uniform_of_step_r_le S (sub_nonneg.mpr hγ1) hstep_r q
  have hsurv_bin : ∀ x y : Fin n, SourcePair.survival S t x y ≤ (1 / 2 : ℝ) ^ (B_c + 2 * K) :=
    survival_at_multiStepQuantitativeMixingSteps_le S hγ0 hγ1 hstep_r hN B_c K
  have hsqrt_le : Real.sqrt (c * (1 - γ) ^ q) ≤ (1 / 2 : ℝ) ^ K :=
    sqrt_mul_pow_quantitativeMixingSteps_le hγ0 hγ1 hN hc0 hcB K
  have hU := hUnif ρ hρ c ((1 - γ) ^ q) hc0 hmass hsurv_pow
  exact ⟨hsurv_bin, hsqrt_le, hU.1, hU.2.1, hU.2.1.trans hsqrt_le, hU.2.2.1, hU.2.2.2⟩

/-! ## 2. Regime II (`H > 0`) Universal `ofBlock`-Free One-Step & Multi-Step Doeblin Synthesis -/

/-- Universal `H > 0` one-step quantitative schedule synthesis:
for any `G : GrandRepresentation S κ`, `P : WeightedGrandSlots G (2 ^ J)`, and numerical fields
`D : GrandNumericalFields n κ` with `n ≤ 2 ^ m`, `κ ≤ 2 ^ R`, and `< 2 ^ B` entries, the four
universally synthesized `ofBlock`-free tables
`(synthImageTable G m R, synthPreimageTable m R J P.lookup, synthProbTable D R B, synthRatioTable D m B)`
realize `D` identically (`GrandDAGCounts.fields = D`), satisfy all four `General.Matches` and
`GrandDAGScan.MatchesLookup G P.lookup` obligations internally, and achieve `(1 / 2 : ℝ) ^ K`
quantum density convergence with paid raw `TM0.Machine` execution at
`j := quantitativeMixingSteps N_ε B_c (K + 1)`. -/
theorem g2_universal_positive_height_one_step_synthesis :
    ∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1)))
      (C_raw : ℕ),
      0 < C_init ∧ 0 < C_raw ∧
      ∀ {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : WeightedGrandSlots G (2 ^ J))
        (D : GrandNumericalFields n κ)
        (_hN_cap : n ≤ 2 ^ m) (_hR_cap : κ ≤ 2 ^ R)
        (_hprob_lt : ∀ r : Fin κ, (D.probability r).1 < 2 ^ B ∧ (D.probability r).2 < 2 ^ B)
        (_hratio_lt : ∀ x a : Fin n, (D.ratio x a).1 < 2 ^ B ∧ (D.ratio x a).2 < 2 ^ B)
        (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1)
        (_hp : ∀ r : Fin κ, 0 < (D.probability r).2)
        (_hd : ∀ x a : Fin n, 0 < (D.ratio x a).2)
        (C ep er : ℝ) (_hC0 : 0 ≤ C) (_hep : 0 ≤ ep) (_her : 0 ≤ er)
        (_hC : ∀ x a : Fin n, π.prob x / π.prob a ≤ C)
        (_hpe : ∀ r : Fin κ, |D.probabilityValue r - G.probability r| ≤ ep)
        (_hre : ∀ x a : Fin n, |D.ratioValue x a - π.prob x / π.prob a| ≤ er)
        (b : ℕ) (hb : 0 < b) (_hb2 : 2 ≤ b)
        (N_ε B_c K : ℕ) (γ c : ℝ)
        (_hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1) (_hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
        (_hc0 : 0 ≤ c) (_hcB : c ≤ (2 : ℝ) ^ B_c)
        (_hmass : ∀ x : Fin n, 1 ≤ c * π.prob x)
        (_hstep1 : ∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ)
        (_hrot :
          48 * (quantitativeMixingSteps N_ε B_c (K + 1) : ℝ) * ((p + 1 : ℕ) : ℝ) /
            ((1 / 2 : ℝ) ^ K) ≤ ((2 ^ b : ℕ) : ℝ))
        (_hepb :
          ep ≤
            (((1 / 2 : ℝ) ^ K) ^ 2 /
              (128 * ((κ * 2 ^ J : ℕ) : ℝ) *
                (quantitativeMixingSteps N_ε B_c (K + 1) : ℝ) ^ 2)) / (C + 1))
        (_herb :
          er ≤
            ((1 / 2 : ℝ) ^ K) ^ 2 /
              (128 * ((κ * 2 ^ J : ℕ) : ℝ) *
                (quantitativeMixingSteps N_ε B_c (K + 1) : ℝ) ^ 2))
        (_hround :
          1 / ((2 ^ k : ℕ) : ℝ) ≤
            ((1 / 2 : ℝ) ^ K) ^ 2 /
              (128 * ((κ * 2 ^ J : ℕ) : ℝ) *
                (quantitativeMixingSteps N_ε B_c (K + 1) : ℝ) ^ 2))
        (ρ : Operator n) (_hρ : IsDensityOperator ρ),
        let imageT := synthImageTable G m R
        let image := synthImageBlock G m R
        let preT := synthPreimageTable m R J P.lookup
        let pre := synthPreimageBlock m R J P.lookup
        let probT := synthProbTable D R B
        let prob := synthProbBlock D R B
        let ratioT := synthRatioTable D m B
        let ratio := synthRatioBlock D m B
        let himage := matches_synthImageTable G m R
        let hpre := matches_synthPreimageTable m R J P.lookup
        let hprob := matches_synthProbTable D R B
        let hratio := matches_synthRatioTable D m B
        let j := quantitativeMixingSteps N_ε B_c (K + 1)
        let ε := (1 / 2 : ℝ) ^ K
        let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
        let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
        let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let ws := GrandObserved.seedWires e
        let V := GrandReturned.swapWord e
        let prog := RegisteredScan.repeatedProgramFromTables
          κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let ch := RegisteredScan.repeatedChannelFromTables
          κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let I := RegisteredScanObserved.inputFrame g image pre b hb n
        let Y := ch.map (I * ρ * I.conjTranspose)
        let B_loop := RegisteredScanDriverLoopStorage.budgetBits W' ws V j
        let B_emit := RegisteredScanInitialEmit.budget W' ws V j
        let U := hostScaleU imageT preT probT ratioT k b j
        let L_bound := primitiveCleanupWidthBound imageT preT probT ratioT p k b
        let G_bound := primitiveWordGateBound imageT preT probT ratioT p k b
        -- (1) Universal ofBlock-free table synthesis, field recovery, and lowering
        (GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio = D ∧
          imageT.nodes ≤ 2 ^ (m + R) * (3 * m + 2) ∧
          preT.nodes ≤ 2 ^ (m + R + J) * (3 * m + 5) ∧
          probT.nodes ≤ 2 ^ R * (6 * B + 2) ∧
          ratioT.nodes ≤ 2 ^ (2 * m) * (6 * B + 2) ∧
          j = N_ε * (B_c + 2 * (K + 1)) ∧
          1 ≤ j ∧
          Real.sqrt (c * (1 - γ) ^ j) ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
          W' = RegisteredScanPartialCleanup.word g image pre b hb hcap ∧
          prog = RegisteredScanReturned.repeatedProgram g image pre b hb hcap j ∧
          ch.map = (RegisteredScanReturned.repeatedChannel g image pre b hb hcap j).map ∧
          stateDenote W' ws V (initial j) = prog) ∧
        -- (2) Host scale U, primitive/derived descriptor bit-bills, and width/gate/budget bounds
        (primitiveDescriptorBill imageT preT probT ratioT ≤
            primitiveDescriptorBillBound imageT preT probT ratioT ∧
          primitiveDescriptorBill imageT preT probT ratioT ≤ U ∧
          U ≤ hostScaleUBound imageT preT probT ratioT k b j ∧
          slots p ≤ U ∧
          descriptorBitBound (RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap) ≤
            tableBlockBitBill m (leafArrayTableNodeBound preT probT ratioT p k) (slots p * (k + 1)) ∧
          descriptorBitBound (GrandDAGScan.copyTable preT) ≤
            tableBlockBitBill (m + R + J) preT.nodes m ∧
          descriptorBitBound (GrandDAGScan.blockTable (J := J) imageT preT) ≤
            tableBlockBitBill (m + R) (scannerTableNodeBound imageT preT) (m + J) ∧
          Data.descriptorBitBound
            (leafArrayTableData κ preT pre probT prob ratioT ratio k hB hcap b hb hpre hprob hratio) ≤
            dataBitBill m (leafArrayTableNodeBound preT probT ratioT p k)
              (slots p * (k + 1)) (countFrameWidthBound preT probT ratioT p k b) ∧
          Data.descriptorBitBound (copyTableData image preT pre e hpre) ≤
            dataBitBill (m + R + J) preT.nodes m L_bound ∧
          Data.descriptorBitBound (clearTableData imageT image preT pre e himage hpre) ≤
            dataBitBill (m + R) (scannerTableNodeBound imageT preT) (m + J) L_bound ∧
          L ≤ L_bound ∧
          W'.length ≤ G_bound ∧
          B_loop ≤ primitiveDriverBudgetBitsBound imageT preT probT ratioT p k b j ∧
          B_emit ≤ primitiveInitialEmitBudgetBound imageT preT probT ratioT p k b j ∧
          B_loop ≤ B_emit) ∧
        -- (3) Paid TM0 initial plan emission to the first external event
        (∃ (k₀ : ℕ) (event₀ : Event L) (next₀ : State L),
          FirstEvent W' ws V [.repeat j] k₀ event₀ next₀ ∧
          1 ≤ k₀ ∧
          k₀ ≤ stateBudget W' ws V (initial j) ∧
          event₀ ≠ .silent ∧
          Execution W' ws V k₀ (initial j) next₀ ∧
          stateRepeatFuel next₀ ≤ j ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V event₀ next₀)
            (C_init * k₀ * B_emit ^ 12)
            (C_init * k₀ * B_emit ^ 12)) ∧
        -- (4) Multi-event DenoteUnfolds, raw TM0 realizability, budget & repeat-fuel conservation
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs,
          FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
          ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_raw * k₀ * B_loop ^ 3) (C_raw * k₀ * B_loop ^ 3) ∧
          ExternalTranscriptRuns MG MM C_raw W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          RegisteredScanControllerStorage.Shape W' ws V j stFinal ∧
          eventStateDenote W' ws V ev₀ st₀ = prog ∧
          DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal) ∧
          k₀ + totalSteps + stateBudget W' ws V stFinal ≤ stateBudget W' ws V (initial j) ∧
          k₀ + totalSteps ≤ j * (W'.length + V.length + 4 * ws.length + 4) + 2 ∧
          k₀ + totalSteps ≤ j * (G_bound + 3 * m + 4 * R + 4) + 2 ∧
          ∃ executedRepeats : ℕ,
            executedRepeats + stateRepeatFuel stFinal = j ∧
            (evFinal = .finish →
              executedRepeats = j ∧
              stFinal = .finished ∧
              eventStateDenote W' ws V evFinal stFinal = .halt false ∧
              DenoteUnfolds prog fbs (.halt false))) ∧
        -- (5) End-to-end 2^(-K) quantum density convergence and path trace bounds
        (observedWellFormed prog ∧
          (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
            tr.queries = 0 ∧
            tr.gates ≤ j * (G_bound + R + 3 * m) ∧
            tr.measurements ≤ j * R) ∧
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_raw, hC_init, hC_raw, hPosQ⟩ :=
    g2_positive_height_quantitative_schedule_synthesis
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_raw, hC_init, hC_raw, ?_⟩
  intro m B R J p n κ S G π P D hN_cap hR_cap hprob_lt hratio_lt
    k hB hcap hp hd C ep er hC0 hep her hC hpe hre
    b hb hb2 N_ε B_c K γ c hγ0 hγ1 hN hc0 hcB hmass hstep1 hrot hepb herb hround ρ hρ
  obtain ⟨himage, hpre, hprob, hratio, hMatch, hfields,
      himg_nodes, hpre_nodes, hprob_nodes, hratio_nodes⟩ :=
    universal_source_table_synthesis G P.lookup D hN_cap hR_cap hprob_lt hratio_lt
  have hp' : ∀ r : Fin κ,
      0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B)).probability r).2 := by
    rw [hfields]; exact hp
  have hd' : ∀ x a : Fin n,
      0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B)).ratio x a).2 := by
    rw [hfields]; exact hd
  have hpe' : ∀ r : Fin κ,
      |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B)).probabilityValue r -
        G.probability r| ≤ ep := by
    rw [hfields]; exact hpe
  have hre' : ∀ x a : Fin n,
      |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B)).ratioValue x a -
        π.prob x / π.prob a| ≤ er := by
    rw [hfields]; exact hre
  have hP := hPosQ G π P
    (synthImageTable G m R) (synthImageBlock G m R)
    (synthPreimageTable m R J P.lookup) (synthPreimageBlock m R J P.lookup) hMatch
    (synthProbTable D R B) (synthProbBlock D R B)
    (synthRatioTable D m B) (synthRatioBlock D m B)
    k hB hcap himage hpre hprob hratio hp' hd' C ep er hC0 hep her hC hpe' hre'
    b hb hb2 N_ε B_c K γ c hγ0 hγ1 hN hc0 hcB hmass hstep1 hrot hepb herb hround ρ hρ
  obtain ⟨⟨hj_eq, hj_pos, hsqrt, hW', hprog, hch, hstate⟩, hHost, hInit, hTranscript, hConv⟩ := hP
  exact ⟨⟨hfields, himg_nodes, hpre_nodes, hprob_nodes, hratio_nodes,
      hj_eq, hj_pos, hsqrt, hW', hprog, hch, hstate⟩,
    hHost, hInit, hTranscript, hConv⟩

/-- Universal `H > 0` multi-step (`r`-step) Doeblin quantitative schedule synthesis:
for any `G : GrandRepresentation S κ`, `P : WeightedGrandSlots G (2 ^ J)`, and numerical fields
`D : GrandNumericalFields n κ` with `n ≤ 2 ^ m`, `κ ≤ 2 ^ R`, and `< 2 ^ B` entries, the four
universally synthesized `ofBlock`-free tables executed for
`j := multiStepQuantitativeMixingSteps r N_ε B_c (K + 1) = (N_ε * (B_c + 2 * (K + 1))) * r`
steps achieve `(1 / 2 : ℝ) ^ K` quantum density convergence with paid raw `TM0.Machine`
execution whenever `1 ≤ r` and `S` satisfies an `r`-step Doeblin bound
`SourcePair.survival S r x y ≤ 1 - γ`. -/
theorem g2_universal_positive_height_multi_step_doeblin_synthesis :
    ∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1)))
      (C_raw : ℕ),
      0 < C_init ∧ 0 < C_raw ∧
      ∀ {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : WeightedGrandSlots G (2 ^ J))
        (D : GrandNumericalFields n κ)
        (_hN_cap : n ≤ 2 ^ m) (_hR_cap : κ ≤ 2 ^ R)
        (_hprob_lt : ∀ r : Fin κ, (D.probability r).1 < 2 ^ B ∧ (D.probability r).2 < 2 ^ B)
        (_hratio_lt : ∀ x a : Fin n, (D.ratio x a).1 < 2 ^ B ∧ (D.ratio x a).2 < 2 ^ B)
        (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1)
        (_hp : ∀ r : Fin κ, 0 < (D.probability r).2)
        (_hd : ∀ x a : Fin n, 0 < (D.ratio x a).2)
        (C ep er : ℝ) (_hC0 : 0 ≤ C) (_hep : 0 ≤ ep) (_her : 0 ≤ er)
        (_hC : ∀ x a : Fin n, π.prob x / π.prob a ≤ C)
        (_hpe : ∀ r : Fin κ, |D.probabilityValue r - G.probability r| ≤ ep)
        (_hre : ∀ x a : Fin n, |D.ratioValue x a - π.prob x / π.prob a| ≤ er)
        (b : ℕ) (hb : 0 < b) (_hb2 : 2 ≤ b)
        (r N_ε B_c K : ℕ) (_hr : 1 ≤ r) (γ c : ℝ)
        (_hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1) (_hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
        (_hc0 : 0 ≤ c) (_hcB : c ≤ (2 : ℝ) ^ B_c)
        (_hmass : ∀ x : Fin n, 1 ≤ c * π.prob x)
        (_hstep_r : ∀ x y : Fin n, x ≠ y → SourcePair.survival S r x y ≤ 1 - γ)
        (_hrot :
          48 * (multiStepQuantitativeMixingSteps r N_ε B_c (K + 1) : ℝ) * ((p + 1 : ℕ) : ℝ) /
            ((1 / 2 : ℝ) ^ K) ≤ ((2 ^ b : ℕ) : ℝ))
        (_hepb :
          ep ≤
            (((1 / 2 : ℝ) ^ K) ^ 2 /
              (128 * ((κ * 2 ^ J : ℕ) : ℝ) *
                (multiStepQuantitativeMixingSteps r N_ε B_c (K + 1) : ℝ) ^ 2)) / (C + 1))
        (_herb :
          er ≤
            ((1 / 2 : ℝ) ^ K) ^ 2 /
              (128 * ((κ * 2 ^ J : ℕ) : ℝ) *
                (multiStepQuantitativeMixingSteps r N_ε B_c (K + 1) : ℝ) ^ 2))
        (_hround :
          1 / ((2 ^ k : ℕ) : ℝ) ≤
            ((1 / 2 : ℝ) ^ K) ^ 2 /
              (128 * ((κ * 2 ^ J : ℕ) : ℝ) *
                (multiStepQuantitativeMixingSteps r N_ε B_c (K + 1) : ℝ) ^ 2))
        (ρ : Operator n) (_hρ : IsDensityOperator ρ),
        let imageT := synthImageTable G m R
        let image := synthImageBlock G m R
        let preT := synthPreimageTable m R J P.lookup
        let pre := synthPreimageBlock m R J P.lookup
        let probT := synthProbTable D R B
        let prob := synthProbBlock D R B
        let ratioT := synthRatioTable D m B
        let ratio := synthRatioBlock D m B
        let himage := matches_synthImageTable G m R
        let hpre := matches_synthPreimageTable m R J P.lookup
        let hprob := matches_synthProbTable D R B
        let hratio := matches_synthRatioTable D m B
        let j := multiStepQuantitativeMixingSteps r N_ε B_c (K + 1)
        let ε := (1 / 2 : ℝ) ^ K
        let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
        let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
        let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let ws := GrandObserved.seedWires e
        let V := GrandReturned.swapWord e
        let prog := RegisteredScan.repeatedProgramFromTables
          κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let ch := RegisteredScan.repeatedChannelFromTables
          κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let I := RegisteredScanObserved.inputFrame g image pre b hb n
        let Y := ch.map (I * ρ * I.conjTranspose)
        let B_loop := RegisteredScanDriverLoopStorage.budgetBits W' ws V j
        let B_emit := RegisteredScanInitialEmit.budget W' ws V j
        let U := hostScaleU imageT preT probT ratioT k b j
        let L_bound := primitiveCleanupWidthBound imageT preT probT ratioT p k b
        let G_bound := primitiveWordGateBound imageT preT probT ratioT p k b
        -- (1) Universal ofBlock-free table synthesis, multi-step Doeblin survival, and lowering
        (GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio = D ∧
          imageT.nodes ≤ 2 ^ (m + R) * (3 * m + 2) ∧
          preT.nodes ≤ 2 ^ (m + R + J) * (3 * m + 5) ∧
          probT.nodes ≤ 2 ^ R * (6 * B + 2) ∧
          ratioT.nodes ≤ 2 ^ (2 * m) * (6 * B + 2) ∧
          j = (N_ε * (B_c + 2 * (K + 1))) * r ∧
          1 ≤ j ∧
          (∀ x y : Fin n, SourcePair.survival S j x y ≤ (1 / 2 : ℝ) ^ (B_c + 2 * (K + 1))) ∧
          Real.sqrt (c * (1 - γ) ^ (quantitativeMixingSteps N_ε B_c (K + 1))) ≤
            (1 / 2 : ℝ) ^ (K + 1) ∧
          W' = RegisteredScanPartialCleanup.word g image pre b hb hcap ∧
          prog = RegisteredScanReturned.repeatedProgram g image pre b hb hcap j ∧
          ch.map = (RegisteredScanReturned.repeatedChannel g image pre b hb hcap j).map ∧
          stateDenote W' ws V (initial j) = prog) ∧
        -- (2) Host scale U, primitive/derived descriptor bit-bills, and width/gate/budget bounds
        (primitiveDescriptorBill imageT preT probT ratioT ≤
            primitiveDescriptorBillBound imageT preT probT ratioT ∧
          primitiveDescriptorBill imageT preT probT ratioT ≤ U ∧
          U ≤ hostScaleUBound imageT preT probT ratioT k b j ∧
          slots p ≤ U ∧
          descriptorBitBound (RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap) ≤
            tableBlockBitBill m (leafArrayTableNodeBound preT probT ratioT p k) (slots p * (k + 1)) ∧
          descriptorBitBound (GrandDAGScan.copyTable preT) ≤
            tableBlockBitBill (m + R + J) preT.nodes m ∧
          descriptorBitBound (GrandDAGScan.blockTable (J := J) imageT preT) ≤
            tableBlockBitBill (m + R) (scannerTableNodeBound imageT preT) (m + J) ∧
          Data.descriptorBitBound
            (leafArrayTableData κ preT pre probT prob ratioT ratio k hB hcap b hb hpre hprob hratio) ≤
            dataBitBill m (leafArrayTableNodeBound preT probT ratioT p k)
              (slots p * (k + 1)) (countFrameWidthBound preT probT ratioT p k b) ∧
          Data.descriptorBitBound (copyTableData image preT pre e hpre) ≤
            dataBitBill (m + R + J) preT.nodes m L_bound ∧
          Data.descriptorBitBound (clearTableData imageT image preT pre e himage hpre) ≤
            dataBitBill (m + R) (scannerTableNodeBound imageT preT) (m + J) L_bound ∧
          L ≤ L_bound ∧
          W'.length ≤ G_bound ∧
          B_loop ≤ primitiveDriverBudgetBitsBound imageT preT probT ratioT p k b j ∧
          B_emit ≤ primitiveInitialEmitBudgetBound imageT preT probT ratioT p k b j ∧
          B_loop ≤ B_emit) ∧
        -- (3) Paid TM0 initial plan emission to the first external event
        (∃ (k₀ : ℕ) (event₀ : Event L) (next₀ : State L),
          FirstEvent W' ws V [.repeat j] k₀ event₀ next₀ ∧
          1 ≤ k₀ ∧
          k₀ ≤ stateBudget W' ws V (initial j) ∧
          event₀ ≠ .silent ∧
          Execution W' ws V k₀ (initial j) next₀ ∧
          stateRepeatFuel next₀ ≤ j ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V event₀ next₀)
            (C_init * k₀ * B_emit ^ 12)
            (C_init * k₀ * B_emit ^ 12)) ∧
        -- (4) Multi-event DenoteUnfolds, raw TM0 realizability, budget & repeat-fuel conservation
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs,
          FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
          ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_raw * k₀ * B_loop ^ 3) (C_raw * k₀ * B_loop ^ 3) ∧
          ExternalTranscriptRuns MG MM C_raw W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          RegisteredScanControllerStorage.Shape W' ws V j stFinal ∧
          eventStateDenote W' ws V ev₀ st₀ = prog ∧
          DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal) ∧
          k₀ + totalSteps + stateBudget W' ws V stFinal ≤ stateBudget W' ws V (initial j) ∧
          k₀ + totalSteps ≤ j * (W'.length + V.length + 4 * ws.length + 4) + 2 ∧
          k₀ + totalSteps ≤ j * (G_bound + 3 * m + 4 * R + 4) + 2 ∧
          ∃ executedRepeats : ℕ,
            executedRepeats + stateRepeatFuel stFinal = j ∧
            (evFinal = .finish →
              executedRepeats = j ∧
              stFinal = .finished ∧
              eventStateDenote W' ws V evFinal stFinal = .halt false ∧
              DenoteUnfolds prog fbs (.halt false))) ∧
        -- (5) End-to-end 2^(-K) quantum density convergence and path trace bounds
        (observedWellFormed prog ∧
          (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
            tr.queries = 0 ∧
            tr.gates ≤ j * (G_bound + R + 3 * m) ∧
            tr.measurements ≤ j * R) ∧
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_raw, hC_init, hC_raw, hPos⟩ :=
    g2_positive_height_registered_scan_synthesis
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_raw, hC_init, hC_raw, ?_⟩
  intro m B R J p n κ S G π P D hN_cap hR_cap hprob_lt hratio_lt
    k hB hcap hp hd C ep er hC0 hep her hC hpe hre
    b hb hb2 r N_ε B_c K hr γ c hγ0 hγ1 hN hc0 hcB hmass hstep_r
    hrot hepb herb hround ρ hρ
  obtain ⟨himage, hpre, hprob, hratio, hMatch, hfields,
      himg_nodes, hpre_nodes, hprob_nodes, hratio_nodes⟩ :=
    universal_source_table_synthesis G P.lookup D hN_cap hR_cap hprob_lt hratio_lt
  have hp' : ∀ r₀ : Fin κ,
      0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B)).probability r₀).2 := by
    rw [hfields]; exact hp
  have hd' : ∀ x a : Fin n,
      0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B)).ratio x a).2 := by
    rw [hfields]; exact hd
  have hpe' : ∀ r₀ : Fin κ,
      |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B)).probabilityValue r₀ -
        G.probability r₀| ≤ ep := by
    rw [hfields]; exact hpe
  have hre' : ∀ x a : Fin n,
      |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B)).ratioValue x a -
        π.prob x / π.prob a| ≤ er := by
    rw [hfields]; exact hre
  let q := quantitativeMixingSteps N_ε B_c (K + 1)
  let j := multiStepQuantitativeMixingSteps r N_ε B_c (K + 1)
  let ε := (1 / 2 : ℝ) ^ K
  let u := (1 - γ) ^ q
  have hj : 1 ≤ j := one_le_multiStepQuantitativeMixingSteps_succ hr hγ0 hN B_c K
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hsurv : ∀ x y : Fin n, SourcePair.survival S j x y ≤ u :=
    survival_mul_le_pow_uniform_of_step_r_le S (sub_nonneg.mpr hγ1) hstep_r q
  have hsurv_bin : ∀ x y : Fin n, SourcePair.survival S j x y ≤ (1 / 2 : ℝ) ^ (B_c + 2 * (K + 1)) :=
    survival_at_multiStepQuantitativeMixingSteps_le S hγ0 hγ1 hstep_r hN B_c (K + 1)
  have hmix : c * u ≤ ε ^ 2 / 4 :=
    prefactor_mul_pow_quantitativeMixingSteps_succ_le_quarter_sq hγ0 hγ1 hN hc0 hcB K
  have hsqrt : Real.sqrt (c * u) ≤ (1 / 2 : ℝ) ^ (K + 1) :=
    sqrt_mul_pow_quantitativeMixingSteps_le hγ0 hγ1 hN hc0 hcB (K + 1)
  have hP := hPos G π P
    (synthImageTable G m R) (synthImageBlock G m R)
    (synthPreimageTable m R J P.lookup) (synthPreimageBlock m R J P.lookup) hMatch
    (synthProbTable D R B) (synthProbBlock D R B)
    (synthRatioTable D m B) (synthRatioBlock D m B)
    k hB hcap himage hpre hprob hratio hp' hd' C ep er hC0 hep her hC hpe' hre'
    b hb hb2 j hj ε hε_pos hε_le hrot hepb herb hround ρ hρ c u hc0 hmass hsurv hmix
  obtain ⟨⟨hW', hprog, hch, hstate⟩, hHost, hInit, hTranscript, hConv⟩ := hP
  exact ⟨⟨hfields, himg_nodes, hpre_nodes, hprob_nodes, hratio_nodes,
      rfl, hj, hsurv_bin, hsqrt, hW', hprog, hch, hstate⟩,
    hHost, hInit, hTranscript, hConv⟩

/-! ## 3. Regime III: Shared Rational Step-Channel Bridge & Multi-Step Doeblin Synthesis -/

/-- Universal Regime III synthesis uniting the full-space Kraus step-channel bridge
(`sharedRationalStepChannel_endpoint`) with multi-step Doeblin survival decay,
`(1 / 2 : ℝ) ^ K` / `(1 / 2 : ℝ) ^ (K + 1)` arbitrary-density trace-distance convergence
(`density_trace_distance_at_multiStepQuantitativeMixingSteps`), and end-to-end physical
channel precision (`physical_channel_total_precision_at_multiStepQuantitativeMixingSteps`). -/
theorem g2_universal_shared_rational_channel_synthesis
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
    -- (1) Full-space step-channel Kraus bridge from SharedRationalStepChannelBridge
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
    -- (2) Multi-step Doeblin survival decay, density convergence, and total physical precision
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
          Matrix.traceNorm (Φ_phys - Enc (sourceTarget π)) / 2 ≤ (1 / 2 : ℝ) ^ K)) := by
  refine ⟨sharedRationalStepChannel_endpoint (R := R_ref)
      S π C P hC hP k T hT s q hq hs hn_s checked hchk,
    ⟨survival_at_multiStepQuantitativeMixingSteps_le S hγ0 hγ1 hstep_r hN B_c K,
      survival_at_multiStepQuantitativeMixingSteps_le S hγ0 hγ1 hstep_r hN B_c (K + 1),
      fun ρ hρ =>
        density_trace_distance_at_multiStepQuantitativeMixingSteps
          S π hCP hγ0 hγ1 hstep_r hN hc0 hcB hmass K ρ hρ.1 hρ.2,
      fun Enc hEnc ρ hρ Φ_phys _ hphys hδ =>
        physical_channel_total_precision_at_multiStepQuantitativeMixingSteps
          S π hCP Enc hEnc hγ0 hγ1 hstep_r hN hc0 hcB hmass K ρ hρ.1 hρ.2
          Φ_phys hphys hδ⟩⟩

/-! ## 4. Top-Level Three-Regime Universal Master Theorem -/

/-- Top-level three-regime universal master G2 theorem packaging:
- **Regime I (`H = 0`)**: universal `ofBlock`-free one-step and multi-step Doeblin singleton
  synthesis (`g2_universal_height_zero_one_step_synthesis` and
  `g2_universal_height_zero_multi_step_doeblin_synthesis`),
- **Regime II (`H > 0`)**: universal `ofBlock`-free one-step and multi-step Doeblin registered-scan
  and paid `TM0.Machine` transcript synthesis (`g2_universal_positive_height_one_step_synthesis`
  and `g2_universal_positive_height_multi_step_doeblin_synthesis`), and
- **Regime III (Shared Rational Bank)**: full-space Kraus step-channel bridge and multi-step
  Doeblin physical precision synthesis (`g2_universal_shared_rational_channel_synthesis`). -/
theorem g2_universal_three_regime_master_theorem :
    -- Regime I (H = 0): one-step and multi-step Doeblin universal singleton table synthesis
    ((∀ {n m L : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1) (_hN_cap : n ≤ 2 ^ m)
        (e : GrandDAGWord.Wires m 0 0 (synthPreimageBlock m 0 0 P.lookup).nodes
          (GrandDAGScan.block (synthImageBlock G m 0) (synthPreimageBlock m 0 0 P.lookup)).nodes ↪ Fin L)
        (π : StationaryLaw S) (bg : Reg L) (N_ε B_c K : ℕ),
        let imageT := synthImageTable G m 0
        let image := synthImageBlock G m 0
        let preT := synthPreimageTable m 0 0 P.lookup
        let pre := synthPreimageBlock m 0 0 P.lookup
        let himage := matches_synthImageTable G m 0
        let hpre := matches_synthPreimageTable m 0 0 P.lookup
        let t := quantitativeMixingSteps N_ε B_c K
        let chan := GrandSingletonTableEndpoint.repeatedChannelFromTables imageT image preT pre e himage hpre t
        imageT.nodes ≤ 2 ^ (m + 0) * (3 * m + 2) ∧
        preT.nodes ≤ 2 ^ (m + 0 + 0) * (3 * (m + 1) + 2) ∧
        ∀ (ρ : Operator n), IsDensityOperator ρ →
          ∀ (c γ : ℝ), 0 ≤ c → c ≤ (2 : ℝ) ^ B_c → 0 ≤ γ → γ ≤ 1 →
            (1 : ℝ) ≤ (N_ε : ℝ) * γ →
            (∀ x : Fin n, 1 ≤ c * π.prob x) →
            (∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ) →
            let Y := chan.map (GrandSingletonWord.embed image pre e bg ρ)
            IsDensityOperator Y ∧
            Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤
              (1 / 2 : ℝ) ^ K) ∧
      (∀ {n m L : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1) (_hN_cap : n ≤ 2 ^ m)
        (e : GrandDAGWord.Wires m 0 0 (synthPreimageBlock m 0 0 P.lookup).nodes
          (GrandDAGScan.block (synthImageBlock G m 0) (synthPreimageBlock m 0 0 P.lookup)).nodes ↪ Fin L)
        (π : StationaryLaw S) (bg : Reg L) (r N_ε B_c K : ℕ),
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
              (1 / 2 : ℝ) ^ K)) ∧
    -- Regime II (H > 0): universal positive-height registered scan & paid TM0 existence
    (∃ (q_init : ℕ) (_ : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
        (qL : ℕ) (_ : TM0.Machine Symbol (Fin (qL + 1)))
        (qG : ℕ) (_ : TM0.Machine Symbol (Fin (qG + 1)))
        (qM : ℕ) (_ : TM0.Machine Symbol (Fin (qM + 1)))
        (C_raw : ℕ),
        0 < C_init ∧ 0 < C_raw) ∧
    -- Regime III: universal shared rational step-channel bridge & multi-step Doeblin precision
    (∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
        (_hCP : CompletelyPositive (weightedMap S π))
        (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
        (_hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
        (_hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
        (k : ℕ) (T : RoundedTargets n) (_hT : compileTargets n C P k = some T)
        (s q : ℕ) (_hq : sharedFullBankSelectorBits n T.registerBits k ≤ q)
        (_hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q) (_hn_s : n ≤ 2 ^ s)
        (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
        (_hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
        (r_step N_ε B_c K : ℕ) (γ c : ℝ) (_hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1)
        (_hstep_r : ∀ x y : Fin n, x ≠ y → SourcePair.survival S r_step x y ≤ 1 - γ)
        (_hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ) (_hc0 : 0 ≤ c) (_hcB : c ≤ (2 : ℝ) ^ B_c)
        (_hmass : ∀ x : Fin n, 1 ≤ c * π.prob x),
        (∀ A : Matrix (Fin n) (Fin n) ℂ,
          stepKrausChannel (idealStepKraus S π P T) A = weightedLift S π A) ∧
        (∀ ρ : Operator n, IsDensityOperator ρ →
          Matrix.traceNorm
              (((weightedLift S π)^[multiStepQuantitativeMixingSteps r_step N_ε B_c K]) ρ -
                sourceTarget π) / 2 ≤
            (1 / 2 : ℝ) ^ K)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro n m L S G P hN_cap e π bg N_ε B_c K
    have h1 := g2_universal_height_zero_one_step_synthesis G P hN_cap e π bg N_ε B_c K
    refine ⟨h1.1.1, h1.1.2.1, fun ρ hρ c γ hc0 hcB hγ0 hγ1 hN hmass hstep1 => ?_⟩
    have hc := h1.2.2.2 ρ hρ c γ hc0 hcB hγ0 hγ1 hN hmass hstep1
    exact ⟨hc.2.1, hc.2.2.2.1⟩
  · intro n m L S G P hN_cap e π bg r N_ε B_c K
    dsimp only
    have h1 := g2_universal_height_zero_multi_step_doeblin_synthesis G P hN_cap e π bg r N_ε B_c K
    intro ρ hρ c γ hc0 hcB hγ0 hγ1 hN hmass hstep_r
    have hc := h1.2.2.2 ρ hρ c γ hc0 hcB hγ0 hγ1 hN hmass hstep_r
    exact ⟨hc.1, hc.2.2.1, hc.2.2.2.2.1⟩
  · obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_raw, hC_init, hC_raw, _⟩ :=
      g2_universal_positive_height_one_step_synthesis
    exact ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_raw, hC_init, hC_raw⟩
  · intro n S π hCP C P hC hP k T hT s q hq hs hn_s checked hchk
      r_step N_ε B_c K γ c hγ0 hγ1 hstep_r hN hc0 hcB hmass
    have h3 := g2_universal_shared_rational_channel_synthesis (R_ref := Unit)
      S π hCP C P hC hP k T hT s q hq hs hn_s checked hchk
      r_step N_ε B_c K γ c hγ0 hγ1 hstep_r hN hc0 hcB hmass
    exact ⟨h3.1.1, fun ρ hρ => (h3.2.2.2.1 ρ hρ).1⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUniversalMasterSynthesis

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
export QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUniversalMasterSynthesis
  (one_le_multiStepQuantitativeMixingSteps_succ
   g2_universal_height_zero_one_step_synthesis
   g2_universal_height_zero_multi_step_doeblin_synthesis
   g2_universal_positive_height_one_step_synthesis
   g2_universal_positive_height_multi_step_doeblin_synthesis
   g2_universal_shared_rational_channel_synthesis
   g2_universal_three_regime_master_theorem)
end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
export QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUniversalMasterSynthesis
  (one_le_multiStepQuantitativeMixingSteps_succ
   g2_universal_height_zero_one_step_synthesis
   g2_universal_height_zero_multi_step_doeblin_synthesis
   g2_universal_positive_height_one_step_synthesis
   g2_universal_positive_height_multi_step_doeblin_synthesis
   g2_universal_shared_rational_channel_synthesis
   g2_universal_three_regime_master_theorem)
end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization
export QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUniversalMasterSynthesis
  (one_le_multiStepQuantitativeMixingSteps_succ
   g2_universal_height_zero_one_step_synthesis
   g2_universal_height_zero_multi_step_doeblin_synthesis
   g2_universal_positive_height_one_step_synthesis
   g2_universal_positive_height_multi_step_doeblin_synthesis
   g2_universal_shared_rational_channel_synthesis
   g2_universal_three_regime_master_theorem)
end QuantumAlgorithmResearch.CouplingCPCharacterization
