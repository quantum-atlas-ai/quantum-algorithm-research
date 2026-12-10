import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUnifiedG2Synthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalFullBankSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantitativeStepComplexity
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGConcreteTableInstances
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
# Quantitative Step-Schedule & Concrete-Instance G2 Synthesis

This module provides the Wave 8 Track 8C quantitative step-schedule synthesis across all
three G2 regimes by plugging `quantitativeMixingSteps N_ε B_c K = N_ε * (B_c + 2 * K)`,
the full-space `allStatesCompiledBank_endpoint`, and the explicit `TableBlock` instances of
`GrandDAGConcreteTableInstances` into the unified G2 endpoints of
`RegisteredScanUnifiedG2Synthesis`:

1. **Regime I Quantitative Schedule Synthesis
   (`g2_height_zero_quantitative_schedule_synthesis` &
    `g2_height_zero_concrete_identity_quantitative_schedule`)**:
   - Instantiates `g2_height_zero_singleton_table_synthesis` at
     `t := quantitativeMixingSteps N_ε B_c K = N_ε * (B_c + 2 * K)` and discharges the
     target-precision premise via `sqrt_mul_pow_quantitativeMixingSteps_le` and
     `sqrt_prefactor_mul_pow_quantitativeMixingSteps_le`, certifying half trace distance
     `≤ (1 / 2 : ℝ) ^ K` on every initial density operator `ρ` alongside all `H = 0`
     table-lowering, host-bill, and gate-resource bounds.
   - Specializes to `(identityImageTable m 0, identityPreimageTable m 0 0)` in
     `g2_height_zero_concrete_identity_quantitative_schedule` with explicit gate count
     `≤ (N_ε * (B_c + 2 * K)) * (95 * m + 210)` and zero queries/measurements.

2. **Regime II Quantitative Schedule Synthesis
   (`g2_positive_height_quantitative_schedule_synthesis`)**:
   - Instantiates `g2_positive_height_registered_scan_synthesis` at
     `j := quantitativeMixingSteps N_ε B_c (K + 1) = N_ε * (B_c + 2 * (K + 1))` and target
     binary accuracy `ε := (1 / 2 : ℝ) ^ K`, automatically deriving `1 ≤ j`,
     `SourcePair.survival S j x y ≤ (1 - γ) ^ j`, and
     `c * (1 - γ) ^ j ≤ ((1 / 2 : ℝ) ^ K) ^ 2 / 4` from `0 ≤ γ ≤ 1`,
     `(1 : ℝ) ≤ (N_ε : ℝ) * γ`, and `0 ≤ c ≤ (2 : ℝ) ^ B_c`, packaging the universal raw
     `TM0.Machine` tuple `(q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_raw)`,
     `hostScaleU` and descriptor bit-bills, multi-event `ExternalTranscriptRuns` +
     `DenoteUnfolds`, repeat-fuel conservation
     `executedRepeats + stateRepeatFuel stFinal = quantitativeMixingSteps N_ε B_c (K + 1)`,
     and binary-precision density convergence
     `Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ (1 / 2 : ℝ) ^ K`.

3. **Regime III Full-Bank & Quantitative Mixing Synthesis
   (`g2_full_rational_bank_and_quantitative_mixing_synthesis`)**:
   - Unites `allStatesCompiledBank_endpoint` (`SharedRationalFullBankSynthesis`) across the
     entire state space `List.finRange n` with `density_trace_distance_at_quantitativeMixingSteps`
     and `physical_channel_total_precision_at_quantitativeMixingSteps`
     (`GeneralQuantitativeStepComplexity`) at `t_K := quantitativeMixingSteps N_ε B_c K`
     and `t_{K+1} := quantitativeMixingSteps N_ε B_c (K + 1)`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeSchedule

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
open GrandDAGConcreteTableInstances
open RegisteredScanUnifiedG2
open RegisteredScanDriverLoopTrace (FirstEvent)
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Helper Arithmetic Lemmas for Quantitative Step Schedules -/

/-- Whenever `0 ≤ γ` and `(1 : ℝ) ≤ (N_ε : ℝ) * γ`, `N_ε` is positive and
`1 ≤ quantitativeMixingSteps N_ε B_c (K + 1)`. -/
theorem one_le_quantitativeMixingSteps_succ {γ : ℝ} (_hγ0 : 0 ≤ γ)
    {N_ε : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ) (B_c K : ℕ) :
    1 ≤ quantitativeMixingSteps N_ε B_c (K + 1) := by
  have hN_pos : 0 < N_ε := by
    by_contra h
    have h0 : N_ε = 0 := Nat.eq_zero_of_not_pos h
    subst h0
    norm_num at hN
  have hK_pos : 0 < B_c + 2 * (K + 1) := by omega
  exact Nat.mul_pos hN_pos hK_pos

/-- At `j := quantitativeMixingSteps N_ε B_c (K + 1)`, if `0 ≤ γ ≤ 1`,
`(1 : ℝ) ≤ (N_ε : ℝ) * γ`, and `0 ≤ c ≤ (2 : ℝ) ^ B_c`, then
`c * (1 - γ) ^ j ≤ ((1 / 2 : ℝ) ^ K) ^ 2 / 4`. -/
theorem prefactor_mul_pow_quantitativeMixingSteps_succ_le_quarter_sq
    {γ c : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {N_ε B_c : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
    (hc0 : 0 ≤ c) (hcB : c ≤ (2 : ℝ) ^ B_c) (K : ℕ) :
    c * (1 - γ) ^ (quantitativeMixingSteps N_ε B_c (K + 1)) ≤
      ((1 / 2 : ℝ) ^ K) ^ 2 / 4 := by
  have hsq := prefactor_mul_pow_quantitativeMixingSteps_le_sq hγ0 hγ1 hN hc0 hcB (K + 1)
  have hpow : ((1 / 2 : ℝ) ^ (K + 1)) ^ 2 = ((1 / 2 : ℝ) ^ K) ^ 2 / 4 := by
    rw [pow_succ]
    ring
  rwa [hpow] at hsq

/-! ## Regime I: Height-Zero (`H = 0`) Quantitative Step-Schedule & Concrete Identity Synthesis -/

/-- Flagship Regime I (`H = 0`) quantitative schedule synthesis:
plugs `t := quantitativeMixingSteps N_ε B_c K = N_ε * (B_c + 2 * K)` into
`g2_height_zero_singleton_table_synthesis` and discharges the target-accuracy premise via
`sqrt_mul_pow_quantitativeMixingSteps_le` and `sqrt_prefactor_mul_pow_quantitativeMixingSteps_le`,
certifying half trace distance `≤ (1 / 2 : ℝ) ^ K` on every initial density operator `ρ`
alongside all `H = 0` table-lowering, host-bill, and gate-resource bounds. -/
theorem g2_height_zero_quantitative_schedule_synthesis
    {n m L : ℕ} {S : CouplingSource (Fin n)}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre)
    (π : StationaryLaw S) (bg : Reg L)
    (N_ε B_c K : ℕ) :
    let t := quantitativeMixingSteps N_ε B_c K
    let W := GrandSingletonTableEndpoint.wordFromTables imageT image preT pre e himage hpre
    let Wt := GrandSingletonTableEndpoint.repeatedWordFromTables imageT image preT pre e himage hpre t
    let prog1 := GrandSingletonTableEndpoint.stepProgramFromTables imageT image preT pre e himage hpre
    let prog := GrandSingletonTableEndpoint.repeatedProgramFromTables imageT image preT pre e himage hpre t
    let chan := GrandSingletonTableEndpoint.repeatedChannelFromTables imageT image preT pre e himage hpre t
    -- (1) Explicit step count and TableBlock.toData source lowering identities
    (t = N_ε * (B_c + 2 * K) ∧
      W = GrandSingletonWord.word image pre e ∧
      prog1 = GrandSingletonWord.stepProgram image pre e ∧
      Wt = GrandSingletonWord.repeatedWord image pre e t ∧
      prog = GrandSingletonWord.repeatedProgram image pre e t ∧
      chan.map = (GrandSingletonWord.repeatedChannel image pre e t).map) ∧
    -- (2) Host descriptor bit-bill bounds for primitive tables and lowered Data payloads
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
    -- (3) Pure unitary gate-word resources, exact inverse-permutation basis action, and reference intertwining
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
    -- (4) Quantitative 2^(-K) density convergence and path trace bounds at t = quantitativeMixingSteps N_ε B_c K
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
  let t := quantitativeMixingSteps N_ε B_c K
  have hSyn := g2_height_zero_singleton_table_synthesis
    imageT image preT pre e himage hpre G P hMatch π bg t
  obtain ⟨⟨hW, hprog1, hWt, hprog, hchan⟩, hHost, hPure, hUnif, hExp⟩ := hSyn
  refine ⟨⟨rfl, hW, hprog1, hWt, hprog, hchan⟩, hHost, hPure, ?_⟩
  intro ρ hρ c γ hc0 hcB hγ0 hγ1 hN hmass hstep1
  have hsqrt_le : Real.sqrt (c * (1 - γ) ^ t) ≤ (1 / 2 : ℝ) ^ K :=
    sqrt_mul_pow_quantitativeMixingSteps_le hγ0 hγ1 hN hc0 hcB K
  have hsqrt_prod_le : Real.sqrt c * Real.sqrt ((1 - γ) ^ t) ≤ (1 / 2 : ℝ) ^ K :=
    sqrt_prefactor_mul_pow_quantitativeMixingSteps_le hγ0 hγ1 hN hc0 hcB K
  have hsurv : ∀ x y : Fin n, SourcePair.survival S t x y ≤ (1 - γ) ^ t :=
    survival_le_pow_uniform_of_step_one_le S (sub_nonneg.mpr hγ1) hstep1 t
  have hU := hUnif ρ hρ c ((1 - γ) ^ t) hc0 hmass hsurv
  have hE := hExp ρ hρ c γ ((1 / 2 : ℝ) ^ K) hc0 hγ0 hγ1 hmass hstep1 hsqrt_le
  exact ⟨hsqrt_prod_le, hE.1, hE.2.1, hE.2.2, hU.2.2.1, hU.2.2.2⟩

/-- Concrete `H = 0` identity-table specialization of `g2_height_zero_quantitative_schedule_synthesis`
on `(identityImageTable m 0, identityPreimageTable m 0 0)` with explicit gate bound
`≤ (N_ε * (B_c + 2 * K)) * (95 * m + 210)` and binary accuracy `(1 / 2 : ℝ) ^ K`. -/
theorem g2_height_zero_concrete_identity_quantitative_schedule
    {n m L : ℕ} {S : CouplingSource (Fin n)}
    (e : GrandDAGWord.Wires m 0 0 (identityPreimageBlock m 0 0).nodes
      (GrandDAGScan.block (identityImageBlock m 0) (identityPreimageBlock m 0 0)).nodes ↪ Fin L)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup
      (identityImageBlock m 0) (identityPreimageBlock m 0 0))
    (π : StationaryLaw S) (bg : Reg L)
    (N_ε B_c K : ℕ) :
    let imageT := identityImageTable m 0
    let image := identityImageBlock m 0
    let preT := identityPreimageTable m 0 0
    let pre := identityPreimageBlock m 0 0
    let himage := matches_identityImageTable m 0
    let hpre := matches_identityPreimageTable m 0 0
    let t := quantitativeMixingSteps N_ε B_c K
    let W := GrandSingletonTableEndpoint.wordFromTables imageT image preT pre e himage hpre
    let Wt := GrandSingletonTableEndpoint.repeatedWordFromTables imageT image preT pre e himage hpre t
    let prog := GrandSingletonTableEndpoint.repeatedProgramFromTables imageT image preT pre e himage hpre t
    let chan := GrandSingletonTableEndpoint.repeatedChannelFromTables imageT image preT pre e himage hpre t
    (GrandDAGScan.blockTable (J := 0) imageT preT).nodes = 3 * m + 6 ∧
      descriptorBitBound imageT ≤ tableBlockBitBill (m + 0) 0 m ∧
      descriptorBitBound preT ≤ tableBlockBitBill (m + 0 + 0) 1 (m + 1) ∧
      finiteWordLegal L Wt = true ∧
      QueryCount (finiteCodeCircuit L Wt) = 0 ∧
      GateCount (finiteCodeCircuit L Wt) = t * W.length ∧
      Wt.length ≤ (N_ε * (B_c + 2 * K)) * (95 * m + 210) ∧
      (∀ (ρ : Operator n), IsDensityOperator ρ →
        ∀ (c γ : ℝ), 0 ≤ c → c ≤ (2 : ℝ) ^ B_c → 0 ≤ γ → γ ≤ 1 →
          (1 : ℝ) ≤ (N_ε : ℝ) * γ →
          (∀ x : Fin n, 1 ≤ c * π.prob x) →
          (∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ) →
          let Y := chan.map (GrandSingletonWord.embed image pre e bg ρ)
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤
            (1 / 2 : ℝ) ^ K ∧
          observedWellFormed prog ∧
          (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
            tr.queries = 0 ∧
            tr.gates = t * W.length ∧
            tr.gates ≤ (N_ε * (B_c + 2 * K)) * (95 * m + 210) ∧
            tr.measurements = 0)) := by
  let imageT := identityImageTable m 0
  let image := identityImageBlock m 0
  let preT := identityPreimageTable m 0 0
  let pre := identityPreimageBlock m 0 0
  let himage := matches_identityImageTable m 0
  let hpre := matches_identityPreimageTable m 0 0
  let t := quantitativeMixingSteps N_ε B_c K
  have hQ := g2_height_zero_quantitative_schedule_synthesis
    imageT image preT pre e himage hpre G P hMatch π bg N_ε B_c K
  obtain ⟨_, ⟨_, hdesc_img, hdesc_pre, _⟩, ⟨hleg, hq, hg_eq, hWt_le, _⟩, hConv⟩ := hQ
  have hi : imageT.nodes = 0 := rfl
  have hp : preT.nodes = 1 := rfl
  have hstep_bound : 30 * (imageT.nodes + 2 * preT.nodes + 3 * m + 5) + 5 * m = 95 * m + 210 := by
    rw [hi, hp]
    omega
  have hWt_concrete :
      (GrandSingletonTableEndpoint.repeatedWordFromTables imageT image preT pre e himage hpre t).length ≤
        (N_ε * (B_c + 2 * K)) * (95 * m + 210) := by
    have h1 := hWt_le
    rw [hstep_bound] at h1
    exact h1
  refine ⟨identity_singleton_scanner_nodes m, hdesc_img, hdesc_pre,
    hleg, hq, hg_eq, hWt_concrete, ?_⟩
  intro ρ hρ c γ hc0 hcB hγ0 hγ1 hN hmass hstep1
  obtain ⟨_, hY_dens, _, hY_err, hprog_wf, htraces⟩ :=
    hConv ρ hρ c γ hc0 hcB hγ0 hγ1 hN hmass hstep1
  refine ⟨hY_dens, hY_err, hprog_wf, ?_⟩
  intro ψ tr htr
  obtain ⟨htr_q, htr_g_eq, htr_g_le, htr_m⟩ := htraces ψ tr htr
  rw [hstep_bound] at htr_g_le
  exact ⟨htr_q, htr_g_eq, htr_g_le, htr_m⟩

/-! ## Regime II: Positive-Height (`H > 0`) Quantitative Step-Schedule & Paid TM0 Synthesis -/

/-- Flagship Regime II (`H > 0`) quantitative schedule synthesis:
plugs `j := quantitativeMixingSteps N_ε B_c (K + 1) = N_ε * (B_c + 2 * (K + 1))` and target
binary accuracy `ε := (1 / 2 : ℝ) ^ K` directly into `g2_positive_height_registered_scan_synthesis`,
automatically deriving `1 ≤ j`, `SourcePair.survival S j x y ≤ (1 - γ) ^ j`, and
`c * (1 - γ) ^ j ≤ ((1 / 2 : ℝ) ^ K) ^ 2 / 4` from `0 ≤ γ ≤ 1`, `(1 : ℝ) ≤ (N_ε : ℝ) * γ`,
and `0 ≤ c ≤ (2 : ℝ) ^ B_c`. -/
theorem g2_positive_height_quantitative_schedule_synthesis :
    ∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1)))
      (C_raw : ℕ),
      0 < C_init ∧ 0 < C_raw ∧
      ∀ {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : WeightedGrandSlots G (2 ^ J))
        (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
        (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
        (_hMatch : MatchesLookup G P.lookup image pre)
        (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
        (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
        (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1)
        (himage : General.Matches (WireEnum.fin m) imageT image)
        (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
        (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
        (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio)
        (_hp : ∀ r : Fin κ,
          0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).probability r).2)
        (_hd : ∀ x a : Fin n,
          0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).ratio x a).2)
        (C ep er : ℝ) (_hC0 : 0 ≤ C) (_hep : 0 ≤ ep) (_her : 0 ≤ er)
        (_hC : ∀ x a : Fin n, π.prob x / π.prob a ≤ C)
        (_hpe : ∀ r : Fin κ,
          |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).probabilityValue r -
            G.probability r| ≤ ep)
        (_hre : ∀ x a : Fin n,
          |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).ratioValue x a -
            π.prob x / π.prob a| ≤ er)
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
        -- (1) Quantitative step schedule properties and TableBlock.toData lowering
        (j = N_ε * (B_c + 2 * (K + 1)) ∧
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
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_raw, hC_init, hC_raw, hPos⟩ :=
    g2_positive_height_registered_scan_synthesis
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_raw, hC_init, hC_raw, ?_⟩
  intro m B R J p n κ S G π P imageT image preT pre hMatch probT prob ratioT ratio
    k hB hcap himage hpre hprob hratio hp hd C ep er hC0 hep her hC hpe hre
    b hb hb2 N_ε B_c K γ c hγ0 hγ1 hN hc0 hcB hmass hstep1 hrot hepb herb hround ρ hρ
  let j := quantitativeMixingSteps N_ε B_c (K + 1)
  let ε := (1 / 2 : ℝ) ^ K
  have hj : 1 ≤ j := one_le_quantitativeMixingSteps_succ hγ0 hN B_c K
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hsurv : ∀ x y : Fin n, SourcePair.survival S j x y ≤ (1 - γ) ^ j :=
    survival_le_pow_uniform_of_step_one_le S (sub_nonneg.mpr hγ1) hstep1 j
  have hmix : c * (1 - γ) ^ j ≤ ε ^ 2 / 4 :=
    prefactor_mul_pow_quantitativeMixingSteps_succ_le_quarter_sq hγ0 hγ1 hN hc0 hcB K
  have hsqrt : Real.sqrt (c * (1 - γ) ^ j) ≤ (1 / 2 : ℝ) ^ (K + 1) :=
    sqrt_mul_pow_quantitativeMixingSteps_le hγ0 hγ1 hN hc0 hcB (K + 1)
  have hP := hPos G π P imageT image preT pre hMatch probT prob ratioT ratio
    k hB hcap himage hpre hprob hratio hp hd C ep er hC0 hep her hC hpe hre
    b hb hb2 j hj ε hε_pos hε_le hrot hepb herb hround ρ hρ c ((1 - γ) ^ j) hc0 hmass hsurv hmix
  obtain ⟨⟨hW', hprog, hch, hstate⟩, hHost, hInit, hTranscript, hConv⟩ := hP
  exact ⟨⟨rfl, hj, hsqrt, hW', hprog, hch, hstate⟩, hHost, hInit, hTranscript, hConv⟩

/-! ## Regime III: Full-Space Rational Bank & Quantitative Step-Complexity Synthesis -/

/-- Flagship Regime III full-bank & quantitative mixing synthesis:
unites `allStatesCompiledBank_endpoint` across all `n` outer states (`List.finRange n`)
with `density_trace_distance_at_quantitativeMixingSteps` and
`physical_channel_total_precision_at_quantitativeMixingSteps` for the `ε`-coalescing
perturbation `S_ε = convexSource S₀ (coalescingSource π.prob π.positive π.normalized) hker ε hε0 hε1`. -/
theorem g2_full_rational_bank_and_quantitative_mixing_synthesis
    {R_ref : Type*} [Fintype R_ref] [DecidableEq R_ref]
    {n : ℕ} (S₀ : CouplingSource (Fin n)) (π : StationaryLaw S₀)
    (hCP₀ : CompletelyPositive (weightedMap S₀ π))
    (hker : S₀.kernel = (coalescingSource π.prob π.positive π.normalized).kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S₀.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S₀.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits n T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn : n ≤ 2 ^ s)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
    (N_ε B_c K : ℕ) (hN : (1 : ℝ) ≤ (N_ε : ℝ) * ε)
    (c : ℝ) (hc0 : 0 ≤ c) (hcB : c ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ c * π.prob x) :
    let r := T.registerBits
    let w := allStatesBankWord s r q checked
    let U := allStatesBankIdealMatrix s r q checked
    let S₁ := coalescingSource π.prob π.positive π.normalized
    let S_ε := convexSource S₀ S₁ hker ε hε0 hε1
    let π_ε := π.toConvex hker ε hε0 hε1
    let t_K := quantitativeMixingSteps N_ε B_c K
    let t_K1 := quantitativeMixingSteps N_ε B_c (K + 1)
    -- (1) Full-space compiled bank guarantees across List.finRange n
    (finiteWordLegal (sharedWidth s r q) w = true ∧
      finiteCodeWordMatrix (sharedWidth s r q) w ∈
        Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
      GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
        n * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q) ∧
      ‖((finiteCodeWordMatrix (sharedWidth s r q) w - U) * sharedFreshColumns s r q) ⊗ₖ
          (1 : Matrix R_ref R_ref ℂ)‖ ≤ 1 / (2 : ℝ) ^ (k + 2) ∧
      (∀ (o : Fin (2 ^ s)) (j₀ : Fin (2 ^ r)),
        ApplyGate U (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
          if ho : o.val < n then
            ∑ j : Fin (2 ^ r),
              ((emittedProduct (checked ⟨o.val, ho⟩).block.directions
                (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j j₀ : ℝ) : ℂ) •
                Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j.val)
          else
            Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) ∧
      (∀ (o₁ o₂ : Fin (2 ^ s)), o₁ ≠ o₂ → ∀ (ψ₁ ψ₂ : Fin (2 ^ r) → ℂ),
        Qatlib.Foundations.PureStateMath.Inner
          (ApplyGate U (sharedSectorSystemState s r q o₁.val ψ₁))
          (ApplyGate U (sharedSectorSystemState s r q o₂.val ψ₂)) = 0 ∧
        Qatlib.Foundations.PureStateMath.Inner
          (ApplyGate (finiteCodeWordMatrix (sharedWidth s r q) w)
            (sharedSectorSystemState s r q o₁.val ψ₁))
          (ApplyGate (finiteCodeWordMatrix (sharedWidth s r q) w)
            (sharedSectorSystemState s r q o₂.val ψ₂)) = 0) ∧
      (∀ (x y a b : Fin n), 0 < P a x → 0 < P b y →
        ∀ (aD bD : Fin (2 ^ r)), aD.val = a.val → bD.val = b.val →
          |(∑ j : Fin (2 ^ r),
              emittedProduct (checked x).block.directions
                (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j aD *
                emittedProduct (checked y).block.directions
                  (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j bD) -
            S₀.coupling a b x y / (Real.sqrt (S₀.kernel a x) * Real.sqrt (S₀.kernel b y))| ≤
            1 / (2 : ℝ) ^ (k + 2))) ∧
    -- (2) Complete positivity, quantitative 2^(-K) / 2^(-(K+1)) mixing, and hybrid physical total precision
    (CompletelyPositive (weightedMap S_ε π_ε) ∧
      (∀ x y : Fin n, x ≠ y → SourcePair.survival S_ε 1 x y ≤ 1 - ε) ∧
      (∀ ρ : Operator n, IsDensityOperator ρ →
        Matrix.traceNorm (((weightedLift S_ε π_ε)^[t_K]) ρ - sourceTarget π_ε) / 2 ≤
          (1 / 2 : ℝ) ^ K ∧
        Matrix.traceNorm (((weightedLift S_ε π_ε)^[t_K1]) ρ - sourceTarget π_ε) / 2 ≤
          (1 / 2 : ℝ) ^ (K + 1)) ∧
      (∀ {D : ℕ} (Enc : Operator n →ₗ[ℂ] Operator D),
        (∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B) →
        ∀ (ρ : Operator n), IsDensityOperator ρ →
        ∀ (Φ_phys : Operator D) (δ_step : ℝ),
          Matrix.traceNorm (Φ_phys - Enc (((weightedLift S_ε π_ε)^[t_K1]) ρ)) / 2 ≤
            (t_K1 : ℝ) * δ_step →
          (t_K1 : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) →
          Matrix.traceNorm (Φ_phys - Enc (sourceTarget π_ε)) / 2 ≤ (1 / 2 : ℝ) ^ K)) := by
  let S₁ := coalescingSource π.prob π.positive π.normalized
  let S_ε := convexSource S₀ S₁ hker ε hε0 hε1
  let π_ε := π.toConvex hker ε hε0 hε1
  have hFull := allStatesCompiledBank_endpoint (R := R_ref)
    S₀ C P hC hP k T hT s q hq hs hn checked hchk
  have hCP₁ : CompletelyPositive (weightedMap S₁ (π.toRight hker)) :=
    coalescingSource_completelyPositive π.prob π.positive π.normalized (π.toRight hker)
  have hCP_ε : CompletelyPositive (weightedMap S_ε π_ε) :=
    completelyPositive_convexSource S₀ S₁ hker ε hε0 hε1 π hCP₀ hCP₁
  have hstep1 : ∀ x y : Fin n, x ≠ y → SourcePair.survival S_ε 1 x y ≤ 1 - ε :=
    fun x y hxy =>
      survival_one_le_one_sub_of_coalescence_lower_bound S_ε
        (fun x' y' _ =>
          convexSource_coalescingSource_coalescence_lower_bound
            S₀ π.prob π.positive π.normalized hker ε hε0 hε1 x' y')
        x y hxy
  refine ⟨hFull, ⟨hCP_ε, hstep1, ?_, ?_⟩⟩
  · intro ρ hρ
    exact density_trace_distance_at_quantitativeMixingSteps
      S_ε π_ε hCP_ε hε0 hε1 hstep1 hN hc0 hcB hmass K ρ hρ.1 hρ.2
  · intro D Enc hEnc ρ hρ Φ_phys δ_step hphys hδ
    exact physical_channel_total_precision_at_quantitativeMixingSteps
      S_ε π_ε hCP_ε Enc hEnc hε0 hε1 hstep1 hN hc0 hcB hmass K ρ hρ.1 hρ.2
      Φ_phys hphys hδ

end QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeSchedule

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
export QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeSchedule
  (one_le_quantitativeMixingSteps_succ
   prefactor_mul_pow_quantitativeMixingSteps_succ_le_quarter_sq
   g2_height_zero_quantitative_schedule_synthesis
   g2_height_zero_concrete_identity_quantitative_schedule
   g2_positive_height_quantitative_schedule_synthesis
   g2_full_rational_bank_and_quantitative_mixing_synthesis)
end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
export QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeSchedule
  (one_le_quantitativeMixingSteps_succ
   prefactor_mul_pow_quantitativeMixingSteps_succ_le_quarter_sq
   g2_height_zero_quantitative_schedule_synthesis
   g2_height_zero_concrete_identity_quantitative_schedule
   g2_positive_height_quantitative_schedule_synthesis
   g2_full_rational_bank_and_quantitative_mixing_synthesis)
end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization
export QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeSchedule
  (one_le_quantitativeMixingSteps_succ
   prefactor_mul_pow_quantitativeMixingSteps_succ_le_quarter_sq
   g2_height_zero_quantitative_schedule_synthesis
   g2_height_zero_concrete_identity_quantitative_schedule
   g2_positive_height_quantitative_schedule_synthesis
   g2_full_rational_bank_and_quantitative_mixing_synthesis)
end QuantumAlgorithmResearch.CouplingCPCharacterization
