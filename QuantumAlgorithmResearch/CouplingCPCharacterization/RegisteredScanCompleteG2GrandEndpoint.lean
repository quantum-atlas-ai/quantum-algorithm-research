import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGUniversalRegisteredScanEndpoint
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGUniversalHostAndTableSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUniversalMasterSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCardinalityPolynomialSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPrecisionToComplexityEndpoint
import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalTrajectoryPrecisionSynthesis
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
# Complete G2 Grand Endpoint: Cardinality-Polynomial Complexity & Multi-Step Doeblin Precision Across All Three Regimes

This module provides the top-level Wave 11 Track 11C synthesis uniting:
1. Universal Shannon-expansion `ofBlock`-free lookup-table synthesis
   (`GrandDAGLookupTableSynthesis`, `GrandDAGUniversalRegisteredScanEndpoint`,
   `GrandDAGUniversalHostAndTableSynthesis`, `RegisteredScanUniversalMasterSynthesis`),
2. Explicit `natBits`-free cardinality-polynomial node, descriptor, host-scale, rolling-table,
   and 12-component total execution complexity envelopes
   (`GrandDAGCardinalityPolynomialSynthesis`: `stateCard`, `seedCard`, `slotCard`,
   `synthImageNodePoly`, `synthPreimageNodePoly`, `synthProbNodePoly`, `synthRatioNodePoly`,
   `cardinalityDescriptorBillPoly`, `cardinalityHostScalePoly`,
   `cardinalityExecutionPolyEnvelope`, `synth_primitiveExecutionEnvelope_le_cardinalityPoly`),
3. Quantitative multi-step Doeblin precision-to-complexity endpoints for height-zero (`H = 0`)
   and positive-height (`H > 0`) registered scans
   (`RegisteredScanPrecisionToComplexityEndpoint`: `positiveHeightMixingSchedule`,
   `precisionToComplexityEnvelope`, `registered_scan_precision_to_complexity_endpoint`,
   `height_zero_precision_to_complexity_endpoint`), and
4. Logarithmic compilation-precision scheduling and multi-step physical trajectory convergence
   for the shared rational multi-state unitary bank
   (`SharedRationalTrajectoryPrecisionSynthesis`: `multiStepTrajectoryCompilationPrecision`,
   `sharedRationalMultiStepTrajectoryPrecision_synthesis`)

into three flagship theorems with **zero external `TableBlock`, `General.Matches`, or
`MatchesLookup` hypotheses**:
- `g2_complete_height_zero_cardinality_and_precision_endpoint` (Regime I: `H = 0`),
- `g2_complete_positive_height_cardinality_and_precision_endpoint` (Regime II: `H > 0`), and
- `g2_complete_three_regime_precision_and_cardinality_synthesis` (Regimes I + II + III).
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteG2

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Turing


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingCost
open Matrix GrandDAGScan FixedAngle GrandObserved
open RegisteredScanMass RegisteredScanCleanupLayout
open RegisteredScanController RegisteredScanFiniteSourcePlan
open RegisteredScanExternalEventStep RegisteredScanExternalTranscript
open RegisteredScan RegisteredScanPrimitiveTableBudget
open RegisteredScanTranscriptSemantics RegisteredScanTranscriptCompletion
open GrandDAGTableHostBill GrandDAGLookupTableSynthesis
open GrandDAGTotalHostComplexity GrandSingletonTableEndpoint
open GrandDAGUniversalHostAndTableSynthesis
open GrandDAGCardinalityPolynomialSynthesis
open RegisteredScanPrecisionToComplexity
open RegisteredScanUnifiedG2 RegisteredScanQuantitativeSchedule
open RegisteredScanUniversalMasterSynthesis DyadicPattern
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Regime I (`H = 0`) Cardinality-Polynomial & Multi-Step Doeblin Precision Endpoint -/

/-- Explicit `stateCard`-factored gate polynomial for a single height-zero (`H = 0`) singleton
registered-scan step on an `m`-bit state register:
`30 * (stateCard m * (9 * m + 12) + 3 * m + 5) + 5 * m`. -/
def cardinalitySingletonGatePoly (m : ℕ) : ℕ :=
  30 * (stateCard m * (9 * m + 12) + 3 * m + 5) + 5 * m

/-- `universalSingletonGateBound m` is definitionally equal to `cardinalitySingletonGatePoly m`. -/
theorem universalSingletonGateBound_eq_cardinalityPoly (m : ℕ) :
    universalSingletonGateBound m = cardinalitySingletonGatePoly m :=
  rfl

/-- Flagship Regime I (`H = 0`, `R = 0, J = 0, κ = 1`) cardinality-polynomial and multi-step
Doeblin precision endpoint:
for any `G : GrandRepresentation S 1` and `P : WeightedGrandSlots G 1` with `n ≤ 2 ^ m`,
any `π : StationaryLaw S`, and any `r_step`-step Doeblin contraction parameters
`(r_step, γ, N_ε, c, B_c, K)` with `1 ≤ r_step`, instantiating the universally synthesized
`ofBlock`-free `H = 0` tables `(synthImageTable G m 0, synthPreimageTable m 0 0 P.lookup)` at
`t := multiStepQuantitativeMixingSteps r_step N_ε B_c K` simultaneously certifies:
1. Schedule & `TableBlock.toData` source lowering identities (`W`, `prog1`, `Wt`, `prog`, `chan.map`),
2. Factored cardinality-polynomial node bounds (`imageT.nodes ≤ synthImageNodePoly m 0`,
   `preT.nodes ≤ synthPreimageNodePoly m 0 0`) and host descriptor bit-bill bounds in terms of
   `synthImageNodePoly m 0`, `synthPreimageNodePoly m 0 0`, and `cardinalityScannerNodePoly m 0 0`,
3. Pure unitary gate-word resources with `W.length ≤ cardinalitySingletonGatePoly m` and
   `Wt.length ≤ t * cardinalitySingletonGatePoly m`, inverse-permutation basis action, and
   `t`-step finite-reference channel intertwining,
4. Multi-step `(1 / 2 : ℝ) ^ K` quantum density convergence with zero queries, zero measurements,
   and `tr.gates ≤ t * cardinalitySingletonGatePoly m`, with **zero** external `TableBlock`,
   `General.Matches`, or `MatchesLookup` hypotheses. -/
theorem g2_complete_height_zero_cardinality_and_precision_endpoint
    {n m L : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hN : n ≤ 2 ^ m)
    (e : GrandDAGWord.Wires m 0 0 (synthPreimageBlock m 0 0 P.lookup).nodes
      (GrandDAGScan.block (synthImageBlock G m 0) (synthPreimageBlock m 0 0 P.lookup)).nodes ↪ Fin L)
    (π : StationaryLaw S) (bg : Reg L)
    (r_step N_ε B_c K : ℕ) (hr_step : 1 ≤ r_step)
    (γ c : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hN_ε : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
    (hc0 : 0 ≤ c) (hcB : c ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ c * π.prob x)
    (hstep_r : ∀ x y : Fin n, x ≠ y → SourcePair.survival S r_step x y ≤ 1 - γ)
    (ρ : Operator n) (hρ : IsDensityOperator ρ) :
    let t := multiStepQuantitativeMixingSteps r_step N_ε B_c K
    let q := quantitativeMixingSteps N_ε B_c K
    let imageT := synthImageTable G m 0
    let image := synthImageBlock G m 0
    let preT := synthPreimageTable m 0 0 P.lookup
    let pre := synthPreimageBlock m 0 0 P.lookup
    let himage := matches_synthImageTable G m 0
    let hpre := matches_synthPreimageTable m 0 0 P.lookup
    let W := GrandSingletonTableEndpoint.wordFromTables imageT image preT pre e himage hpre
    let Wt := GrandSingletonTableEndpoint.repeatedWordFromTables imageT image preT pre e himage hpre t
    let prog1 := GrandSingletonTableEndpoint.stepProgramFromTables imageT image preT pre e himage hpre
    let prog := GrandSingletonTableEndpoint.repeatedProgramFromTables imageT image preT pre e himage hpre t
    let chan := GrandSingletonTableEndpoint.repeatedChannelFromTables imageT image preT pre e himage hpre t
    let Y := chan.map (GrandSingletonWord.embed image pre e bg ρ)
    -- (1) Schedule & TableBlock.toData lowering identities
    (t = N_ε * (B_c + 2 * K) * r_step ∧
      Real.sqrt (c * (1 - γ) ^ q) ≤ (1 / 2 : ℝ) ^ K ∧
      W = GrandSingletonWord.word image pre e ∧
      prog1 = GrandSingletonWord.stepProgram image pre e ∧
      Wt = GrandSingletonWord.repeatedWord image pre e t ∧
      prog = GrandSingletonWord.repeatedProgram image pre e t ∧
      chan.map = (GrandSingletonWord.repeatedChannel image pre e t).map) ∧
    -- (2) Cardinality-polynomial node bounds & host descriptor bit-bill bounds
    (imageT.nodes ≤ synthImageNodePoly m 0 ∧
      preT.nodes ≤ synthPreimageNodePoly m 0 0 ∧
      (GrandDAGScan.blockTable (J := 0) imageT preT).nodes =
        imageT.nodes + preT.nodes + 3 * m + 5 ∧
      descriptorBitBound imageT ≤ tableBlockBitBill (m + 0) (synthImageNodePoly m 0) m ∧
      descriptorBitBound preT ≤ tableBlockBitBill (m + 0 + 0) (synthPreimageNodePoly m 0 0) (m + 1) ∧
      descriptorBitBound (GrandDAGScan.copyTable preT) ≤
        tableBlockBitBill (m + 0 + 0) (synthPreimageNodePoly m 0 0) m ∧
      descriptorBitBound (GrandDAGScan.blockTable (J := 0) imageT preT) ≤
        tableBlockBitBill (m + 0) (cardinalityScannerNodePoly m 0 0) (m + 0) ∧
      Data.descriptorBitBound (copyTableData image preT pre e hpre) ≤
        dataBitBill (m + 0 + 0) (synthPreimageNodePoly m 0 0) m L ∧
      Data.descriptorBitBound (clearTableData imageT image preT pre e himage hpre) ≤
        dataBitBill (m + 0) (cardinalityScannerNodePoly m 0 0) (m + 0) L) ∧
    -- (3) Pure unitary gate-word resources with cardinalitySingletonGatePoly, basis action & intertwining
    (finiteWordLegal L Wt = true ∧
      QueryCount (finiteCodeCircuit L Wt) = 0 ∧
      GateCount (finiteCodeCircuit L Wt) = t * W.length ∧
      W.length ≤ cardinalitySingletonGatePoly m ∧
      Wt.length ≤ t * cardinalitySingletonGatePoly m ∧
      (∀ a : Fin n,
        ApplyGate (finiteCodeWordMatrix L W)
          (Qatlib.Foundations.PureStateMath.Ket (GrandSingletonWord.inputBasis image pre e bg a)) =
          Qatlib.Foundations.PureStateMath.Ket (GrandSingletonWord.inputBasis image pre e bg
            ((GrandSingletonSource.imageEquiv G P).symm a))) ∧
      (∀ (q_ref : ℕ) (X : Matrix (Fin n × Fin q_ref) (Fin n × Fin q_ref) ℂ),
        tensorLeft (labelQuantumMap prog)
          (GrandSingletonWord.embedReference image pre e bg X) =
          GrandSingletonWord.embedReference image pre e bg
            (((fun Y => tensorLeft (weightedMap S π) Y)^[t]) X))) ∧
    -- (4) Multi-step 2^(-K) density convergence and path trace bounds
    (IsDensityOperator Y ∧
      Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤
        Real.sqrt (c * (1 - γ) ^ q) ∧
      Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤
        (1 / 2 : ℝ) ^ K ∧
      observedWellFormed prog ∧
      (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
        tr.queries = 0 ∧
        tr.gates = t * W.length ∧
        tr.gates ≤ t * cardinalitySingletonGatePoly m ∧
        tr.measurements = 0)) := by
  dsimp only
  have hH0 := height_zero_precision_to_complexity_endpoint
    G P hN e π bg r_step N_ε B_c K hr_step γ c hγ0 hγ1 hN_ε hc0 hcB hmass hstep_r ρ hρ
  dsimp only at hH0
  obtain ⟨hLower, ⟨_, _, hbnodes, hb1, hb2, hb3, hb4, hd1, hd2⟩,
    ⟨hlegal, hqc, hgc, hWt_len, hbasis, href⟩,
    ⟨hY_dens, hY_err1, hY_err2, hwf, htraces⟩⟩ := hH0
  have himg_poly := synthImageTable_nodes_le_poly G m 0
  have hpre_poly := synthPreimageTable_nodes_le_poly m 0 0 P.lookup
  have hscan_poly := scannerTableNodeBound_le_cardinalityPoly
    (synthImageTable G m 0) (synthPreimageTable m 0 0 P.lookup) himg_poly hpre_poly
  have hW_len :
      (GrandSingletonTableEndpoint.wordFromTables
        (synthImageTable G m 0) (synthImageBlock G m 0)
        (synthPreimageTable m 0 0 P.lookup) (synthPreimageBlock m 0 0 P.lookup)
        e (matches_synthImageTable G m 0) (matches_synthPreimageTable m 0 0 P.lookup)).length ≤
        cardinalitySingletonGatePoly m :=
    universalSingletonWord_length_le G P e
  exact ⟨hLower,
    ⟨himg_poly, hpre_poly, hbnodes,
      hb1.trans (tableBlockBitBill_mono (Nat.le_refl _) himg_poly (Nat.le_refl _)),
      hb2.trans (tableBlockBitBill_mono (Nat.le_refl _) hpre_poly (Nat.le_refl _)),
      hb3.trans (tableBlockBitBill_mono (Nat.le_refl _) hpre_poly (Nat.le_refl _)),
      hb4.trans (tableBlockBitBill_mono (Nat.le_refl _) hscan_poly (Nat.le_refl _)),
      hd1.trans (dataBitBill_mono (Nat.le_refl _) hpre_poly (Nat.le_refl _) (Nat.le_refl _)),
      hd2.trans (dataBitBill_mono (Nat.le_refl _) hscan_poly (Nat.le_refl _) (Nat.le_refl _))⟩,
    ⟨hlegal, hqc, hgc, hW_len, hWt_len, hbasis, href⟩,
    ⟨hY_dens, hY_err1, hY_err2, hwf, htraces⟩⟩

/-! ## Part 2: Regime II (`H > 0`) Cardinality-Polynomial & Multi-Step Doeblin Precision Endpoint -/

/-- Flagship Regime II (`H > 0`, `R + J = p + 1`) cardinality-polynomial and multi-step Doeblin
precision endpoint:
there exist fixed universal raw `TM0.Machine`s `(M_init, ML, MG, MM)` and constants
`C_init, C_loop > 0` such that for **any** `G : GrandRepresentation S κ`, `π : StationaryLaw S`,
`P : WeightedGrandSlots G (2 ^ J)`, and `D : GrandNumericalFields n κ` with `n ≤ 2 ^ m`,
`κ ≤ 2 ^ R`, and `< 2 ^ B` entries, at `j := positiveHeightMixingSchedule r_step N_ε B_c K`,
`U_poly := cardinalityHostScalePoly m B R J k b j`, and
`env_poly := cardinalityExecutionPolyEnvelope m B R J C_init C_loop p k b j`, the universally
synthesized `ofBlock`-free tables simultaneously satisfy:
1. Multi-step schedule identity `j = N_ε * (B_c + 2 * (K + 1)) * r_step`, field recovery
   `GrandDAGCounts.fields = D`, factored node bounds (`synthImageNodePoly`, `synthPreimageNodePoly`,
   `synthProbNodePoly`, `synthRatioNodePoly`), and `TableBlock.toData` lowering (`W'`, `prog`, `ch.map`, `stateDenote`),
2. `natBits`-free cardinality-polynomial descriptor, host-scale, rolling-table construction
   (`20000 * U_poly ^ 4`, `51200200000 * U_poly ^ 8`, `12300000000000 * U_poly ^ 8`), width,
   gate, and driver-budget bounds,
3. Paid TM0 initial plan emission (`M_init`) to the first external event within `C_init * k₀ * B_emit ^ 12` steps,
4. Direct 12-component `(actualExecutionLedger ...).Le env_poly` domination, bounded raw TM0 runs
   (`M_init`, `ML`, `ExternalTranscriptRunsBounded MG MM C_loop env_poly.driverLoopBudgetBits`),
   `DenoteUnfolds`, `k₀ + totalSteps ≤ env_poly.transcriptControllerSteps`, and repeat-fuel conservation,
5. End-to-end `(1 / 2 : ℝ) ^ K` trace-distance density convergence and path trace bounds within `env_poly`,
   with **zero** external `TableBlock`, `General.Matches`, or `MatchesLookup` hypotheses. -/
theorem g2_complete_positive_height_cardinality_and_precision_endpoint :
    ∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop ∧
      ∀ {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S κ) (π : StationaryLaw S)
        (P : WeightedGrandSlots G (2 ^ J))
        (D : GrandNumericalFields n κ)
        (_hN : n ≤ 2 ^ m) (_hR : κ ≤ 2 ^ R)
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
        (r_step N_ε B_c K : ℕ) (_hr_step : 1 ≤ r_step)
        (γ c : ℝ) (_hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1)
        (_hN_ε : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
        (_hc0 : 0 ≤ c) (_hcB : c ≤ (2 : ℝ) ^ B_c)
        (_hmass : ∀ x : Fin n, 1 ≤ c * π.prob x)
        (_hstep_r : ∀ x y : Fin n, x ≠ y → SourcePair.survival S r_step x y ≤ 1 - γ)
        (_hrot :
          48 * (positiveHeightMixingSchedule r_step N_ε B_c K : ℝ) *
            ((p + 1 : ℕ) : ℝ) / ((1 / 2 : ℝ) ^ K) ≤ ((2 ^ b : ℕ) : ℝ))
        (_hepb :
          ep ≤
            (((1 / 2 : ℝ) ^ K) ^ 2 /
              (128 * ((κ * 2 ^ J : ℕ) : ℝ) *
                (positiveHeightMixingSchedule r_step N_ε B_c K : ℝ) ^ 2)) / (C + 1))
        (_herb :
          er ≤
            ((1 / 2 : ℝ) ^ K) ^ 2 /
              (128 * ((κ * 2 ^ J : ℕ) : ℝ) *
                (positiveHeightMixingSchedule r_step N_ε B_c K : ℝ) ^ 2))
        (_hround :
          1 / ((2 ^ k : ℕ) : ℝ) ≤
            ((1 / 2 : ℝ) ^ K) ^ 2 /
              (128 * ((κ * 2 ^ J : ℕ) : ℝ) *
                (positiveHeightMixingSchedule r_step N_ε B_c K : ℝ) ^ 2))
        (ρ : Operator n) (_hρ : IsDensityOperator ρ),
        let j := positiveHeightMixingSchedule r_step N_ε B_c K
        let q := quantitativeMixingSteps N_ε B_c (K + 1)
        let ε := (1 / 2 : ℝ) ^ K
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
        let U := precisionToHostScaleU m B R J G P.lookup D k b r_step N_ε B_c (K + 1)
        let U_poly := cardinalityHostScalePoly m B R J k b j
        let c_roll := fullSourceRollingCost imageT preT probT ratioT k b
        let env_poly := cardinalityExecutionPolyEnvelope m B R J C_init C_loop p k b j
        -- (1) Schedule, field recovery, factored node bounds & TableBlock.toData lowering
        (j = N_ε * (B_c + 2 * (K + 1)) * r_step ∧
          1 ≤ j ∧
          Real.sqrt (c * (1 - γ) ^ q) ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
          GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio = D ∧
          imageT.nodes ≤ synthImageNodePoly m R ∧
          preT.nodes ≤ synthPreimageNodePoly m R J ∧
          probT.nodes ≤ synthProbNodePoly R B ∧
          ratioT.nodes ≤ synthRatioNodePoly m B ∧
          W' = RegisteredScanPartialCleanup.word g image pre b hb hcap ∧
          prog = RegisteredScanReturned.repeatedProgram g image pre b hb hcap j ∧
          ch.map = (RegisteredScanReturned.repeatedChannel g image pre b hb hcap j).map ∧
          stateDenote W' ws V (initial j) = prog) ∧
        -- (2) Cardinality-polynomial descriptor, host scale, rolling cost, width, gate & budget bounds
        (primitiveDescriptorBill imageT preT probT ratioT ≤ env_poly.descriptorBits ∧
          primitiveDescriptorBill imageT preT probT ratioT ≤ U ∧
          U ≤ U_poly ∧
          slots p ≤ U_poly ∧
          c_roll.workSteps ≤ 20000 * U_poly ^ 4 ∧
          c_roll.bitTraffic ≤ 51200200000 * U_poly ^ 8 ∧
          c_roll.peakLiveBits ≤ 12300000000000 * U_poly ^ 8 ∧
          L ≤ env_poly.layoutWidth ∧
          W'.length ≤ env_poly.wordGates ∧
          B_loop ≤ env_poly.driverLoopBudgetBits ∧
          B_emit ≤ env_poly.initialEmitBudgetBits ∧
          B_loop ≤ B_emit) ∧
        -- (3) Paid TM0 initial plan emission to the first external event
        (∃ (k₀ : ℕ) (event₀ : Event L) (next₀ : State L),
          RegisteredScanDriverLoopTrace.FirstEvent W' ws V [.repeat j] k₀ event₀ next₀ ∧
          1 ≤ k₀ ∧
          k₀ ≤ stateBudget W' ws V (initial j) ∧
          event₀ ≠ .silent ∧
          Execution W' ws V k₀ (initial j) next₀ ∧
          stateRepeatFuel next₀ ≤ j ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V event₀ next₀)
            (C_init * k₀ * B_emit ^ 12)
            (C_init * k₀ * B_emit ^ 12)) ∧
        -- (4) Direct 12-component cardinality-polynomial ledger domination, bounded TM0 runs & DenoteUnfolds
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr,
          RegisteredScanDriverLoopTrace.FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
          ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
          tr ∈ observedTraces 1 prog ψ →
          (actualExecutionLedger κ imageT image preT pre probT prob ratioT ratio
            k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr).Le env_poly ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            env_poly.initialEmitTM0Steps env_poly.initialEmitTM0Steps ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * env_poly.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * env_poly.driverLoopBudgetBits ^ 3) ∧
          ExternalTranscriptRunsBounded MG MM C_loop env_poly.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          RegisteredScanControllerStorage.Shape W' ws V j stFinal ∧
          eventStateDenote W' ws V ev₀ st₀ = prog ∧
          DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal) ∧
          k₀ + totalSteps + stateBudget W' ws V stFinal ≤ stateBudget W' ws V (initial j) ∧
          k₀ + totalSteps ≤ env_poly.transcriptControllerSteps ∧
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
            tr.gates ≤ env_poly.quantumGates ∧
            tr.measurements ≤ env_poly.quantumMeasurements) ∧
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, hPos⟩ :=
    registered_scan_precision_to_complexity_endpoint
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, ?_⟩
  intro m B R J p n κ S G π P D hN hR hprob_lt hratio_lt
    k hB hcap hp hd C ep er hC0 hep her hC hpe hre
    b hb hb2 r_step N_ε B_c K hr_step γ c hγ0 hγ1 hN_ε hc0 hcB hmass hstep_r
    hrot hepb herb hround ρ hρ
  dsimp only
  let j := positiveHeightMixingSchedule r_step N_ε B_c K
  have hInst := hPos G π P D hN hR hprob_lt hratio_lt
    k hB hcap hp hd C ep er hC0 hep her hC hpe hre
    b hb hb2 r_step N_ε B_c K hr_step γ c hγ0 hγ1 hN_ε hc0 hcB hmass hstep_r
    hrot hepb herb hround ρ hρ
  dsimp only at hInst
  obtain ⟨⟨hj_eq, hj_pos, hsqrt, hW', hprog, hch, hstate⟩,
    ⟨hD_env, hD_U, hU_env, hslots_U, hL_env, hW_env, hBloop_env, hBemit_env, hBloop_emit⟩,
    hInit, hTrans, ⟨hwf, htraces, hY_dens, hY_err⟩⟩ := hInst
  have hfields := fields_synthProb_synthRatio (m := m) (B := B) (R := R) D hN hR hprob_lt hratio_lt
  have himg_poly := synthImageTable_nodes_le_poly G m R
  have hpre_poly := synthPreimageTable_nodes_le_poly m R J P.lookup
  have hprob_poly := synthProbTable_nodes_le_poly D R B
  have hratio_poly := synthRatioTable_nodes_le_poly D m B
  have hroll := synth_rollingCost_le_cardinalityPoly (m := m) (B := B) (R := R)
    G P.lookup D k b j
  have hEnv_le := synth_primitiveExecutionEnvelope_le_cardinalityPoly (m := m) (B := B) (R := R)
    G P.lookup D C_init C_loop p k b j
  have hU_poly : precisionToHostScaleU m B R J G P.lookup D k b r_step N_ε B_c (K + 1) ≤
      cardinalityHostScalePoly m B R J k b j :=
    hU_env.trans hEnv_le.2.1
  refine ⟨⟨hj_eq, hj_pos, hsqrt, hfields, himg_poly, hpre_poly, hprob_poly, hratio_poly,
      hW', hprog, hch, hstate⟩,
    ⟨hD_env.trans hEnv_le.1, hD_U, hU_poly, hslots_U.trans hU_poly,
      hroll.1, hroll.2.1, hroll.2.2,
      hL_env.trans hEnv_le.2.2.1,
      hW_env.trans hEnv_le.2.2.2.1,
      hBloop_env.trans hEnv_le.2.2.2.2.2.1,
      hBemit_env.trans hEnv_le.2.2.2.2.1,
      hBloop_emit⟩,
    hInit, ?_, ⟨hwf, ?_, hY_dens, hY_err⟩⟩
  · intro k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace
    obtain ⟨hLe_prim, hRunInit, hRunML, hTrBounded, hShape, hev₀, hunfold,
      hstateBud, hsteps_le, hexecRep⟩ :=
      hTrans k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace
    have hLe_poly := TotalExecutionLedger.Le.trans hLe_prim hEnv_le
    have hInitSteps_le := hEnv_le.2.2.2.2.2.2.1
    have hLoopBits_le := hEnv_le.2.2.2.2.2.1
    have hMLSteps_le :
        C_loop * k₀ *
          (precisionToComplexityEnvelope m B R J G P.lookup D C_init C_loop p k b r_step N_ε B_c (K + 1)).driverLoopBudgetBits ^ 3 ≤
        C_loop * k₀ * (cardinalityExecutionPolyEnvelope m B R J C_init C_loop p k b j).driverLoopBudgetBits ^ 3 :=
      Nat.mul_le_mul_left (C_loop * k₀) (Nat.pow_le_pow_left hLoopBits_le 3)
    exact ⟨hLe_poly,
      runs_mono hRunInit hInitSteps_le hInitSteps_le,
      runs_mono hRunML hMLSteps_le hMLSteps_le,
      GrandDAGUniversalHostAndTableSynthesis.ExternalTranscriptRunsBounded.mono hTrBounded hLoopBits_le,
      hShape, hev₀, hunfold, hstateBud,
      hsteps_le.trans hEnv_le.2.2.2.2.2.2.2.1,
      hexecRep⟩
  · intro ψ tr htrace
    obtain ⟨hq_tr, hg_tr, hm_tr⟩ := htraces ψ tr htrace
    exact ⟨hq_tr,
      hg_tr.trans hEnv_le.2.2.2.2.2.2.2.2.2.2.1,
      hm_tr.trans hEnv_le.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ## Part 3: Three-Regime Grand G2 Synthesis (`g2_complete_three_regime_precision_and_cardinality_synthesis`) -/

/-- Top-level three-regime G2 grand synthesis theorem uniting:
- **Regime I (`H = 0`)**: `g2_complete_height_zero_cardinality_and_precision_endpoint`
  (`W.length ≤ cardinalitySingletonGatePoly m`, `Wt.length ≤ t * cardinalitySingletonGatePoly m`,
  factored node bounds `synthImageNodePoly m 0`, `synthPreimageNodePoly m 0 0`, and
  `(1 / 2 : ℝ) ^ K` multi-step Doeblin density convergence),
- **Regime II (`H > 0`)**: `g2_complete_positive_height_cardinality_and_precision_endpoint`
  (universal raw `TM0.Machine`s `(M_init, ML, MG, MM)`, 12-component `(actualExecutionLedger ...).Le env_poly`
  cardinality-polynomial domination, bounded raw TM0 transcript execution, rolling-table construction
  dominance `20000 * U_poly ^ 4`, `51200200000 * U_poly ^ 8`, `12300000000000 * U_poly ^ 8`, and
  `(1 / 2 : ℝ) ^ K` multi-step Doeblin density convergence), and
- **Regime III (Shared Rational Bank Trajectory)**: `sharedRationalMultiStepTrajectoryPrecision_synthesis`
  under `multiStepTrajectoryCompilationPrecision r_step N_ε B_c B_M K ≤ k` (`QueryCount = 0`,
  explicit gate bill, cumulative compilation + ideal mixing two-part error budget, and
  `t`-step physical trajectory half-trace distance `≤ (1 / 2 : ℝ) ^ K`). -/
theorem g2_complete_three_regime_precision_and_cardinality_synthesis :
    -- Regime I (H = 0): cardinality-polynomial & multi-step Doeblin singleton synthesis
    (∀ {n m L : ℕ} {S : CouplingSource (Fin n)}
      (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1) (_hN : n ≤ 2 ^ m)
      (e : GrandDAGWord.Wires m 0 0 (synthPreimageBlock m 0 0 P.lookup).nodes
        (GrandDAGScan.block (synthImageBlock G m 0) (synthPreimageBlock m 0 0 P.lookup)).nodes ↪ Fin L)
      (π : StationaryLaw S) (bg : Reg L)
      (r_step N_ε B_c K : ℕ) (_hr_step : 1 ≤ r_step)
      (γ c : ℝ) (_hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1)
      (_hN_ε : (1 : ℝ) ≤ (N_ε : ℝ) * γ) (_hc0 : 0 ≤ c) (_hcB : c ≤ (2 : ℝ) ^ B_c)
      (_hmass : ∀ x : Fin n, 1 ≤ c * π.prob x)
      (_hstep_r : ∀ x y : Fin n, x ≠ y → SourcePair.survival S r_step x y ≤ 1 - γ)
      (ρ : Operator n) (_hρ : IsDensityOperator ρ),
      let t := multiStepQuantitativeMixingSteps r_step N_ε B_c K
      let imageT := synthImageTable G m 0
      let image := synthImageBlock G m 0
      let preT := synthPreimageTable m 0 0 P.lookup
      let pre := synthPreimageBlock m 0 0 P.lookup
      let himage := matches_synthImageTable G m 0
      let hpre := matches_synthPreimageTable m 0 0 P.lookup
      let W := GrandSingletonTableEndpoint.wordFromTables imageT image preT pre e himage hpre
      let Wt := GrandSingletonTableEndpoint.repeatedWordFromTables imageT image preT pre e himage hpre t
      let chan := GrandSingletonTableEndpoint.repeatedChannelFromTables imageT image preT pre e himage hpre t
      let Y := chan.map (GrandSingletonWord.embed image pre e bg ρ)
      imageT.nodes ≤ synthImageNodePoly m 0 ∧
      preT.nodes ≤ synthPreimageNodePoly m 0 0 ∧
      W.length ≤ cardinalitySingletonGatePoly m ∧
      Wt.length ≤ t * cardinalitySingletonGatePoly m ∧
      IsDensityOperator Y ∧
      Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤
        (1 / 2 : ℝ) ^ K) ∧
    -- Regime II (H > 0): cardinality-polynomial & multi-step Doeblin registered-scan synthesis
    (∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop ∧
      ∀ {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S κ) (π : StationaryLaw S)
        (P : WeightedGrandSlots G (2 ^ J)) (D : GrandNumericalFields n κ)
        (_hN : n ≤ 2 ^ m) (_hR : κ ≤ 2 ^ R)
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
        (r_step N_ε B_c K : ℕ) (_hr_step : 1 ≤ r_step)
        (γ c : ℝ) (_hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1)
        (_hN_ε : (1 : ℝ) ≤ (N_ε : ℝ) * γ) (_hc0 : 0 ≤ c) (_hcB : c ≤ (2 : ℝ) ^ B_c)
        (_hmass : ∀ x : Fin n, 1 ≤ c * π.prob x)
        (_hstep_r : ∀ x y : Fin n, x ≠ y → SourcePair.survival S r_step x y ≤ 1 - γ)
        (_hrot :
          48 * (positiveHeightMixingSchedule r_step N_ε B_c K : ℝ) *
            ((p + 1 : ℕ) : ℝ) / ((1 / 2 : ℝ) ^ K) ≤ ((2 ^ b : ℕ) : ℝ))
        (_hepb :
          ep ≤
            (((1 / 2 : ℝ) ^ K) ^ 2 /
              (128 * ((κ * 2 ^ J : ℕ) : ℝ) *
                (positiveHeightMixingSchedule r_step N_ε B_c K : ℝ) ^ 2)) / (C + 1))
        (_herb :
          er ≤
            ((1 / 2 : ℝ) ^ K) ^ 2 /
              (128 * ((κ * 2 ^ J : ℕ) : ℝ) *
                (positiveHeightMixingSchedule r_step N_ε B_c K : ℝ) ^ 2))
        (_hround :
          1 / ((2 ^ k : ℕ) : ℝ) ≤
            ((1 / 2 : ℝ) ^ K) ^ 2 /
              (128 * ((κ * 2 ^ J : ℕ) : ℝ) *
                (positiveHeightMixingSchedule r_step N_ε B_c K : ℝ) ^ 2))
        (ρ : Operator n) (_hρ : IsDensityOperator ρ),
        let j := positiveHeightMixingSchedule r_step N_ε B_c K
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
        let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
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
        let U_poly := cardinalityHostScalePoly m B R J k b j
        let c_roll := fullSourceRollingCost imageT preT probT ratioT k b
        let env_poly := cardinalityExecutionPolyEnvelope m B R J C_init C_loop p k b j
        c_roll.workSteps ≤ 20000 * U_poly ^ 4 ∧
        c_roll.bitTraffic ≤ 51200200000 * U_poly ^ 8 ∧
        c_roll.peakLiveBits ≤ 12300000000000 * U_poly ^ 8 ∧
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr,
          RegisteredScanDriverLoopTrace.FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
          ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
          tr ∈ observedTraces 1 prog ψ →
          (actualExecutionLedger κ imageT image preT pre probT prob ratioT ratio
            k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr).Le env_poly ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            env_poly.initialEmitTM0Steps env_poly.initialEmitTM0Steps ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * env_poly.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * env_poly.driverLoopBudgetBits ^ 3) ∧
          ExternalTranscriptRunsBounded MG MM C_loop env_poly.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal) ∧
        IsDensityOperator Y ∧
        Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ (1 / 2 : ℝ) ^ K) ∧
    -- Regime III: Shared rational bank multi-step trajectory precision synthesis
    (∀ {n D_dim : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
      (_hCP : CompletelyPositive (weightedMap S π))
      (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
      (_hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
      (_hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
      {r_step N_ε B_c B_M K k : ℕ}
      (_hk : multiStepTrajectoryCompilationPrecision r_step N_ε B_c B_M K ≤ k)
      (T : RoundedTargets n) (_hT : compileTargets n C P k = some T)
      (s q : ℕ) (_hq : sharedFullBankSelectorBits n T.registerBits k ≤ q)
      (_hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q) (_hn_s : n ≤ 2 ^ s)
      (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
      (_hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
      {γ C_dom : ℝ} (_hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1)
      (_hstep_r : ∀ x y : Fin n, x ≠ y → SourcePair.survival S r_step x y ≤ 1 - γ)
      (_hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ) (_hC0 : 0 ≤ C_dom) (_hCB : C_dom ≤ (2 : ℝ) ^ B_c)
      (_hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x)
      (A : Operator n) (_hA : A.PosSemidef) (_htr : Matrix.trace A = 1)
      (Enc : Operator n →ₗ[ℂ] Operator D_dim)
      (_hEnc : ∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
      (Φ_step : Operator D_dim →ₗ[ℂ] Operator D_dim)
      (_hcontract : ∀ X : Operator D_dim, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
      (δ_step : ℝ)
      (_hlocal : ∀ m : ℕ,
        Matrix.traceNorm
            (Φ_step (Enc (((weightedLift S π)^[m]) A)) -
              Enc (((weightedLift S π)^[m + 1]) A)) / 2 ≤
          δ_step)
      (_hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))),
      let r := T.registerBits
      let w := allStatesBankWord s r q checked
      let t := multiStepQuantitativeMixingSteps r_step N_ε B_c (K + 1)
      QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
      GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
        n * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q) ∧
      Matrix.traceNorm (((weightedLift S π)^[t]) A - sourceTarget π) / 2 +
          (t : ℝ) * δ_step ≤
        (1 / 2 : ℝ) ^ K ∧
      Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
        (1 / 2 : ℝ) ^ K) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n m L S G P hN e π bg r_step N_ε B_c K hr_step γ c hγ0 hγ1 hN_ε hc0 hcB hmass hstep_r ρ hρ
    have h1 := g2_complete_height_zero_cardinality_and_precision_endpoint
      G P hN e π bg r_step N_ε B_c K hr_step γ c hγ0 hγ1 hN_ε hc0 hcB hmass hstep_r ρ hρ
    exact ⟨h1.2.1.1, h1.2.1.2.1, h1.2.2.1.2.2.2.1, h1.2.2.1.2.2.2.2.1,
      h1.2.2.2.1, h1.2.2.2.2.2.1⟩
  · obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
      hC_init, hC_loop, hPos⟩ :=
      g2_complete_positive_height_cardinality_and_precision_endpoint
    refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
      hC_init, hC_loop, ?_⟩
    intro m B R J p n κ S G π P D hN hR hprob_lt hratio_lt
      k hB hcap hp hd C ep er hC0 hep her hC hpe hre
      b hb hb2 r_step N_ε B_c K hr_step γ c hγ0 hγ1 hN_ε hc0 hcB hmass hstep_r
      hrot hepb herb hround ρ hρ
    have h2 := hPos G π P D hN hR hprob_lt hratio_lt
      k hB hcap hp hd C ep er hC0 hep her hC hpe hre
      b hb hb2 r_step N_ε B_c K hr_step γ c hγ0 hγ1 hN_ε hc0 hcB hmass hstep_r
      hrot hepb herb hround ρ hρ
    refine ⟨h2.2.1.2.2.2.2.1, h2.2.1.2.2.2.2.2.1, h2.2.1.2.2.2.2.2.2.1, ?_,
      h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2⟩
    intro k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace
    have htr2 := h2.2.2.2.1 k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace
    exact ⟨htr2.1, htr2.2.1, htr2.2.2.1, htr2.2.2.2.1⟩
  · intro n D_dim S π hCP C P hC hP r_step N_ε B_c B_M K k hk T hT
      s q hq hs hn_s checked hchk γ C_dom hγ0 hγ1 hstep_r hN hC0 hCB hmass
      A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
    have h3 := sharedRationalMultiStepTrajectoryPrecision_synthesis (R := Unit)
      S π hCP C P hC hP hk T hT s q hq hs hn_s checked hchk
      hγ0 hγ1 hstep_r hN hC0 hCB hmass A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
    exact ⟨h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.2.2⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteG2

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteG2
  (cardinalitySingletonGatePoly
   universalSingletonGateBound_eq_cardinalityPoly
   g2_complete_height_zero_cardinality_and_precision_endpoint
   g2_complete_positive_height_cardinality_and_precision_endpoint
   g2_complete_three_regime_precision_and_cardinality_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteG2
  (cardinalitySingletonGatePoly
   universalSingletonGateBound_eq_cardinalityPoly
   g2_complete_height_zero_cardinality_and_precision_endpoint
   g2_complete_positive_height_cardinality_and_precision_endpoint
   g2_complete_three_regime_precision_and_cardinality_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteG2
  (cardinalitySingletonGatePoly
   universalSingletonGateBound_eq_cardinalityPoly
   g2_complete_height_zero_cardinality_and_precision_endpoint
   g2_complete_positive_height_cardinality_and_precision_endpoint
   g2_complete_three_regime_precision_and_cardinality_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
