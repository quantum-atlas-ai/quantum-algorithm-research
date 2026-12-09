import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandSingletonTableEndpoint
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanTranscriptCompletion
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGTableHostBill
import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalMultiStateBank
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralPerturbedPhaseAndMixingSynthesis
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
# Unified G2 Synthesis: Height-Zero Singleton, Positive-Height Registered Scan, and Shared Rational Multi-State Bank

This module provides the unified Wave 7 Track 7C synthesis across the three G2 regimes:

1. **Regime I (`g2_height_zero_singleton_table_synthesis`)**:
   Height-zero (`H = 0`, `R = 0, J = 0, κ = 1, s = 1`) deterministic singleton source synthesis
   from explicit `TableBlock` descriptors (`imageT`, `preT`) lowered via `TableBlock.toData`,
   packaging:
   - Exact source lowering (`wordFromTables_eq`, `stepProgramFromTables_eq`,
     `repeatedWordFromTables_eq`, `repeatedProgramFromTables_eq`,
     `repeatedChannelFromTables_map`),
   - Explicit host descriptor bit-bill bounds for `imageT`, `preT`, `copyTable preT`,
     `blockTable imageT preT`, `copyTableData`, and `clearTableData`
     (`GrandDAGTableHostBill`),
   - Pure unitary execution (`finiteWordLegal`, zero queries, zero measurements, explicit
     gate bound `≤ t * (30 * (imageT.nodes + 2 * preT.nodes + 3 * m + 5) + 5 * m)`),
   - Exact inverse-permutation basis action, coherent superposition action, and `t`-step
     finite-reference channel intertwining,
   - Multi-step density convergence under uniform pair survival `u` and exponential
     `√(c * (1 - γ)^t)` trace-distance decay under one-step off-diagonal survival `1 - γ`.

2. **Regime II (`g2_positive_height_registered_scan_synthesis`)**:
   Positive-height (`H > 0`, `R + J = p + 1`) table-lowered registered scan, parameterized
   host scale `U`, and paid raw `TM0.Machine` multi-event transcript completion synthesis,
   packaging:
   - Universal raw `TM0.Machine` tuple `(q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_raw)`
     with `0 < C_init ∧ 0 < C_raw`,
   - Explicit `TableBlock.toData` lowering of `W'`, `prog`, `ch`, and controller initial-state
     denotation `stateDenote W' ws V (initial j) = prog`,
   - Parameterized host scale `U = hostScaleU imageT preT probT ratioT k b j`, primitive
     table/data descriptor bit-bill bounds, and primitive cleanup-width, gate-count, and
     driver-budget bounds (`L ≤ L_bound`, `W'.length ≤ G_bound`, `B_loop ≤ B_emit`),
   - Paid TM0 initial plan emission (`M_init`) from `RegisteredScanInitialEmit.input W' ws V j`
     to the first external event within `C_init * k₀ * B_emit ^ 12` steps,
   - Paid TM0 multi-event external transcript execution (`ML`, `MG`, `MM`) with step-by-step
     `DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal)`, cumulative step
     budget `k₀ + totalSteps ≤ j * (G_bound + 3 * m + 4 * R + 4) + 2`, repeat-fuel conservation
     `executedRepeats + stateRepeatFuel stFinal = j`, and `.finish` completeness
     (`DenoteUnfolds prog fbs (.halt false)`),
   - End-to-end `j`-step density convergence `Matrix.traceNorm (Y - I * sourceTarget π * Iᴴ) / 2 ≤ ε`
     with zero queries, `≤ j * (G_bound + R + 3 * m)` gates, and `≤ j * R` measurements.

3. **Regime III (`g2_rational_bank_and_perturbed_mixing_synthesis`)**:
   Shared-register rational multi-state unitary bank (`SharedRationalMultiStateBank`) and
   perturbed coalescing mixing synthesis (`GeneralPerturbedPhaseAndMixingSynthesis` /
   `GeneralDiagonalMixingCriterion`), packaging:
   - Complete compiled multi-state bank endpoint (`sharedCompiledMultiStateBank_endpoint`)
     for a `Nodup` list of outer states `xs : List (Fin n)` with zero queries, explicit gate bill,
     clean-frame L2 operator-norm error `≤ (xs.length : ℝ) * (1 / (2 : ℝ) ^ (k + 2))`,
     unselected-sector identity, selected-sector `emittedProduct` preparation, and exact
     cross-sector orthogonality,
   - Complete positivity of the `ε`-coalescing perturbation
     `S_ε = convexSource S₀ (coalescingSource π.prob π.positive π.normalized) hker ε hε0 hε1`,
   - Uniform one-step (`≤ 1 - ε`) and `t`-step (`≤ (1 - ε)^t`) off-diagonal pair survival decay,
   - Arbitrary-density trace-distance convergence
     `Matrix.traceNorm (((weightedLift S_ε π_ε)^[t]) ρ - sourceTarget π_ε) / 2 ≤ √(c * (1 - ε)^t) = √c * √((1 - ε)^t)`
     and explicit `δ`-accuracy certification.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUnifiedG2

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
open RegisteredScanDriverLoopTrace (FirstEvent)
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Regime I: Height-Zero (`H = 0`) Singleton Table Lowering, Host Bill & Mixing Synthesis -/

/-- Flagship Regime I (`H = 0`) synthesis theorem:
combines explicit `TableBlock.toData` source lowering for `H = 0` (`R = 0, J = 0`),
host descriptor bit-bill bounds for the primitive and derived tables/data records,
exact basis and `t`-step finite-reference channel intertwining, path resource bounds
(zero queries, zero measurements, explicit gate bound in terms of `imageT.nodes` and
`preT.nodes`), and multi-step density convergence both under uniform pair survival `u`
and under one-step off-diagonal survival decay `1 - γ`. -/
theorem g2_height_zero_singleton_table_synthesis
    {n m L : ℕ} {S : CouplingSource (Fin n)}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre)
    (π : StationaryLaw S) (bg : Reg L) (t : ℕ) :
    let W := GrandSingletonTableEndpoint.wordFromTables imageT image preT pre e himage hpre
    let Wt := GrandSingletonTableEndpoint.repeatedWordFromTables imageT image preT pre e himage hpre t
    let prog1 := GrandSingletonTableEndpoint.stepProgramFromTables imageT image preT pre e himage hpre
    let prog := GrandSingletonTableEndpoint.repeatedProgramFromTables imageT image preT pre e himage hpre t
    let chan := GrandSingletonTableEndpoint.repeatedChannelFromTables imageT image preT pre e himage hpre t
    -- (1) Explicit TableBlock.toData source lowering identities
    (W = GrandSingletonWord.word image pre e ∧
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
    -- (4) Multi-step density convergence under uniform pair survival u and path trace bounds
    (∀ (ρ : Operator n), IsDensityOperator ρ →
      ∀ (c u : ℝ), 0 ≤ c → (∀ x : Fin n, 1 ≤ c * π.prob x) →
        (∀ x y : Fin n, SourcePair.survival S t x y ≤ u) →
        let Y := chan.map (GrandSingletonWord.embed image pre e bg ρ)
        IsDensityOperator Y ∧
        Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤
          Real.sqrt (c * u) ∧
        observedWellFormed prog ∧
        (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
          tr.queries = 0 ∧
          tr.gates = t * W.length ∧
          tr.gates ≤ t * (30 * (imageT.nodes + 2 * preT.nodes + 3 * m + 5) + 5 * m) ∧
          tr.measurements = 0)) ∧
    -- (5) Exponential survival decay and ε-accuracy under step-1 off-diagonal survival ≤ 1 - γ
    (∀ (ρ : Operator n), IsDensityOperator ρ →
      ∀ (c γ ε : ℝ), 0 ≤ c → 0 ≤ γ → γ ≤ 1 →
        (∀ x : Fin n, 1 ≤ c * π.prob x) →
        (∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ) →
        Real.sqrt (c * (1 - γ) ^ t) ≤ ε →
        let Y := chan.map (GrandSingletonWord.embed image pre e bg ρ)
        IsDensityOperator Y ∧
        Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤
          Real.sqrt (c * (1 - γ) ^ t) ∧
        Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤ ε) := by
  have hWt_res := GrandSingletonTableEndpoint.repeatedWordFromTables_resources
    imageT image preT pre e himage hpre t
  refine ⟨⟨GrandSingletonTableEndpoint.wordFromTables_eq imageT image preT pre e himage hpre,
      GrandSingletonTableEndpoint.stepProgramFromTables_eq imageT image preT pre e himage hpre,
      GrandSingletonTableEndpoint.repeatedWordFromTables_eq imageT image preT pre e himage hpre t,
      GrandSingletonTableEndpoint.repeatedProgramFromTables_eq imageT image preT pre e himage hpre t,
      GrandSingletonTableEndpoint.repeatedChannelFromTables_map imageT image preT pre e himage hpre t⟩,
    ⟨GrandSingletonTableEndpoint.blockTable_zero_nodes imageT preT,
      descriptorBitBound_le_bitBill imageT,
      descriptorBitBound_le_bitBill preT,
      copyTable_descriptorBitBound_le preT,
      blockTable_descriptorBitBound_le imageT preT,
      copyTableData_descriptorBitBound_le image preT pre e hpre,
      clearTableData_descriptorBitBound_le imageT image preT pre e himage hpre⟩,
    ⟨hWt_res.1, hWt_res.2.1, hWt_res.2.2.1, hWt_res.2.2.2,
      GrandSingletonTableEndpoint.basis_fromTables imageT image preT pre e himage hpre G P hMatch bg,
      GrandSingletonTableEndpoint.repeatedProgram_raw_reference_fromTables
        imageT image preT pre e himage hpre G P hMatch π bg t⟩,
    ?_, ?_⟩
  · intro ρ hρ c u hc hmass hsurv
    exact GrandSingletonTableEndpoint.singleton_density_convergence_fromTables
      imageT image preT pre e himage hpre G P hMatch π bg t ρ hρ c u hc hmass hsurv
  · intro ρ hρ c γ ε hc _hγ0 hγ1 hmass hstep1 hε
    have hsurv : ∀ x y : Fin n, SourcePair.survival S t x y ≤ (1 - γ) ^ t :=
      survival_le_pow_uniform_of_step_one_le S (sub_nonneg.mpr hγ1) hstep1 t
    have hconv := GrandSingletonTableEndpoint.singleton_density_convergence_fromTables
      imageT image preT pre e himage hpre G P hMatch π bg t ρ hρ c ((1 - γ) ^ t) hc hmass hsurv
    exact ⟨hconv.1, hconv.2.1, hconv.2.1.trans hε⟩

/-! ## Regime II: Positive-Height (`H > 0`) Table-Lowered Registered Scan & Paid TM0 Transcript Completion -/

/-- Flagship Regime II (`H > 0`) synthesis theorem:
unifies `registered_scan_master_transcript_completion`, `raw_first_event_from_source`,
and `host_bill_and_driver_budget_endpoint` into a single theorem over the four primitive
tables `imageT`, `preT`, `probT`, `ratioT`, providing:
1. Universal raw `TM0.Machine` tuple `(q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_raw)`
   with `0 < C_init ∧ 0 < C_raw`,
2. Explicit `TableBlock.toData` lowering of `W'`, `prog`, `ch`, and initial controller denotation,
3. Parameterized host scale `U = hostScaleU imageT preT probT ratioT k b j`, primitive and
   derived table/data descriptor bit-bills, and primitive cleanup-width, gate-count,
   and driver-budget bounds (`L ≤ L_bound`, `W'.length ≤ G_bound`, `B_loop ≤ B_emit`),
4. Paid TM0 initial plan emission (`M_init`) from `RegisteredScanInitialEmit.input W' ws V j`
   to the first external event within `C_init * k₀ * B_emit ^ 12` steps,
5. Paid TM0 multi-event `ExternalTranscript` execution (`ML`, `MG`, `MM`) with step-by-step
   `DenoteUnfolds`, cumulative step budget, repeat-fuel conservation, and `.finish` completeness,
6. End-to-end `j`-step stationary density convergence within trace distance `ε` and path
   resource bounds (zero queries, `≤ j * (G_bound + R + 3 * m)` gates, `≤ j * R` measurements). -/
theorem g2_positive_height_registered_scan_synthesis :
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
        (j : ℕ) (_hj : 1 ≤ j) (ε : ℝ) (_hε : 0 < ε) (_hε1 : ε ≤ 1)
        (_hrot : 48 * (j : ℝ) * ((p + 1 : ℕ) : ℝ) / ε ≤ ((2 ^ b : ℕ) : ℝ))
        (_hepb : ep ≤ (ε ^ 2 / (128 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2)) / (C + 1))
        (_herb : er ≤ ε ^ 2 / (128 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2))
        (_hround : 1 / ((2 ^ k : ℕ) : ℝ) ≤ ε ^ 2 / (128 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2))
        (ρ : Operator n) (_hρ : IsDensityOperator ρ)
        (c u : ℝ) (_hc : 0 ≤ c)
        (_hmass : ∀ x, 1 ≤ c * π.prob x)
        (_hsurv : ∀ x y, SourcePair.survival S j x y ≤ u)
        (_hmix : c * u ≤ ε ^ 2 / 4),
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
        -- (1) Explicit TableBlock.toData lowering and initial controller denotation
        (W' = RegisteredScanPartialCleanup.word g image pre b hb hcap ∧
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
        -- (5) End-to-end quantum density convergence and path trace bounds
        (observedWellFormed prog ∧
          (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
            tr.queries = 0 ∧
            tr.gates ≤ j * (G_bound + R + 3 * m) ∧
            tr.measurements ≤ j * R) ∧
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε) := by
  obtain ⟨q_init, M_init, C_init, hC_init, hInit⟩ := raw_first_event_from_source
  obtain ⟨qL, ML, qG, MG, qM, MM, C_raw, hC_raw, hMaster⟩ :=
    registered_scan_master_transcript_completion
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_raw, hC_init, hC_raw, ?_⟩
  intro m B R J p n κ S G π P imageT image preT pre hMatch probT prob ratioT ratio
    k hB hcap himage hpre hprob hratio hp hd C ep er hC0 hep her hC hpe hre
    b hb hb2 j hj ε hε hε1 hrot hepb herb hround ρ hρ c u hc hmass hsurv hmix
  let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
  let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
  let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio
  let ws := GrandObserved.seedWires e
  let V := GrandReturned.swapWord e
  have hM := hMaster G π P imageT image preT pre hMatch probT prob ratioT ratio
    k hB hcap himage hpre hprob hratio hp hd C ep er hC0 hep her hC hpe hre
    b hb hb2 j hj ε hε hε1 hrot hepb herb hround ρ hρ c u hc hmass hsurv hmix
  obtain ⟨hLower, ⟨hprog_wf, hprog_traces, hL_bound, hW_bound, hBloop_bound, hBemit_bound⟩,
    hTranscript, ⟨hY_dens, hY_err⟩⟩ := hM
  have hHost := host_bill_and_driver_budget_endpoint κ imageT image preT pre probT prob
    ratioT ratio k hB hcap b hb himage hpre hprob hratio j
  obtain ⟨hD1, hD2, hU_bound, hslots_U, hleaf_tb, hcopy_tb, hblock_tb,
    hleaf_data, hcopy_data, hclear_data, _⟩ := hHost
  have hBloop_le_emit :
      RegisteredScanDriverLoopStorage.budgetBits W' ws V j ≤
        RegisteredScanInitialEmit.budget W' ws V j :=
    RegisteredScanInitialEmit.counter_config_le_budget W' ws V j
  obtain ⟨k₀, event₀, next₀, hfirst₀, hk₀, hbud₀, hne₀, hrun₀⟩ :=
    hInit (W' := W') (W := W') rfl (ws' := ws) (ws := ws) rfl (V' := V) (V := V) rfl j
  have hex₀ : Execution W' ws V k₀ (initial j) next₀ :=
    RegisteredScanDriverLoopTrace.execution hfirst₀
  have hfuel₀ : stateRepeatFuel next₀ ≤ j :=
    execution_stateRepeatFuel_le_initial W' ws V j hex₀
  exact ⟨hLower,
    ⟨hD1, hD2, hU_bound, hslots_U, hleaf_tb, hcopy_tb, hblock_tb,
      hleaf_data, hcopy_data, hclear_data,
      hL_bound, hW_bound, hBloop_bound, hBemit_bound, hBloop_le_emit⟩,
    ⟨k₀, event₀, next₀, hfirst₀, hk₀, hbud₀, hne₀, hex₀, hfuel₀, hrun₀⟩,
    hTranscript,
    ⟨hprog_wf, hprog_traces, hY_dens, hY_err⟩⟩

/-! ## Regime III: Shared Rational Multi-State Bank & Perturbed Coalescing Mixing Synthesis -/

/-- Flagship Regime III synthesis theorem:
unifies the shared-register compiled multi-state unitary bank (`sharedCompiledMultiStateBank_endpoint`)
with complete positivity and quantitative arbitrary-density trace-distance convergence of the
`ε`-coalescing perturbation `convexSource S₀ (coalescingSource π.prob π.positive π.normalized) hker ε hε0 hε1`. -/
theorem g2_rational_bank_and_perturbed_mixing_synthesis
    {R_ref : Type*} [Fintype R_ref] [DecidableEq R_ref]
    {n : ℕ} (S₀ : CouplingSource (Fin n)) (π : StationaryLaw S₀)
    (hCP₀ : CompletelyPositive (weightedMap S₀ π))
    (hker : S₀.kernel = (coalescingSource π.prob π.positive π.normalized).kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S₀.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S₀.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (s q : ℕ) (hq : sharedBlockSelectorBits n T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
    (xs : List (Fin n)) (hxs_nodup : xs.Nodup) (hxs_lt : ∀ x ∈ xs, x.val < 2 ^ s) :
    let r := T.registerBits
    let blocks := compiledMultiStateBankSpecs r checked xs
    let w := sharedMultiStateBankWord s r q blocks
    let U := sharedMultiStateBankIdealMatrix s r q blocks
    let S₁ := coalescingSource π.prob π.positive π.normalized
    let S_ε := convexSource S₀ S₁ hker ε hε0 hε1
    let π_ε := π.toConvex hker ε hε0 hε1
    -- (1) Shared-register compiled multi-state unitary bank guarantees
    (finiteWordLegal (sharedWidth s r q) w = true ∧
      finiteCodeWordMatrix (sharedWidth s r q) w ∈
        Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
      GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
        xs.length * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q) ∧
      ‖((finiteCodeWordMatrix (sharedWidth s r q) w - U) * sharedFreshColumns s r q) ⊗ₖ
          (1 : Matrix R_ref R_ref ℂ)‖ ≤ (xs.length : ℝ) * (1 / (2 : ℝ) ^ (k + 2)) ∧
      (∀ (o : Fin (2 ^ s)) (j₀ : Fin (2 ^ r)),
        (∀ x ∈ xs, o.val ≠ x.val) →
        ApplyGate U (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
          Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) ∧
      (∀ (x : Fin n), x ∈ xs → ∀ (o : Fin (2 ^ s)) (j₀ : Fin (2 ^ r)),
        o.val = x.val →
        ApplyGate U (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
          ∑ j : Fin (2 ^ r),
            ((emittedProduct (checked x).block.directions
              (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j j₀ : ℝ) : ℂ) •
              Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j.val)) ∧
      (∀ (o₁ o₂ : Fin (2 ^ s)) (j₁ j₂ : Fin (2 ^ r)),
        o₁ ≠ o₂ →
        Qatlib.Foundations.PureStateMath.Inner
          (ApplyGate U (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₁.val j₁.val)))
          (ApplyGate U (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₂.val j₂.val))) = 0 ∧
        Qatlib.Foundations.PureStateMath.Inner
          (ApplyGate (finiteCodeWordMatrix (sharedWidth s r q) w)
            (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₁.val j₁.val)))
          (ApplyGate (finiteCodeWordMatrix (sharedWidth s r q) w)
            (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₂.val j₂.val))) = 0)) ∧
    -- (2) Complete positivity and exponential pair-survival / density trace-distance mixing for S_ε
    (CompletelyPositive (weightedMap S_ε π_ε) ∧
      (∀ x y : Fin n, x ≠ y → SourcePair.survival S_ε 1 x y ≤ 1 - ε) ∧
      (∀ (t : ℕ) (x y : Fin n),
        SourcePair.survival S_ε t x y ≤ if x = y then 0 else (1 - ε) ^ t) ∧
      (∀ (t : ℕ) (ρ : Operator n), IsDensityOperator ρ →
        ∀ (c : ℝ), 0 ≤ c → (∀ x : Fin n, 1 ≤ c * π.prob x) →
          Matrix.traceNorm (((weightedLift S_ε π_ε)^[t]) ρ - sourceTarget π_ε) / 2 ≤
            Real.sqrt (c * (1 - ε) ^ t) ∧
          Matrix.traceNorm (((weightedLift S_ε π_ε)^[t]) ρ - sourceTarget π_ε) / 2 ≤
            Real.sqrt c * Real.sqrt ((1 - ε) ^ t) ∧
          (∀ δ : ℝ, Real.sqrt (c * (1 - ε) ^ t) ≤ δ →
            Matrix.traceNorm (((weightedLift S_ε π_ε)^[t]) ρ - sourceTarget π_ε) / 2 ≤ δ))) := by
  let S₁ := coalescingSource π.prob π.positive π.normalized
  let S_ε := convexSource S₀ S₁ hker ε hε0 hε1
  let π_ε := π.toConvex hker ε hε0 hε1
  have hBank := sharedCompiledMultiStateBank_endpoint (R := R_ref)
    S₀ C P hC hP k T hT s q hq hs checked hchk xs hxs_nodup hxs_lt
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
  have hsurv_t : ∀ (t : ℕ) (x y : Fin n),
      SourcePair.survival S_ε t x y ≤ if x = y then 0 else (1 - ε) ^ t :=
    survival_convexSource_coalescingSource_le
      S₀ π.prob π.positive π.normalized hker ε hε0 hε1
  refine ⟨hBank, ⟨hCP_ε, hstep1, hsurv_t, ?_⟩⟩
  intro t ρ hρ c hc hmass
  have htd :
      Matrix.traceNorm (((weightedLift S_ε π_ε)^[t]) ρ - sourceTarget π_ε) / 2 ≤
        Real.sqrt (c * (1 - ε) ^ t) :=
    density_trace_distance_of_step_one_le S_ε π_ε hCP_ε (sub_nonneg.mpr hε1) hstep1
      t ρ hρ.1 hρ.2 c hc hmass
  have htd_mul :
      Matrix.traceNorm (((weightedLift S_ε π_ε)^[t]) ρ - sourceTarget π_ε) / 2 ≤
        Real.sqrt c * Real.sqrt ((1 - ε) ^ t) := by
    rwa [Real.sqrt_mul hc ((1 - ε) ^ t)] at htd
  exact ⟨htd, htd_mul, fun _ hδ => htd.trans hδ⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUnifiedG2

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
export QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUnifiedG2
  (g2_height_zero_singleton_table_synthesis
   g2_positive_height_registered_scan_synthesis
   g2_rational_bank_and_perturbed_mixing_synthesis)
end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
export QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUnifiedG2
  (g2_height_zero_singleton_table_synthesis
   g2_positive_height_registered_scan_synthesis
   g2_rational_bank_and_perturbed_mixing_synthesis)
end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization
export QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUnifiedG2
  (g2_height_zero_singleton_table_synthesis
   g2_positive_height_registered_scan_synthesis
   g2_rational_bank_and_perturbed_mixing_synthesis)
end QuantumAlgorithmResearch.CouplingCPCharacterization
