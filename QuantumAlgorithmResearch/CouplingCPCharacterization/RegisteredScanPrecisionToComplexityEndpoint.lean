import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGLookupTableSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGTotalHostComplexity
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanQuantitativeScheduleSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralDoeblinCouplingCharacterization
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandSingletonTableEndpoint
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
# End-to-End Multi-Step Doeblin Precision-to-Complexity Endpoint

This module unifies:
1. Universal Shannon-expansion `ofBlock`-free lookup-table synthesis
   (`GrandDAGLookupTableSynthesis`: `synthImageTable`, `synthPreimageTable`,
   `synthProbTable`, `synthRatioTable`, `matchesLookup_synth`,
   `fields_synthProb_synthRatio`),
2. The 12-component total host and quantum execution complexity ledger
   (`GrandDAGTotalHostComplexity`: `TotalExecutionLedger`, `primitiveExecutionEnvelope`,
   `actualExecutionLedger`, `ExternalTranscriptRunsBounded`,
   `total_host_and_quantum_execution_endpoint`),
3. Quantitative step-schedule synthesis (`RegisteredScanQuantitativeScheduleSynthesis`:
   `quantitativeMixingSteps`, `one_le_quantitativeMixingSteps_succ`,
   `prefactor_mul_pow_quantitativeMixingSteps_succ_le_quarter_sq`), and
4. Multi-step (`r_step`-step) Doeblin geometric decay (`GeneralDoeblinCouplingCharacterization`:
   `multiStepQuantitativeMixingSteps`, `survival_mul_le_pow_uniform_of_step_r_le`)

into self-contained precision-to-complexity endpoints for both positive-height (`H > 0`)
registered scans (`registered_scan_precision_to_complexity_endpoint`) and height-zero
(`H = 0`) singleton sources (`height_zero_precision_to_complexity_endpoint`), with
**zero external `TableBlock`, `General.Matches`, or `MatchesLookup` hypotheses**.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Turing

open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix GrandDAGScan FixedAngle GrandObserved
open RegisteredScanMass RegisteredScanCleanupLayout
open RegisteredScanController RegisteredScanFiniteSourcePlan
open RegisteredScanExternalEventStep RegisteredScanExternalTranscript
open RegisteredScan RegisteredScanPrimitiveTableBudget
open RegisteredScanTranscriptSemantics RegisteredScanTranscriptCompletion
open GrandDAGTableHostBill GrandDAGLookupTableSynthesis
open GrandDAGTotalHostComplexity GrandSingletonTableEndpoint
open RegisteredScanUnifiedG2 RegisteredScanQuantitativeSchedule
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Multi-Step Doeblin Schedule & Arithmetic Helpers -/

/-- Multi-step (`r_step`-step) Doeblin mixing schedule for positive-height (`H > 0`)
registered-scan convergence to binary accuracy `(1 / 2 : ℝ) ^ K`:
 allocates `(1 / 2 : ℝ) ^ (K + 1)` to classical multi-step Doeblin mixing via
`multiStepQuantitativeMixingSteps r_step N_ε B_c (K + 1)`. -/
def positiveHeightMixingSchedule (r_step N_ε B_c K : ℕ) : ℕ :=
  multiStepQuantitativeMixingSteps r_step N_ε B_c (K + 1)

/-- Whenever `1 ≤ r_step`, `0 ≤ γ`, and `(1 : ℝ) ≤ (N_ε : ℝ) * γ`, the positive-height
multi-step mixing schedule `positiveHeightMixingSchedule r_step N_ε B_c K` is at least `1`. -/
theorem one_le_positiveHeightMixingSchedule {r_step : ℕ} (hr : 1 ≤ r_step)
    {γ : ℝ} (hγ0 : 0 ≤ γ) {N_ε : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ) (B_c K : ℕ) :
    1 ≤ positiveHeightMixingSchedule r_step N_ε B_c K := by
  have hq : 0 < quantitativeMixingSteps N_ε B_c (K + 1) :=
    one_le_quantitativeMixingSteps_succ hγ0 hN B_c K
  exact Nat.mul_pos hq hr

/-- Under an `r_step`-step Doeblin contraction `SourcePair.survival S r_step x y ≤ 1 - γ`
(`0 ≤ γ ≤ 1`, `(1 : ℝ) ≤ (N_ε : ℝ) * γ`) and stationary domination `0 ≤ c ≤ (2 : ℝ) ^ B_c`,
at `q := quantitativeMixingSteps N_ε B_c (K + 1)` and
`j := multiStepQuantitativeMixingSteps r_step N_ε B_c (K + 1)`:
1. `SourcePair.survival S j x y ≤ (1 - γ) ^ q` for all `x, y`,
2. `c * (1 - γ) ^ q ≤ ((1 / 2 : ℝ) ^ K) ^ 2 / 4`, and
3. `Real.sqrt (c * (1 - γ) ^ q) ≤ (1 / 2 : ℝ) ^ (K + 1)`. -/
theorem multiStep_doeblin_mixing_bound_succ {n : ℕ} (S : CouplingSource (Fin n))
    {r_step N_ε B_c : ℕ} {γ c : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
    (hc0 : 0 ≤ c) (hcB : c ≤ (2 : ℝ) ^ B_c)
    (hstep_r : ∀ x y : Fin n, x ≠ y → SourcePair.survival S r_step x y ≤ 1 - γ)
    (K : ℕ) :
    let q := quantitativeMixingSteps N_ε B_c (K + 1)
    let j := multiStepQuantitativeMixingSteps r_step N_ε B_c (K + 1)
    (∀ x y : Fin n, SourcePair.survival S j x y ≤ (1 - γ) ^ q) ∧
      c * (1 - γ) ^ q ≤ ((1 / 2 : ℝ) ^ K) ^ 2 / 4 ∧
      Real.sqrt (c * (1 - γ) ^ q) ≤ (1 / 2 : ℝ) ^ (K + 1) := by
  dsimp only
  refine ⟨survival_mul_le_pow_uniform_of_step_r_le S (sub_nonneg.mpr hγ1) hstep_r
      (quantitativeMixingSteps N_ε B_c (K + 1)),
    prefactor_mul_pow_quantitativeMixingSteps_succ_le_quarter_sq hγ0 hγ1 hN hc0 hcB K,
    sqrt_mul_pow_quantitativeMixingSteps_le hγ0 hγ1 hN hc0 hcB (K + 1)⟩

/-! ## Part 2: Precision-Indexed `TotalExecutionLedger` Envelope & `hostScaleU` on Universally Synthesized Tables -/

/-- Closed-form 12-component `TotalExecutionLedger` envelope evaluated on the universally
synthesized `ofBlock`-free tables
`(synthImageTable G m R, synthPreimageTable m R J lookup, synthProbTable D R B, synthRatioTable D m B)`
at step count `multiStepQuantitativeMixingSteps r_step N_ε B_c K_sched`. -/
def precisionToComplexityEnvelope {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop p k b r_step N_ε B_c K_sched : ℕ) : TotalExecutionLedger :=
  primitiveExecutionEnvelope
    (synthImageTable G m R)
    (synthPreimageTable m R J lookup)
    (synthProbTable D R B)
    (synthRatioTable D m B)
    C_init C_loop p k b
    (multiStepQuantitativeMixingSteps r_step N_ε B_c K_sched)

/-- Parameterized host scale `U` evaluated on the universally synthesized `ofBlock`-free tables
`(synthImageTable G m R, synthPreimageTable m R J lookup, synthProbTable D R B, synthRatioTable D m B)`
at step count `multiStepQuantitativeMixingSteps r_step N_ε B_c K_sched`. -/
def precisionToHostScaleU {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (k b r_step N_ε B_c K_sched : ℕ) : ℕ :=
  hostScaleU
    (synthImageTable G m R)
    (synthPreimageTable m R J lookup)
    (synthProbTable D R B)
    (synthRatioTable D m B)
    k b
    (multiStepQuantitativeMixingSteps r_step N_ε B_c K_sched)

/-! ## Part 3: Flagship Master Endpoint (`registered_scan_precision_to_complexity_endpoint`) -/

/-- Flagship positive-height (`R + J = p + 1`) multi-step Doeblin precision-to-complexity
endpoint on universally synthesized `ofBlock`-free tables:
there exist fixed universal raw `TM0.Machine`s `(M_init, ML, MG, MM)` and constants
`C_init, C_loop > 0` such that for **any** coupling source `S : CouplingSource (Fin n)`,
stationary law `π : StationaryLaw S`, grand representation `G : GrandRepresentation S κ`,
weighted slot presentation `P : WeightedGrandSlots G (2 ^ J)`, and numerical fields
`D : GrandNumericalFields n κ` with `n ≤ 2 ^ m`, `κ ≤ 2 ^ R`, and `D` entries `< 2 ^ B`,
under an `r_step`-step Doeblin contraction `SourcePair.survival S r_step x y ≤ 1 - γ`
(`1 ≤ r_step`, `0 ≤ γ ≤ 1`, `(1 : ℝ) ≤ (N_ε : ℝ) * γ`) and stationary domination
`0 ≤ c ≤ (2 : ℝ) ^ B_c`, at `j := positiveHeightMixingSchedule r_step N_ε B_c K =
multiStepQuantitativeMixingSteps r_step N_ε B_c (K + 1)` and `ε := (1 / 2 : ℝ) ^ K`,
with **zero external `TableBlock`, `General.Matches`, or `MatchesLookup` hypotheses**:
1. `TableBlock.toData` compilation identities (`W'`, `prog`, `ch`, `stateDenote`) and
   multi-step Doeblin mixing bounds hold,
2. Host scale `U = precisionToHostScaleU m B R J G P.lookup D k b r_step N_ε B_c (K + 1)`
   and primitive/derived descriptor bit-bills are bounded by the closed-form envelope
   `env = precisionToComplexityEnvelope m B R J G P.lookup D C_init C_loop p k b r_step N_ε B_c (K + 1)`,
3. Paid raw `TM0` initial plan emission (`M_init`) produces the unique initial `FirstEvent`,
4. For every `FirstEvent`, `ExternalTranscript`, and quantum trace `tr ∈ observedTraces 1 prog ψ`,
   the 12-component `(actualExecutionLedger ...).Le env` holds, `M_init` and `ML` run within
   `env`'s closed-form budgets, `ExternalTranscriptRunsBounded` and `DenoteUnfolds` hold
   across the entire transcript, and repeat fuel is conserved (`executedRepeats + stateRepeatFuel stFinal = j`),
5. The output state `Y = ch.map (I * ρ * I.conjTranspose)` is a density operator within half
   trace distance `≤ (1 / 2 : ℝ) ^ K` of `I * sourceTarget π * I.conjTranspose`. -/
theorem registered_scan_precision_to_complexity_endpoint :
    ∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1)))
      (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop ∧
      ∀ {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : WeightedGrandSlots G (2 ^ J))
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
        (γ c : ℝ) (_hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1) (_hN_ε : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
        (_hc0 : 0 ≤ c) (_hcB : c ≤ (2 : ℝ) ^ B_c)
        (_hmass : ∀ x : Fin n, 1 ≤ c * π.prob x)
        (_hstep_r : ∀ x y : Fin n, x ≠ y → SourcePair.survival S r_step x y ≤ 1 - γ)
        (_hrot :
          48 * (positiveHeightMixingSchedule r_step N_ε B_c K : ℝ) * ((p + 1 : ℕ) : ℝ) /
            ((1 / 2 : ℝ) ^ K) ≤ ((2 ^ b : ℕ) : ℝ))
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
        let env := precisionToComplexityEnvelope m B R J G P.lookup D C_init C_loop p k b r_step N_ε B_c (K + 1)
        -- (1) Multi-step schedule & TableBlock.toData lowering identities
        (j = N_ε * (B_c + 2 * (K + 1)) * r_step ∧
          1 ≤ j ∧
          Real.sqrt (c * (1 - γ) ^ q) ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
          W' = RegisteredScanPartialCleanup.word g image pre b hb hcap ∧
          prog = RegisteredScanReturned.repeatedProgram g image pre b hb hcap j ∧
          ch.map = (RegisteredScanReturned.repeatedChannel g image pre b hb hcap j).map ∧
          stateDenote W' ws V (initial j) = prog) ∧
        -- (2) Host scale U, descriptor bit-bills, and width/gate/budget bounds
        (primitiveDescriptorBill imageT preT probT ratioT ≤ env.descriptorBits ∧
          primitiveDescriptorBill imageT preT probT ratioT ≤ U ∧
          U ≤ env.hostScale ∧
          slots p ≤ U ∧
          L ≤ env.layoutWidth ∧
          W'.length ≤ env.wordGates ∧
          B_loop ≤ env.driverLoopBudgetBits ∧
          B_emit ≤ env.initialEmitBudgetBits ∧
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
        -- (4) Unified 12-component TotalExecutionLedger.Le, bounded TM0 runs, DenoteUnfolds & repeat-fuel conservation
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr,
          RegisteredScanDriverLoopTrace.FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
          ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
          tr ∈ observedTraces 1 prog ψ →
          (actualExecutionLedger κ imageT image preT pre probT prob ratioT ratio
            k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr).Le env ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            env.initialEmitTM0Steps env.initialEmitTM0Steps ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * env.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * env.driverLoopBudgetBits ^ 3) ∧
          ExternalTranscriptRunsBounded MG MM C_loop env.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          RegisteredScanControllerStorage.Shape W' ws V j stFinal ∧
          eventStateDenote W' ws V ev₀ st₀ = prog ∧
          DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal) ∧
          k₀ + totalSteps + stateBudget W' ws V stFinal ≤ stateBudget W' ws V (initial j) ∧
          k₀ + totalSteps ≤ env.transcriptControllerSteps ∧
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
            tr.gates ≤ env.quantumGates ∧
            tr.measurements ≤ env.quantumMeasurements) ∧
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, hPos⟩ :=
    g2_positive_height_registered_scan_synthesis
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, ?_⟩
  intro m B R J p n κ S G π P D hN hR hprob_lt hratio_lt
    k hB hcap hp hd C ep er hC0 hep her hC hpe hre
    b hb hb2 r_step N_ε B_c K hr_step γ c hγ0 hγ1 hN_ε hc0 hcB hmass hstep_r
    hrot hepb herb hround ρ hρ
  dsimp only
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
  let env := precisionToComplexityEnvelope m B R J G P.lookup D C_init C_loop p k b r_step N_ε B_c (K + 1)
  have hj : 1 ≤ j := one_le_positiveHeightMixingSchedule hr_step hγ0 hN_ε B_c K
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨hsurv, hmix, hsqrt⟩ :=
    multiStep_doeblin_mixing_bound_succ S hγ0 hγ1 hN_ε hc0 hcB hstep_r K
  have hMatch := matchesLookup_synth G P.lookup hN hR
  have hfields := fields_synthProb_synthRatio (m := m) (B := B) (R := R) D hN hR hprob_lt hratio_lt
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
        (synthProbBlock D R B) (synthRatioBlock D m B)).probabilityValue r - G.probability r| ≤ ep := by
    rw [hfields]; exact hpe
  have hre' : ∀ x a : Fin n,
      |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B)).ratioValue x a - π.prob x / π.prob a| ≤ er := by
    rw [hfields]; exact hre
  have hInst := hPos G π P imageT image preT pre hMatch probT prob ratioT ratio
    k hB hcap himage hpre hprob hratio hp' hd' C ep er hC0 hep her hC hpe' hre'
    b hb hb2 j hj ε hε_pos hε_le hrot hepb herb hround ρ hρ
    c ((1 - γ) ^ q) hc0 hmass hsurv hmix
  dsimp only at hInst
  obtain ⟨⟨hW', hprog, hch, hstate⟩, hHost, hInit, hTrans, ⟨hwf, htraces, hY_dens, hY_err⟩⟩ := hInst
  have hbud := partialCleanupFromTables_primitive_budgets κ imageT image preT pre probT prob
    ratioT ratio k hB hcap b hb himage hpre hprob hratio j
  have hL_le : L ≤ env.layoutWidth := hbud.1
  have hW_le : W'.length ≤ env.wordGates := hbud.2.1
  have hBloop_le : RegisteredScanDriverLoopStorage.budgetBits W' ws V j ≤
      env.driverLoopBudgetBits := hbud.2.2.1
  have hBemit_le : RegisteredScanInitialEmit.budget W' ws V j ≤
      env.initialEmitBudgetBits := hbud.2.2.2
  refine ⟨⟨rfl, hj, hsqrt, hW', hprog, hch, hstate⟩,
    ⟨hHost.1, hHost.2.1, hHost.2.2.1, hHost.2.2.2.1,
      hL_le, hW_le, hBloop_le, hBemit_le,
      RegisteredScanInitialEmit.counter_config_le_budget W' ws V j⟩,
    hInit, ?_, ⟨hwf, htraces, hY_dens, hY_err⟩⟩
  intro k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace
  obtain ⟨hrunML₀, htrRuns, hshape, hev₀, hunfold, hstateBud, _, hsteps_le, hexecRep⟩ :=
    hTrans k₀ totalSteps ev₀ evFinal st₀ stFinal fbs h₀ htr
  obtain ⟨k₀', ev₀', st₀', h₀', _, _, _, _, _, hrunInit₀⟩ := hInit
  obtain ⟨rfl, rfl, rfl⟩ :=
    RegisteredScanActionModeResume.firstEvent_unique h₀ h₀'
  have hk₀_le : k₀ ≤ env.transcriptControllerSteps := by
    change k₀ ≤ j * (primitiveWordGateBound imageT preT probT ratioT p k b + 3 * m + 4 * R + 4) + 2
    omega
  have hinitSteps_le :
      C_init * k₀ * (RegisteredScanInitialEmit.budget W' ws V j) ^ 12 ≤
        env.initialEmitTM0Steps :=
    Nat.mul_le_mul
      (Nat.mul_le_mul_left C_init hk₀_le)
      (Nat.pow_le_pow_left hBemit_le 12)
  have htrSteps_le :
      C_loop * (k₀ + totalSteps) *
        (RegisteredScanDriverLoopStorage.budgetBits W' ws V j) ^ 3 ≤
        env.transcriptTM0Steps :=
    Nat.mul_le_mul
      (Nat.mul_le_mul_left C_loop hsteps_le)
      (Nat.pow_le_pow_left hBloop_le 3)
  have hML_le :
      C_loop * k₀ * (RegisteredScanDriverLoopStorage.budgetBits W' ws V j) ^ 3 ≤
        C_loop * k₀ * env.driverLoopBudgetBits ^ 3 :=
    Nat.mul_le_mul_left (C_loop * k₀) (Nat.pow_le_pow_left hBloop_le 3)
  have hq_tr := htraces ψ tr htrace
  have hLe :
      (actualExecutionLedger κ imageT image preT pre probT prob ratioT ratio
        k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr).Le env :=
    ⟨hHost.1, hHost.2.2.1, hL_le, hW_le, hBemit_le, hBloop_le,
      hinitSteps_le, hsteps_le, htrSteps_le,
      by dsimp [actualExecutionLedger, env, precisionToComplexityEnvelope,
           primitiveExecutionEnvelope]; omega,
      hq_tr.2.1, hq_tr.2.2⟩
  exact ⟨hLe,
    runs_mono hrunInit₀ hinitSteps_le hinitSteps_le,
    runs_mono hrunML₀ hML_le hML_le,
    ExternalTranscriptRuns.toBounded htrRuns hBloop_le,
    hshape, hev₀, hunfold, hstateBud, hsteps_le, hexecRep⟩


/-! ## Part 4: Height-Zero (`H = 0`) Precision-to-Complexity Endpoint -/

/-- Flagship height-zero (`H = 0`, `R = 0, J = 0, κ = 1`) precision-to-complexity endpoint:
given any `G : GrandRepresentation S 1`, `P : WeightedGrandSlots G 1` with `n ≤ 2 ^ m`,
`π : StationaryLaw S`, and multi-step Doeblin contraction parameters `(r_step, γ, N_ε, c, B_c, K)`
with `1 ≤ r_step`, instantiating the universally synthesized `ofBlock`-free `H = 0` tables
`(synthImageTable G m 0, synthPreimageTable m 0 0 P.lookup)` at the quantitative schedule
`t := multiStepQuantitativeMixingSteps r_step N_ε B_c K = N_ε * (B_c + 2 * K) * r_step`
yields:
1. Exact `TableBlock.toData` source lowering (`W`, `prog1`, `Wt`, `prog`, `chan.map`),
2. Explicit host descriptor bit-bill bounds for `imageT`, `preT`, `copyTable preT`,
   `blockTable imageT preT`, `copyTableData`, and `clearTableData`, together with node bounds
   `imageT.nodes ≤ 2 ^ m * (3 * m + 2)` and `preT.nodes ≤ 2 ^ m * (3 * m + 5)`,
3. Pure unitary gate-word resources (`finiteWordLegal L Wt = true`, `QueryCount = 0`,
   `GateCount = t * W.length`, `Wt.length ≤ t * (30 * (2 ^ m * (9 * m + 12) + 3 * m + 5) + 5 * m)`),
   exact inverse-permutation basis action, and `t`-step finite-reference channel intertwining,
4. Multi-step `2^(-K)` quantum density convergence
   `Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤ (1 / 2 : ℝ) ^ K`
   with zero queries, zero measurements, and explicit gate bound along every observed trace,
   requiring **zero** external `TableBlock`, `General.Matches`, or `MatchesLookup` hypotheses. -/
theorem height_zero_precision_to_complexity_endpoint
    {n m L : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hN : n ≤ 2 ^ m)
    (e : GrandDAGWord.Wires m 0 0 (synthPreimageBlock m 0 0 P.lookup).nodes
      (GrandDAGScan.block (synthImageBlock G m 0) (synthPreimageBlock m 0 0 P.lookup)).nodes ↪ Fin L)
    (π : StationaryLaw S) (bg : Reg L)
    (r_step N_ε B_c K : ℕ) (_hr_step : 1 ≤ r_step)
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
    -- (2) Host descriptor bit-bill and node bounds
    (imageT.nodes ≤ 2 ^ m * (3 * m + 2) ∧
      preT.nodes ≤ 2 ^ m * (3 * m + 5) ∧
      (GrandDAGScan.blockTable (J := 0) imageT preT).nodes =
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
    -- (3) Pure unitary gate-word resources, inverse-permutation action, and intertwining
    (finiteWordLegal L Wt = true ∧
      QueryCount (finiteCodeCircuit L Wt) = 0 ∧
      GateCount (finiteCodeCircuit L Wt) = t * W.length ∧
      Wt.length ≤ t * (30 * (2 ^ m * (9 * m + 12) + 3 * m + 5) + 5 * m) ∧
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
        tr.gates ≤ t * (30 * (2 ^ m * (9 * m + 12) + 3 * m + 5) + 5 * m) ∧
        tr.measurements = 0)) := by
  dsimp only
  let t := multiStepQuantitativeMixingSteps r_step N_ε B_c K
  let q := quantitativeMixingSteps N_ε B_c K
  let imageT := synthImageTable G m 0
  let image := synthImageBlock G m 0
  let preT := synthPreimageTable m 0 0 P.lookup
  let pre := synthPreimageBlock m 0 0 P.lookup
  let himage := matches_synthImageTable G m 0
  let hpre := matches_synthPreimageTable m 0 0 P.lookup
  have hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre :=
    matchesLookup_synth (m := m) (R := 0) (J := 0) G P.lookup hN (Nat.le_refl 1)
  have hG2 := g2_height_zero_singleton_table_synthesis
    imageT image preT pre e himage hpre G P hMatch π bg t
  dsimp only at hG2
  obtain ⟨⟨hW, hprog1, hWt, hprog, hchan⟩, hBill,
    ⟨hlegal, hqc, hgc, hWt_len, hbasis, href⟩, hConv, _⟩ := hG2
  have himg_nodes : imageT.nodes ≤ 2 ^ m * (3 * m + 2) :=
    synthTable_nodes_le (m + 0) m (imageSpec G m 0)
  have hpre_nodes : preT.nodes ≤ 2 ^ m * (3 * m + 5) := by
    have h := synthTable_nodes_le (m + 0 + 0) (m + 1) (preimageSpec m 0 0 P.lookup)
    have heq : 3 * (m + 1) + 2 = 3 * m + 5 := by omega
    rw [heq] at h
    exact h
  have hsum_nodes : imageT.nodes + 2 * preT.nodes ≤ 2 ^ m * (9 * m + 12) := by
    calc imageT.nodes + 2 * preT.nodes
        ≤ 2 ^ m * (3 * m + 2) + 2 * (2 ^ m * (3 * m + 5)) :=
          Nat.add_le_add himg_nodes (Nat.mul_le_mul_left 2 hpre_nodes)
      _ = 2 ^ m * (9 * m + 12) := by ring
  have hgate_inner :
      30 * (imageT.nodes + 2 * preT.nodes + 3 * m + 5) + 5 * m ≤
        30 * (2 ^ m * (9 * m + 12) + 3 * m + 5) + 5 * m :=
    Nat.add_le_add_right
      (Nat.mul_le_mul_left 30 (Nat.add_le_add_right (Nat.add_le_add_right hsum_nodes (3 * m)) 5))
      (5 * m)
  have hgate_bound :
      t * (30 * (imageT.nodes + 2 * preT.nodes + 3 * m + 5) + 5 * m) ≤
        t * (30 * (2 ^ m * (9 * m + 12) + 3 * m + 5) + 5 * m) :=
    Nat.mul_le_mul_left t hgate_inner
  have hsurv : ∀ x y : Fin n, SourcePair.survival S t x y ≤ (1 - γ) ^ q :=
    survival_mul_le_pow_uniform_of_step_r_le S (sub_nonneg.mpr hγ1) hstep_r q
  have hsqrt : Real.sqrt (c * (1 - γ) ^ q) ≤ (1 / 2 : ℝ) ^ K :=
    sqrt_mul_pow_quantitativeMixingSteps_le hγ0 hγ1 hN_ε hc0 hcB K
  obtain ⟨hY_dens, hY_err, hwf, htraces⟩ := hConv ρ hρ c ((1 - γ) ^ q) hc0 hmass hsurv
  refine ⟨⟨rfl, hsqrt, hW, hprog1, hWt, hprog, hchan⟩,
    ⟨himg_nodes, hpre_nodes, hBill.1, hBill.2.1, hBill.2.2.1,
      hBill.2.2.2.1, hBill.2.2.2.2.1, hBill.2.2.2.2.2.1, hBill.2.2.2.2.2.2⟩,
    ⟨hlegal, hqc, hgc, hWt_len.trans hgate_bound, hbasis, href⟩,
    ⟨hY_dens, hY_err, hY_err.trans hsqrt, hwf, ?_⟩⟩
  intro ψ tr htr
  obtain ⟨hq_tr, hg_eq, hg_le, hm_tr⟩ := htraces ψ tr htr
  exact ⟨hq_tr, hg_eq, hg_le.trans hgate_bound, hm_tr⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity
  (positiveHeightMixingSchedule
   one_le_positiveHeightMixingSchedule
   multiStep_doeblin_mixing_bound_succ
   precisionToComplexityEnvelope
   precisionToHostScaleU
   registered_scan_precision_to_complexity_endpoint
   height_zero_precision_to_complexity_endpoint)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity
  (positiveHeightMixingSchedule
   one_le_positiveHeightMixingSchedule
   multiStep_doeblin_mixing_bound_succ
   precisionToComplexityEnvelope
   precisionToHostScaleU
   registered_scan_precision_to_complexity_endpoint
   height_zero_precision_to_complexity_endpoint)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrecisionToComplexity
  (positiveHeightMixingSchedule
   one_le_positiveHeightMixingSchedule
   multiStep_doeblin_mixing_bound_succ
   precisionToComplexityEnvelope
   precisionToHostScaleU
   registered_scan_precision_to_complexity_endpoint
   height_zero_precision_to_complexity_endpoint)

end QuantumAlgorithmResearch.CouplingCPCharacterization
