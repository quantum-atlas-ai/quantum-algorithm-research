import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalMultiStepKMSAndSpectralSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGAsymptoticDegreeSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanLogarithmicMasterSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSpectralContractionAndVarianceBridge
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
# Complete Six-Level Asymptotic Degree, Canonical-Source & Four-Pillar G2 Master Synthesis

This module unites all four Wave 13 tracks into the complete G2 synthesis layer:
1. **Part 1 — Logarithmic Asymptotic & Bivariate Envelopes and Six-Level Hierarchy**:
   Defines `logarithmicAsymptoticEnvelope` ($O(U_{\log}^{26})$ / $O(U_{\log}^{89})$) and
   `logarithmicBivariateEnvelope` (in `(M, k_log + b_log + j_sched)`), and proves the five-level
   envelope chain `logarithmic_envelope_five_level_chain` and six-level execution hierarchy
   `logarithmic_six_level_ledger_hierarchy`:
   `actual ≤ prim_log ≤ univ_log ≤ env_log ≤ asymp_log ≤ bivar_log`.
2. **Part 2 — Unified Parameter-Free Asymptotic-Degree Positive-Height Master Endpoint
   (`g2_asymptotic_degree_positive_height_endpoint`)**:
   Extends `g2_logarithmic_positive_height_master_endpoint` with the full six-level execution
   complexity hierarchy, raw TM0 transcript execution bounded simultaneously by `env_log`,
   `asymp_log`, and `bivar_log`, and `(1 / 2 : ℝ) ^ K` physical half-trace distance.
3. **Part 3 — Canonical Asymptotic & Spectral Master Endpoints**:
   - `uniformCoalescingSource_asymptotic_master_endpoint`: combines the 6-level univariate/bivariate
     degree hierarchy, raw TM0 execution bounds, `(1 / 2 : ℝ) ^ K` mixing, and exact Dirichlet-variance
     identity `dirichletForm_coalescingSource_eq_stationaryVariance`.
   - `swapRefreshSource3_asymptotic_and_poincare_master_endpoint`: combines the 6-level
     univariate/bivariate degree hierarchy, raw TM0 execution bounds, `(1 / 2 : ℝ) ^ K` mixing,
     Poincaré inequality `poincare_inequality_refreshSource`, $(1 - \text{num}/\text{den})^{2t}$
     Markov variance contraction `stationaryVariance_iterKernelAct_refreshSource_le`, and pure-phase
     Frobenius norm squared decay `refreshSource_phase_iterate_frobenius_sq_re_of_sum_zero`.
4. **Part 4 — Flagship Four-Pillar G2 Master Synthesis (`g2_complete_four_pillar_master_synthesis`)**:
   Unites Pillar I (`H = 0`), Pillar II (`H > 0` six-level logarithmic/asymptotic/bivariate
   registered scan), Pillar III (shared-register rational multi-step trajectory with KMS diagonal
   symmetry, Hilbert–Schmidt inner-product approximation, and `(1 / 2 : ℝ) ^ K` physical half-trace
   distance), and Pillar IV (Markov variance contraction, Poincaré spectral inequality, and
   quantum phase Frobenius norm squared decay).
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis

set_option autoImplicit false
set_option maxHeartbeats 3000000

open Turing


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingCost
open Matrix GrandDAGScan FixedAngle GrandObserved
open RegisteredScanMass RegisteredScanCleanupLayout
open RegisteredScanController RegisteredScanFiniteSourcePlan
open RegisteredScanExternalEventStep RegisteredScanExternalTranscript
open RegisteredScanDriverLoopTrace RegisteredScanPrimitiveTableBudget GrandDAGTableHostBill
open GrandDAGLookupTableSynthesis GrandDAGTotalHostComplexity RegisteredScan
open GrandDAGUniversalRegisteredScan GrandDAGUniversalHostAndTableSynthesis
open GrandDAGCardinalityPolynomialSynthesis RegisteredScanQuantitativeSchedule
open RegisteredScanPrecisionToComplexity GrandDAGMasterComplexityDominance
open RegisteredScanCompleteG2 GrandDAGLogarithmicComplexitySynthesis
open RegisteredScanCanonicalSourceSynthesis GrandDAGAsymptoticDegreeSynthesis
open RegisteredScanLogarithmicMasterSynthesis
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Logarithmic Asymptotic & Bivariate Envelopes and Six-Level Hierarchy -/

/-- Univariate $O(U_{\log}^{26})$ / $O(U_{\log}^{89})$ 12-component execution envelope evaluated at
`U_log := logarithmicHostScalePoly m B R J p r_step N_ε B_c B_M K` and
`j := positiveHeightMixingSchedule r_step N_ε B_c K`. -/
def logarithmicAsymptoticEnvelope
    (m B R J C_init C_loop p r_step N_ε B_c B_M K : ℕ) : TotalExecutionLedger :=
  asymptoticHostScaleEnvelope
    (logarithmicHostScalePoly m B R J p r_step N_ε B_c B_M K)
    C_init C_loop
    (positiveHeightMixingSchedule r_step N_ε B_c K)

/-- Bivariate degree execution envelope evaluated at
`k := registeredScanLogCountPrecision p r_step N_ε B_c B_M K`,
`b := registeredScanLogAngleBits p r_step N_ε B_c K`, and
`j := positiveHeightMixingSchedule r_step N_ε B_c K`. -/
def logarithmicBivariateEnvelope
    (m B R J C_init C_loop p r_step N_ε B_c B_M K : ℕ) : TotalExecutionLedger :=
  bivariateExecutionDegreeEnvelope m B R J C_init C_loop
    (registeredScanLogCountPrecision p r_step N_ε B_c B_M K)
    (registeredScanLogAngleBits p r_step N_ε B_c K)
    (positiveHeightMixingSchedule r_step N_ε B_c K)

/-- Five-level logarithmic-schedule envelope domination chain:
`prim_log ≤ univ_log ≤ poly_log ≤ asymp_log ≤ bivar_log`. -/
theorem logarithmic_envelope_five_level_chain {n κ m B R J p : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (hcap : R + J = p + 1)
    (C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    let prim_log := logarithmicPrimitiveEnvelope m B R J G lookup D
      C_init C_loop p r_step N_ε B_c B_M K
    let univ_log := logarithmicUniversalEnvelope m B R J
      C_init C_loop p r_step N_ε B_c B_M K
    let poly_log := logarithmicExecutionPolyEnvelope m B R J
      C_init C_loop p r_step N_ε B_c B_M K
    let asymp_log := logarithmicAsymptoticEnvelope m B R J
      C_init C_loop p r_step N_ε B_c B_M K
    let bivar_log := logarithmicBivariateEnvelope m B R J
      C_init C_loop p r_step N_ε B_c B_M K
    prim_log.Le univ_log ∧
    univ_log.Le poly_log ∧
    poly_log.Le asymp_log ∧
    asymp_log.Le bivar_log ∧
    prim_log.Le poly_log ∧
    prim_log.Le asymp_log ∧
    prim_log.Le bivar_log := by
  dsimp only
  have h3 := logarithmic_envelope_three_level_chain m B R J G lookup D
    C_init C_loop p r_step N_ε B_c B_M K
  dsimp only at h3
  have h34 := cardinalityExecutionPolyEnvelope_le_asymptoticHostScale
    (m := m) (B := B) C_init C_loop
    (registeredScanLogCountPrecision p r_step N_ε B_c B_M K)
    (registeredScanLogAngleBits p r_step N_ε B_c K)
    (positiveHeightMixingSchedule r_step N_ε B_c K) hcap
  have h45 := asymptoticHostScaleEnvelope_le_bivariate m B R J C_init C_loop
    (registeredScanLogCountPrecision p r_step N_ε B_c B_M K)
    (registeredScanLogAngleBits p r_step N_ε B_c K)
    (positiveHeightMixingSchedule r_step N_ε B_c K)
  exact ⟨h3.1, h3.2.1, h34, h45, h3.2.2, h3.2.2.trans h34,
    (h3.2.2.trans h34).trans h45⟩

/-- Six-level execution ledger hierarchy instantiated at the closed-form logarithmic schedules
`k := registeredScanLogCountPrecision p r_step N_ε B_c B_M K`,
`b := registeredScanLogAngleBits p r_step N_ε B_c K`, and
`j := positiveHeightMixingSchedule r_step N_ε B_c K`:
`actual ≤ prim_log ≤ univ_log ≤ poly_log ≤ asymp_log ≤ bivar_log`. -/
theorem logarithmic_six_level_ledger_hierarchy
    {n κ m B R J p : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (hB : 0 < B) (hcap : R + J = p + 1)
    (C_init C_loop r_step N_ε B_c B_M K : ℕ)
    {k₀ totalSteps : ℕ} {ev₀ evFinal st₀ stFinal}
    {fbs : List (Option (Fin 2))} {ψ tr}
    (h₀ : FirstEvent
      (partialCleanupWordFromTables κ
        (synthImageTable G m R) (synthImageBlock G m R)
        (synthPreimageTable m R J lookup) (synthPreimageBlock m R J lookup)
        (synthProbTable D R B) (synthProbBlock D R B)
        (synthRatioTable D m B) (synthRatioBlock D m B)
        (registeredScanLogCountPrecision p r_step N_ε B_c B_M K) hB hcap
        (registeredScanLogAngleBits p r_step N_ε B_c K)
        (pos_registeredScanLogAngleBits p r_step N_ε B_c K)
        (matches_synthImageTable G m R)
        (matches_synthPreimageTable m R J lookup)
        (matches_synthProbTable D R B)
        (matches_synthRatioTable D m B))
      (GrandObserved.seedWires
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock m R J lookup) (synthProbBlock D R B)
            (synthRatioBlock D m B)
            (registeredScanLogCountPrecision p r_step N_ε B_c B_M K) hB hcap)
          (registeredScanLogAngleBits p r_step N_ε B_c K)
          (pos_registeredScanLogAngleBits p r_step N_ε B_c K) hcap
          (synthPreimageBlock m R J lookup).nodes
          (GrandDAGScan.block (synthImageBlock G m R) (synthPreimageBlock m R J lookup)).nodes))
      (GrandReturned.swapWord
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock m R J lookup) (synthProbBlock D R B)
            (synthRatioBlock D m B)
            (registeredScanLogCountPrecision p r_step N_ε B_c B_M K) hB hcap)
          (registeredScanLogAngleBits p r_step N_ε B_c K)
          (pos_registeredScanLogAngleBits p r_step N_ε B_c K) hcap
          (synthPreimageBlock m R J lookup).nodes
          (GrandDAGScan.block (synthImageBlock G m R) (synthPreimageBlock m R J lookup)).nodes))
      [.repeat (positiveHeightMixingSchedule r_step N_ε B_c K)] k₀ ev₀ st₀)
    (htr : ExternalTranscript
      (partialCleanupWordFromTables κ
        (synthImageTable G m R) (synthImageBlock G m R)
        (synthPreimageTable m R J lookup) (synthPreimageBlock m R J lookup)
        (synthProbTable D R B) (synthProbBlock D R B)
        (synthRatioTable D m B) (synthRatioBlock D m B)
        (registeredScanLogCountPrecision p r_step N_ε B_c B_M K) hB hcap
        (registeredScanLogAngleBits p r_step N_ε B_c K)
        (pos_registeredScanLogAngleBits p r_step N_ε B_c K)
        (matches_synthImageTable G m R)
        (matches_synthPreimageTable m R J lookup)
        (matches_synthProbTable D R B)
        (matches_synthRatioTable D m B))
      (GrandObserved.seedWires
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock m R J lookup) (synthProbBlock D R B)
            (synthRatioBlock D m B)
            (registeredScanLogCountPrecision p r_step N_ε B_c B_M K) hB hcap)
          (registeredScanLogAngleBits p r_step N_ε B_c K)
          (pos_registeredScanLogAngleBits p r_step N_ε B_c K) hcap
          (synthPreimageBlock m R J lookup).nodes
          (GrandDAGScan.block (synthImageBlock G m R) (synthPreimageBlock m R J lookup)).nodes))
      (GrandReturned.swapWord
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock m R J lookup) (synthProbBlock D R B)
            (synthRatioBlock D m B)
            (registeredScanLogCountPrecision p r_step N_ε B_c B_M K) hB hcap)
          (registeredScanLogAngleBits p r_step N_ε B_c K)
          (pos_registeredScanLogAngleBits p r_step N_ε B_c K) hcap
          (synthPreimageBlock m R J lookup).nodes
          (GrandDAGScan.block (synthImageBlock G m R) (synthPreimageBlock m R J lookup)).nodes))
      ev₀ st₀ fbs totalSteps evFinal stFinal)
    (htrace : tr ∈ observedTraces 1
      (repeatedProgramFromTables κ
        (synthImageTable G m R) (synthImageBlock G m R)
        (synthPreimageTable m R J lookup) (synthPreimageBlock m R J lookup)
        (synthProbTable D R B) (synthProbBlock D R B)
        (synthRatioTable D m B) (synthRatioBlock D m B)
        (registeredScanLogCountPrecision p r_step N_ε B_c B_M K) hB hcap
        (registeredScanLogAngleBits p r_step N_ε B_c K)
        (pos_registeredScanLogAngleBits p r_step N_ε B_c K)
        (matches_synthImageTable G m R)
        (matches_synthPreimageTable m R J lookup)
        (matches_synthProbTable D R B)
        (matches_synthRatioTable D m B)
        (positiveHeightMixingSchedule r_step N_ε B_c K)) ψ) :
    let k := registeredScanLogCountPrecision p r_step N_ε B_c B_M K
    let b := registeredScanLogAngleBits p r_step N_ε B_c K
    let hb := pos_registeredScanLogAngleBits p r_step N_ε B_c K
    let j := positiveHeightMixingSchedule r_step N_ε B_c K
    let imageT := synthImageTable G m R
    let image := synthImageBlock G m R
    let preT := synthPreimageTable m R J lookup
    let pre := synthPreimageBlock m R J lookup
    let probT := synthProbTable D R B
    let prob := synthProbBlock D R B
    let ratioT := synthRatioTable D m B
    let ratio := synthRatioBlock D m B
    let himage := matches_synthImageTable G m R
    let hpre := matches_synthPreimageTable m R J lookup
    let hprob := matches_synthProbTable D R B
    let hratio := matches_synthRatioTable D m B
    let actual := actualExecutionLedger κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr
    let prim_log := logarithmicPrimitiveEnvelope m B R J G lookup D
      C_init C_loop p r_step N_ε B_c B_M K
    let univ_log := logarithmicUniversalEnvelope m B R J
      C_init C_loop p r_step N_ε B_c B_M K
    let poly_log := logarithmicExecutionPolyEnvelope m B R J
      C_init C_loop p r_step N_ε B_c B_M K
    let asymp_log := logarithmicAsymptoticEnvelope m B R J
      C_init C_loop p r_step N_ε B_c B_M K
    let bivar_log := logarithmicBivariateEnvelope m B R J
      C_init C_loop p r_step N_ε B_c B_M K
    actual.Le prim_log ∧
    prim_log.Le univ_log ∧
    univ_log.Le poly_log ∧
    poly_log.Le asymp_log ∧
    asymp_log.Le bivar_log ∧
    actual.Le poly_log ∧
    actual.Le asymp_log ∧
    actual.Le bivar_log :=
  master_six_level_ledger_hierarchy G lookup D
    (registeredScanLogCountPrecision p r_step N_ε B_c B_M K) hB hcap
    (registeredScanLogAngleBits p r_step N_ε B_c K)
    (pos_registeredScanLogAngleBits p r_step N_ε B_c K)
    C_init C_loop (positiveHeightMixingSchedule r_step N_ε B_c K)
    h₀ htr htrace

/-! ## Part 2: Unified Parameter-Free Asymptotic-Degree Positive-Height Master Endpoint (`g2_asymptotic_degree_positive_height_endpoint`) -/

/-- Unified parameter-free asymptotic-degree positive-height G2 master endpoint:
extends `g2_logarithmic_positive_height_master_endpoint` with the full six-level execution
complexity chain `actual ≤ prim_log ≤ univ_log ≤ env_log ≤ asymp_log ≤ bivar_log`,
bounded raw TM0 transcript execution (`Runs M_init`, `Runs ML`, `ExternalTranscriptRunsBounded`,
`DenoteUnfolds`) bounded by `env_log`, `asymp_log`, and `bivar_log`, and end-to-end physical
half-trace distance `≤ (1 / 2 : ℝ) ^ K`. -/
theorem g2_asymptotic_degree_positive_height_endpoint :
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
        (hB : 0 < B) (hcap : R + J = p + 1)
        (_hp : ∀ r : Fin κ, 0 < (D.probability r).2)
        (_hd : ∀ x a : Fin n, 0 < (D.ratio x a).2)
        (C ep er : ℝ) (_hC0 : 0 ≤ C) (_hep : 0 ≤ ep) (_her : 0 ≤ er)
        (_hC : ∀ x a : Fin n, π.prob x / π.prob a ≤ C)
        (_hpe : ∀ r : Fin κ, |D.probabilityValue r - G.probability r| ≤ ep)
        (_hre : ∀ x a : Fin n, |D.ratioValue x a - π.prob x / π.prob a| ≤ er)
        (r_step N_ε B_c B_M K : ℕ) (_hr_step : 1 ≤ r_step)
        (γ c : ℝ) (_hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1)
        (_hN_ε : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
        (_hc0 : 0 ≤ c) (_hcB : c ≤ (2 : ℝ) ^ B_c)
        (_hmass : ∀ x : Fin n, 1 ≤ c * π.prob x)
        (_hstep_r : ∀ x y : Fin n, x ≠ y → SourcePair.survival S r_step x y ≤ 1 - γ)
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
        (ρ : Operator n) (_hρ : IsDensityOperator ρ),
        let j := positiveHeightMixingSchedule r_step N_ε B_c K
        let q := quantitativeMixingSteps N_ε B_c (K + 1)
        let k := registeredScanLogCountPrecision p r_step N_ε B_c B_M K
        let b := registeredScanLogAngleBits p r_step N_ε B_c K
        let hb := pos_registeredScanLogAngleBits p r_step N_ε B_c K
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
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes
          (GrandDAGScan.block image pre).nodes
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
        let U_log := logarithmicHostScalePoly m B R J p r_step N_ε B_c B_M K
        let U_bivar := bivariateHostScaleBound m B R J k b j
        let c_roll := fullSourceRollingCost imageT preT probT ratioT k b
        let prim_log := logarithmicPrimitiveEnvelope m B R J G P.lookup D C_init C_loop p r_step N_ε B_c B_M K
        let univ_log := logarithmicUniversalEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K
        let env_log := logarithmicExecutionPolyEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K
        let asymp_log := logarithmicAsymptoticEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K
        let bivar_log := logarithmicBivariateEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K
        -- (1) Schedule, shared-rational compilation precision bridge, field recovery & TableBlock.toData lowering
        (j = N_ε * (B_c + 2 * (K + 1)) * r_step ∧
          1 ≤ j ∧
          2 ≤ b ∧
          multiStepTrajectoryCompilationPrecision r_step N_ε B_c B_M K ≤ k ∧
          (j : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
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
        -- (2) Five-level envelope chain, host scale, rolling cost, width, gate & budget bounds
        (prim_log.Le univ_log ∧
          univ_log.Le env_log ∧
          env_log.Le asymp_log ∧
          asymp_log.Le bivar_log ∧
          U ≤ U_log ∧
          U_log ≤ U_bivar ∧
          c_roll.workSteps ≤ 20000 * U_log ^ 4 ∧
          c_roll.bitTraffic ≤ 51200200000 * U_log ^ 8 ∧
          c_roll.peakLiveBits ≤ 12300000000000 * U_log ^ 8 ∧
          L ≤ asymp_log.layoutWidth ∧
          W'.length ≤ asymp_log.wordGates ∧
          B_loop ≤ asymp_log.driverLoopBudgetBits ∧
          B_emit ≤ asymp_log.initialEmitBudgetBits) ∧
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
        -- (4) Full 6-level execution complexity chain & raw TM0 transcript execution bounded by env_log, asymp_log, and bivar_log
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr,
          RegisteredScanDriverLoopTrace.FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
          ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
          tr ∈ observedTraces 1 prog ψ →
          let actual := actualExecutionLedger κ imageT image preT pre probT prob ratioT ratio
            k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr
          actual.Le prim_log ∧
          prim_log.Le univ_log ∧
          univ_log.Le env_log ∧
          env_log.Le asymp_log ∧
          asymp_log.Le bivar_log ∧
          actual.Le env_log ∧
          actual.Le asymp_log ∧
          actual.Le bivar_log ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            env_log.initialEmitTM0Steps env_log.initialEmitTM0Steps ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            asymp_log.initialEmitTM0Steps asymp_log.initialEmitTM0Steps ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            bivar_log.initialEmitTM0Steps bivar_log.initialEmitTM0Steps ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * env_log.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * env_log.driverLoopBudgetBits ^ 3) ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * asymp_log.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * asymp_log.driverLoopBudgetBits ^ 3) ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * bivar_log.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * bivar_log.driverLoopBudgetBits ^ 3) ∧
          ExternalTranscriptRunsBounded MG MM C_loop env_log.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          ExternalTranscriptRunsBounded MG MM C_loop asymp_log.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          ExternalTranscriptRunsBounded MG MM C_loop bivar_log.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          RegisteredScanControllerStorage.Shape W' ws V j stFinal ∧
          eventStateDenote W' ws V ev₀ st₀ = prog ∧
          DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal) ∧
          k₀ + totalSteps + stateBudget W' ws V stFinal ≤ stateBudget W' ws V (initial j) ∧
          k₀ + totalSteps ≤ asymp_log.transcriptControllerSteps ∧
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
            tr.gates ≤ env_log.quantumGates ∧
            tr.gates ≤ asymp_log.quantumGates ∧
            tr.gates ≤ bivar_log.quantumGates ∧
            tr.measurements ≤ env_log.quantumMeasurements ∧
            tr.measurements ≤ asymp_log.quantumMeasurements ∧
            tr.measurements ≤ bivar_log.quantumMeasurements) ∧
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, hLog⟩ :=
    g2_logarithmic_positive_height_master_endpoint
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, ?_⟩
  intro m B R J p n κ S G π P D hN hR hprob_lt hratio_lt
    hB hcap hp hd C ep er hC0 hep her hC hpe hre
    r_step N_ε B_c B_M K hr_step γ c hγ0 hγ1 hN_ε hc0 hcB hmass hstep_r
    hepb herb ρ hρ
  dsimp only
  let j := positiveHeightMixingSchedule r_step N_ε B_c K
  let k := registeredScanLogCountPrecision p r_step N_ε B_c B_M K
  let b := registeredScanLogAngleBits p r_step N_ε B_c K
  have h5chain := logarithmic_envelope_five_level_chain (m := m) (B := B) G P.lookup D hcap
    C_init C_loop r_step N_ε B_c B_M K
  dsimp only at h5chain
  obtain ⟨h12, h23, h34, h45, _⟩ := h5chain
  have hU_bivar := cardinalityHostScalePoly_le_bivariate m B R J k b j
  have hInst := hLog G π P D hN hR hprob_lt hratio_lt
    hB hcap hp hd C ep er hC0 hep her hC hpe hre
    r_step N_ε B_c B_M K hr_step γ c hγ0 hγ1 hN_ε hc0 hcB hmass hstep_r
    hepb herb ρ hρ
  dsimp only at hInst
  obtain ⟨h1,
    ⟨_, _, hU_le, _, hwork, htraff, hpeak, hL_env, hW_env, hBloop_env, hBemit_env, _⟩,
    hInit, hTrans, ⟨hwf, htraces, hY_dens, hY_err⟩⟩ := hInst
  refine ⟨h1,
    ⟨h12, h23, h34, h45, hU_le, hU_bivar, hwork, htraff, hpeak,
      hL_env.trans h34.2.2.1,
      hW_env.trans h34.2.2.2.1,
      hBloop_env.trans h34.2.2.2.2.2.1,
      hBemit_env.trans h34.2.2.2.2.1⟩,
    hInit, ?_, ⟨hwf, ?_, hY_dens, hY_err⟩⟩
  · intro k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace
    have h6 := logarithmic_six_level_ledger_hierarchy G P.lookup D hB hcap
      C_init C_loop r_step N_ε B_c B_M K h₀ htr htrace
    dsimp only at h6
    obtain ⟨_, hRunInit, hRunML, hTrB, hShape, hev₀, hunf, hstBud, hsteps_env, hexecRep⟩ :=
      hTrans k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace
    have hInit_asymp := h34.2.2.2.2.2.2.1
    have hInit_bivar := h45.2.2.2.2.2.2.1
    have hLoop_asymp := h34.2.2.2.2.2.1
    have hLoop_bivar := h45.2.2.2.2.2.1
    have hML_asymp := Nat.mul_le_mul_left (C_loop * k₀) (Nat.pow_le_pow_left hLoop_asymp 3)
    have hML_bivar := Nat.mul_le_mul_left (C_loop * k₀) (Nat.pow_le_pow_left hLoop_bivar 3)
    have hRunInit_asymp := runs_mono hRunInit hInit_asymp hInit_asymp
    have hRunInit_bivar := runs_mono hRunInit_asymp hInit_bivar hInit_bivar
    have hRunML_asymp := runs_mono hRunML hML_asymp hML_asymp
    have hRunML_bivar := runs_mono hRunML_asymp hML_bivar hML_bivar
    have hTrB_asymp :=
      GrandDAGUniversalHostAndTableSynthesis.ExternalTranscriptRunsBounded.mono hTrB hLoop_asymp
    have hTrB_bivar :=
      GrandDAGUniversalHostAndTableSynthesis.ExternalTranscriptRunsBounded.mono hTrB_asymp hLoop_bivar
    exact ⟨h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1,
      h6.2.2.2.2.2.1, h6.2.2.2.2.2.2.1, h6.2.2.2.2.2.2.2,
      hRunInit, hRunInit_asymp, hRunInit_bivar,
      hRunML, hRunML_asymp, hRunML_bivar,
      hTrB, hTrB_asymp, hTrB_bivar,
      hShape, hev₀, hunf, hstBud,
      hsteps_env.trans h34.2.2.2.2.2.2.2.1,
      hexecRep⟩
  · intro ψ tr htrace
    obtain ⟨hq_tr, hg_tr, hm_tr⟩ := htraces ψ tr htrace
    have hg_asymp := hg_tr.trans h34.2.2.2.2.2.2.2.2.2.2.1
    have hg_bivar := hg_asymp.trans h45.2.2.2.2.2.2.2.2.2.2.1
    have hm_asymp := hm_tr.trans h34.2.2.2.2.2.2.2.2.2.2.2
    have hm_bivar := hm_asymp.trans h45.2.2.2.2.2.2.2.2.2.2.2
    exact ⟨hq_tr, hg_tr, hg_asymp, hg_bivar, hm_tr, hm_asymp, hm_bivar⟩

/-! ## Part 3: Canonical Asymptotic & Spectral Master Endpoints -/

/-- Unconditional asymptotic-degree and spectral-variance master endpoint for
`uniformCoalescingSource n`:
combines `uniformCoalescingSource_logarithmic_master_endpoint`, the full 6-level
univariate/bivariate degree hierarchy (`actual ≤ prim_log ≤ univ_log ≤ env_log ≤ asymp_log ≤ bivar_log`),
raw TM0 execution bounded by `env_log`, `asymp_log`, and `bivar_log`, `(1 / 2 : ℝ) ^ K`
physical half-trace distance, and the exact 1-step Dirichlet-variance identity
`dirichletForm_coalescingSource_eq_stationaryVariance`. -/
theorem uniformCoalescingSource_asymptotic_master_endpoint :
    ∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop ∧
      ∀ {n m B R J p : ℕ}
        (_hN : n + 1 ≤ 2 ^ m) (_hR : n + 1 ≤ 2 ^ R) (hJ : n + 1 ≤ 2 ^ J)
        (_hB_lt : n + 1 < 2 ^ B)
        (hB : 0 < B) (hcap : R + J = p + 1)
        (B_c B_M K : ℕ) (_hcB : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ B_c)
        (ρ : Operator (n + 1)) (_hρ : IsDensityOperator ρ),
        let G := uniformCoalescingGrandRep n
        let π := uniformCoalescingLaw n
        let P := coalescingWeightedSlots n J hJ
        let D := uniformCoalescingFields n
        let j := positiveHeightMixingSchedule 1 1 B_c K
        let k := registeredScanLogCountPrecision p 1 1 B_c B_M K
        let b := registeredScanLogAngleBits p 1 1 B_c K
        let hb := pos_registeredScanLogAngleBits p 1 1 B_c K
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
        let g := RegisteredScanSourceBank.leafArray (n + 1) pre prob ratio k hB hcap
        let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes
          (GrandDAGScan.block image pre).nodes
        let W' := partialCleanupWordFromTables (n + 1) imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let ws := GrandObserved.seedWires e
        let V := GrandReturned.swapWord e
        let prog := RegisteredScan.repeatedProgramFromTables
          (n + 1) imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let ch := RegisteredScan.repeatedChannelFromTables
          (n + 1) imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let I := RegisteredScanObserved.inputFrame g image pre b hb (n + 1)
        let Y := ch.map (I * ρ * I.conjTranspose)
        let U_log := logarithmicHostScalePoly m B R J p 1 1 B_c B_M K
        let c_roll := fullSourceRollingCost imageT preT probT ratioT k b
        let prim_log := logarithmicPrimitiveEnvelope m B R J G P.lookup D C_init C_loop p 1 1 B_c B_M K
        let univ_log := logarithmicUniversalEnvelope m B R J C_init C_loop p 1 1 B_c B_M K
        let env_log := logarithmicExecutionPolyEnvelope m B R J C_init C_loop p 1 1 B_c B_M K
        let asymp_log := logarithmicAsymptoticEnvelope m B R J C_init C_loop p 1 1 B_c B_M K
        let bivar_log := logarithmicBivariateEnvelope m B R J C_init C_loop p 1 1 B_c B_M K
        (j = B_c + 2 * (K + 1) ∧
          multiStepTrajectoryCompilationPrecision 1 1 B_c B_M K ≤ k ∧
          (j : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
          GrandDAGCounts.fields (b := m) (B := B) (R := R) (n + 1) (n + 1) prob ratio = D ∧
          c_roll.workSteps ≤ 20000 * U_log ^ 4 ∧
          c_roll.bitTraffic ≤ 51200200000 * U_log ^ 8 ∧
          c_roll.peakLiveBits ≤ 12300000000000 * U_log ^ 8 ∧
          L ≤ asymp_log.layoutWidth ∧
          W'.length ≤ asymp_log.wordGates) ∧
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr,
          RegisteredScanDriverLoopTrace.FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
          ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
          tr ∈ observedTraces 1 prog ψ →
          let actual := actualExecutionLedger (n + 1) imageT image preT pre probT prob ratioT ratio
            k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr
          actual.Le prim_log ∧
          prim_log.Le univ_log ∧
          univ_log.Le env_log ∧
          env_log.Le asymp_log ∧
          asymp_log.Le bivar_log ∧
          actual.Le env_log ∧
          actual.Le asymp_log ∧
          actual.Le bivar_log ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            asymp_log.initialEmitTM0Steps asymp_log.initialEmitTM0Steps ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * asymp_log.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * asymp_log.driverLoopBudgetBits ^ 3) ∧
          ExternalTranscriptRunsBounded MG MM C_loop asymp_log.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal)) ∧
        (observedWellFormed prog ∧
          (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
            tr.queries = 0 ∧
            tr.gates ≤ asymp_log.quantumGates ∧
            tr.measurements ≤ asymp_log.quantumMeasurements) ∧
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε ∧
          ∀ f : Fin (n + 1) → ℝ,
            dirichletForm (uniformCoalescingSource n) π.prob f =
              stationaryVariance π.prob f) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, hLog⟩ :=
    uniformCoalescingSource_logarithmic_master_endpoint
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, ?_⟩
  intro n m B R J p hN hR hJ hB_lt hB hcap B_c B_M K hcB ρ hρ
  dsimp only
  let G := uniformCoalescingGrandRep n
  let P := coalescingWeightedSlots n J hJ
  let D := uniformCoalescingFields n
  have h5 := logarithmic_envelope_five_level_chain (m := m) (B := B) G P.lookup D hcap
    C_init C_loop 1 1 B_c B_M K
  dsimp only at h5
  obtain ⟨_, _, h34, _, _⟩ := h5
  have hInst := hLog hN hR hJ hB_lt hB hcap B_c B_M K hcB ρ hρ
  dsimp only at hInst
  obtain ⟨⟨hj_eq, hk_sh, hstep_err, hfields, _, _, _, _, hwork, htraff, hpeak, hL, hW⟩,
    hTrans, ⟨hwf, htraces, hY_dens, hY_err⟩⟩ := hInst
  refine ⟨⟨hj_eq, hk_sh, hstep_err, hfields, hwork, htraff, hpeak,
      hL.trans h34.2.2.1, hW.trans h34.2.2.2.1⟩,
    fun k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace => ?_,
    ⟨hwf, fun ψ tr htrace => ?_, hY_dens, hY_err,
      fun f => dirichletForm_coalescingSource_eq_stationaryVariance
        (uniformProb n) (uniformProb_pos n) (uniformProb_sum n) f⟩⟩
  · have h6 := logarithmic_six_level_ledger_hierarchy G P.lookup D hB hcap
      C_init C_loop 1 1 B_c B_M K h₀ htr htrace
    dsimp only at h6
    obtain ⟨_, hRunInit, hRunML, hTrB, hUnf⟩ :=
      hTrans k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace
    have hInit_asymp := h34.2.2.2.2.2.2.1
    have hLoop_asymp := h34.2.2.2.2.2.1
    have hML_asymp := Nat.mul_le_mul_left (C_loop * k₀) (Nat.pow_le_pow_left hLoop_asymp 3)
    exact ⟨h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1,
      h6.2.2.2.2.2.1, h6.2.2.2.2.2.2.1, h6.2.2.2.2.2.2.2,
      runs_mono hRunInit hInit_asymp hInit_asymp,
      runs_mono hRunML hML_asymp hML_asymp,
      GrandDAGUniversalHostAndTableSynthesis.ExternalTranscriptRunsBounded.mono hTrB hLoop_asymp,
      hUnf⟩
  · obtain ⟨hq_tr, hg_tr, hm_tr⟩ := htraces ψ tr htrace
    exact ⟨hq_tr,
      hg_tr.trans h34.2.2.2.2.2.2.2.2.2.2.1,
      hm_tr.trans h34.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Unconditional asymptotic-degree, Poincaré, Markov variance-contraction, and pure-phase
Frobenius decay master endpoint for `swapRefreshSource3 num den hnum hle`:
combines `swapRefreshSource3_logarithmic_master_endpoint`, the full 6-level univariate/bivariate
degree hierarchy (`actual ≤ prim_log ≤ univ_log ≤ env_log ≤ asymp_log ≤ bivar_log`),
raw TM0 execution bounded by `asymp_log`, `(1 / 2 : ℝ) ^ K` physical half-trace distance,
the unconditional Poincaré inequality `poincare_inequality_refreshSource`,
$(1 - \text{num}/\text{den})^{2t}$ Markov variance contraction
`stationaryVariance_iterKernelAct_refreshSource_le`, and zero-mean pure-phase Frobenius norm
squared decay `refreshSource_phase_iterate_frobenius_sq_re_of_sum_zero`. -/
theorem swapRefreshSource3_asymptotic_and_poincare_master_endpoint :
    ∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop ∧
      ∀ {m B R J p num den B_M K : ℕ}
        (hnum : 0 < num) (hle : num ≤ den)
        (_hm : 2 ≤ m) (_hR3 : 3 ≤ R) (hJ2 : 2 ≤ J)
        (_hB_lt : 3 * den < 2 ^ B)
        (hB : 0 < B) (hcap : R + J = p + 1)
        (ρ : Operator 3) (_hρ : IsDensityOperator ρ),
        let hJ : 3 ≤ 2 ^ J :=
          (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hJ2)
        let S_ref := swapRefreshSource3 num den hnum hle
        let G := swapRefreshGrandRep3 num den hnum hle
        let π := swapRefreshLaw3 num den hnum hle
        let P := swapRefreshWeightedSlots3 num den hnum hle hJ
        let D := swapRefreshFields3 num den
        let α := (num : ℝ) / (den : ℝ)
        let j := positiveHeightMixingSchedule 1 den 2 K
        let k := registeredScanLogCountPrecision p 1 den 2 B_M K
        let b := registeredScanLogAngleBits p 1 den 2 K
        let hb := pos_registeredScanLogAngleBits p 1 den 2 K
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
        let g := RegisteredScanSourceBank.leafArray (3 + 3) pre prob ratio k hB hcap
        let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes
          (GrandDAGScan.block image pre).nodes
        let W' := partialCleanupWordFromTables (3 + 3) imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let ws := GrandObserved.seedWires e
        let V := GrandReturned.swapWord e
        let prog := RegisteredScan.repeatedProgramFromTables
          (3 + 3) imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let ch := RegisteredScan.repeatedChannelFromTables
          (3 + 3) imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let I := RegisteredScanObserved.inputFrame g image pre b hb 3
        let Y := ch.map (I * ρ * I.conjTranspose)
        let U_log := logarithmicHostScalePoly m B R J p 1 den 2 B_M K
        let c_roll := fullSourceRollingCost imageT preT probT ratioT k b
        let prim_log := logarithmicPrimitiveEnvelope m B R J G P.lookup D C_init C_loop p 1 den 2 B_M K
        let univ_log := logarithmicUniversalEnvelope m B R J C_init C_loop p 1 den 2 B_M K
        let env_log := logarithmicExecutionPolyEnvelope m B R J C_init C_loop p 1 den 2 B_M K
        let asymp_log := logarithmicAsymptoticEnvelope m B R J C_init C_loop p 1 den 2 B_M K
        let bivar_log := logarithmicBivariateEnvelope m B R J C_init C_loop p 1 den 2 B_M K
        (j = den * (2 + 2 * (K + 1)) ∧
          multiStepTrajectoryCompilationPrecision 1 den 2 B_M K ≤ k ∧
          (j : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
          GrandDAGCounts.fields (b := m) (B := B) (R := R) 3 (3 + 3) prob ratio = D ∧
          c_roll.workSteps ≤ 20000 * U_log ^ 4 ∧
          c_roll.bitTraffic ≤ 51200200000 * U_log ^ 8 ∧
          c_roll.peakLiveBits ≤ 12300000000000 * U_log ^ 8 ∧
          L ≤ asymp_log.layoutWidth ∧
          W'.length ≤ asymp_log.wordGates) ∧
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr,
          RegisteredScanDriverLoopTrace.FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
          ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
          tr ∈ observedTraces 1 prog ψ →
          let actual := actualExecutionLedger (3 + 3) imageT image preT pre probT prob ratioT ratio
            k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr
          actual.Le prim_log ∧
          prim_log.Le univ_log ∧
          univ_log.Le env_log ∧
          env_log.Le asymp_log ∧
          asymp_log.Le bivar_log ∧
          actual.Le env_log ∧
          actual.Le asymp_log ∧
          actual.Le bivar_log ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            asymp_log.initialEmitTM0Steps asymp_log.initialEmitTM0Steps ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * asymp_log.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * asymp_log.driverLoopBudgetBits ^ 3) ∧
          ExternalTranscriptRunsBounded MG MM C_loop asymp_log.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal)) ∧
        (observedWellFormed prog ∧
          (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
            tr.queries = 0 ∧
            tr.gates ≤ asymp_log.quantumGates ∧
            tr.measurements ≤ asymp_log.quantumMeasurements) ∧
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε ∧
          (∀ f : Fin 3 → ℝ,
            α * stationaryVariance swapLaw3.prob f ≤ dirichletForm S_ref swapLaw3.prob f) ∧
          (∀ (t : ℕ) (f : Fin 3 → ℝ),
            stationaryVariance swapLaw3.prob (iterKernelAct S_ref t f) ≤
              (1 - α) ^ (2 * t) * stationaryVariance swapLaw3.prob f) ∧
          (∀ (z : Fin 3 → ℂ), UnitPhases z →
            ∑ x : Fin 3, (swapLaw3.prob x : ℂ) * z x = 0 →
            weightedLift swapSource3 swapLaw3 (phaseProjector swapLaw3 z) =
              phaseProjector swapLaw3 z →
            ∀ t : ℕ,
              (Matrix.trace
                ((((weightedLift S_ref π)^[t]) (phaseProjector swapLaw3 z) -
                    sourceTarget π).conjTranspose *
                  (((weightedLift S_ref π)^[t]) (phaseProjector swapLaw3 z) -
                    sourceTarget π))).re =
                2 * (1 - α) ^ (2 * t))) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, hLog⟩ :=
    swapRefreshSource3_logarithmic_master_endpoint
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, ?_⟩
  intro m B R J p num den B_M K hnum hle hm hR3 hJ2 hB_lt hB hcap ρ hρ
  dsimp only
  let hJ : 3 ≤ 2 ^ J :=
    (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hJ2)
  let G := swapRefreshGrandRep3 num den hnum hle
  let P := swapRefreshWeightedSlots3 num den hnum hle hJ
  let D := swapRefreshFields3 num den
  have h5 := logarithmic_envelope_five_level_chain (m := m) (B := B) G P.lookup D hcap
    C_init C_loop 1 den 2 B_M K
  dsimp only at h5
  obtain ⟨_, _, h34, _, _⟩ := h5
  have hInst := hLog (B_M := B_M) (K := K) hnum hle hm hR3 hJ2 hB_lt hB hcap ρ hρ
  dsimp only at hInst
  obtain ⟨⟨hj_eq, hk_sh, hstep_err, hfields, _, _, _, _, hwork, htraff, hpeak, hL, hW⟩,
    hTrans, ⟨hwf, htraces, hY_dens, hY_err⟩⟩ := hInst
  refine ⟨⟨hj_eq, hk_sh, hstep_err, hfields, hwork, htraff, hpeak,
      hL.trans h34.2.2.1, hW.trans h34.2.2.2.1⟩,
    fun k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace => ?_,
    ⟨hwf, fun ψ tr htrace => ?_, hY_dens, hY_err,
      fun f => poincare_inequality_refreshSource swapSource3 swapLaw3
        ((num : ℝ) / (den : ℝ)) (rat_div_nonneg num den) (rat_div_le_one num den hle) f,
      fun t f => stationaryVariance_iterKernelAct_refreshSource_le swapSource3 swapLaw3
        ((num : ℝ) / (den : ℝ)) (rat_div_nonneg num den) (rat_div_le_one num den hle) t f,
      fun z hz hmean hphase t =>
        refreshSource_phase_iterate_frobenius_sq_re_of_sum_zero swapSource3 swapLaw3
          ((num : ℝ) / (den : ℝ)) (rat_div_nonneg num den) (rat_div_le_one num den hle)
          hz hmean hphase t⟩⟩
  · have h6 := logarithmic_six_level_ledger_hierarchy G P.lookup D hB hcap
      C_init C_loop 1 den 2 B_M K h₀ htr htrace
    dsimp only at h6
    obtain ⟨_, hRunInit, hRunML, hTrB, hUnf⟩ :=
      hTrans k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace
    have hInit_asymp := h34.2.2.2.2.2.2.1
    have hLoop_asymp := h34.2.2.2.2.2.1
    have hML_asymp := Nat.mul_le_mul_left (C_loop * k₀) (Nat.pow_le_pow_left hLoop_asymp 3)
    exact ⟨h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1,
      h6.2.2.2.2.2.1, h6.2.2.2.2.2.2.1, h6.2.2.2.2.2.2.2,
      runs_mono hRunInit hInit_asymp hInit_asymp,
      runs_mono hRunML hML_asymp hML_asymp,
      GrandDAGUniversalHostAndTableSynthesis.ExternalTranscriptRunsBounded.mono hTrB hLoop_asymp,
      hUnf⟩
  · obtain ⟨hq_tr, hg_tr, hm_tr⟩ := htraces ψ tr htrace
    exact ⟨hq_tr,
      hg_tr.trans h34.2.2.2.2.2.2.2.2.2.2.1,
      hm_tr.trans h34.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ## Part 4: Flagship Four-Pillar G2 Master Synthesis (`g2_complete_four_pillar_master_synthesis`) -/

/-- Flagship four-pillar G2 master synthesis theorem uniting:
- **Pillar I (`H = 0`)**: Height-zero singleton cardinality-polynomial and multi-step Doeblin
  precision regime (`g2_complete_height_zero_cardinality_and_precision_endpoint`),
- **Pillar II (`H > 0`)**: Positive-height parameter-free logarithmic and six-level
  univariate/bivariate degree-bounded registered-scan regime
  (`g2_asymptotic_degree_positive_height_endpoint`),
- **Pillar III (Shared Rational Bank KMS & Hilbert–Schmidt Trajectory)**: Shared-register
  rational multi-step compiled trajectory with KMS diagonal symmetry, Hilbert–Schmidt
  inner-product approximation, and `(1 / 2 : ℝ) ^ K` physical half-trace distance,
- **Pillar IV (Spectral Contraction, Variance, Poincaré & Phase Decay)**: Classical Markov
  variance contraction, Poincaré spectral inequality, and quantum phase Frobenius norm
  squared decay. -/
theorem g2_complete_four_pillar_master_synthesis :
    -- Pillar I (H = 0): Height-zero singleton cardinality-polynomial & multi-step Doeblin regime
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
    -- Pillar II (H > 0): Parameter-free logarithmic & six-level univariate/bivariate degree registered scan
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
        (hB : 0 < B) (hcap : R + J = p + 1)
        (_hp : ∀ r : Fin κ, 0 < (D.probability r).2)
        (_hd : ∀ x a : Fin n, 0 < (D.ratio x a).2)
        (C ep er : ℝ) (_hC0 : 0 ≤ C) (_hep : 0 ≤ ep) (_her : 0 ≤ er)
        (_hC : ∀ x a : Fin n, π.prob x / π.prob a ≤ C)
        (_hpe : ∀ r : Fin κ, |D.probabilityValue r - G.probability r| ≤ ep)
        (_hre : ∀ x a : Fin n, |D.ratioValue x a - π.prob x / π.prob a| ≤ er)
        (r_step N_ε B_c B_M K : ℕ) (_hr_step : 1 ≤ r_step)
        (γ c : ℝ) (_hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1)
        (_hN_ε : (1 : ℝ) ≤ (N_ε : ℝ) * γ) (_hc0 : 0 ≤ c) (_hcB : c ≤ (2 : ℝ) ^ B_c)
        (_hmass : ∀ x : Fin n, 1 ≤ c * π.prob x)
        (_hstep_r : ∀ x y : Fin n, x ≠ y → SourcePair.survival S r_step x y ≤ 1 - γ)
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
        (ρ : Operator n) (_hρ : IsDensityOperator ρ),
        let j := positiveHeightMixingSchedule r_step N_ε B_c K
        let k := registeredScanLogCountPrecision p r_step N_ε B_c B_M K
        let b := registeredScanLogAngleBits p r_step N_ε B_c K
        let hb := pos_registeredScanLogAngleBits p r_step N_ε B_c K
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
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes
          (GrandDAGScan.block image pre).nodes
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
        let U_log := logarithmicHostScalePoly m B R J p r_step N_ε B_c B_M K
        let c_roll := fullSourceRollingCost imageT preT probT ratioT k b
        let prim_log := logarithmicPrimitiveEnvelope m B R J G P.lookup D C_init C_loop p r_step N_ε B_c B_M K
        let univ_log := logarithmicUniversalEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K
        let env_log := logarithmicExecutionPolyEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K
        let asymp_log := logarithmicAsymptoticEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K
        let bivar_log := logarithmicBivariateEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K
        c_roll.workSteps ≤ 20000 * U_log ^ 4 ∧
        c_roll.bitTraffic ≤ 51200200000 * U_log ^ 8 ∧
        c_roll.peakLiveBits ≤ 12300000000000 * U_log ^ 8 ∧
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr,
          RegisteredScanDriverLoopTrace.FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
          ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
          tr ∈ observedTraces 1 prog ψ →
          let actual := actualExecutionLedger κ imageT image preT pre probT prob ratioT ratio
            k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr
          actual.Le prim_log ∧
          prim_log.Le univ_log ∧
          univ_log.Le env_log ∧
          env_log.Le asymp_log ∧
          asymp_log.Le bivar_log ∧
          actual.Le env_log ∧
          actual.Le asymp_log ∧
          actual.Le bivar_log ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            asymp_log.initialEmitTM0Steps asymp_log.initialEmitTM0Steps ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * asymp_log.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * asymp_log.driverLoopBudgetBits ^ 3) ∧
          ExternalTranscriptRunsBounded MG MM C_loop asymp_log.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal) ∧
        IsDensityOperator Y ∧
        Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ (1 / 2 : ℝ) ^ K) ∧
    -- Pillar III: Shared-register rational multi-step trajectory with KMS diagonal symmetry,
    -- Hilbert-Schmidt inner-product approximation, and (1 / 2) ^ K physical half-trace distance
    ((∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
        (_hDB : S.DetailedBalanced π.prob) {t B_M K k : ℕ}
        (_hk : trajectoryCompilationPrecision t B_M K ≤ k)
        (Ψ_t : Operator n → Operator n) (δ_t : ℝ)
        (_hδ_t : δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))))
        (a x : Fin n)
        (_hx : ‖(Ψ_t (Matrix.single x x (1 : ℂ)) -
            ((weightedLift S π)^[t]) (Matrix.single x x (1 : ℂ))) a a‖ ≤ δ_t)
        (_ha : ‖(Ψ_t (Matrix.single a a (1 : ℂ)) -
            ((weightedLift S π)^[t]) (Matrix.single a a (1 : ℂ))) x x‖ ≤ δ_t),
        ‖(π.prob x : ℂ) * Ψ_t (Matrix.single x x (1 : ℂ)) a a -
          (π.prob a : ℂ) * Ψ_t (Matrix.single a a (1 : ℂ)) x x‖ ≤
          (‖(π.prob x : ℂ)‖ + ‖(π.prob a : ℂ)‖) * (1 / 2 : ℝ) ^ (K + 1)) ∧
      (∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
        (_hAR : S.AmplitudeReversible π.prob) (t : ℕ)
        (Ψ_t : Operator n → Operator n) (A B : Operator n),
        ‖Matrix.trace (A.conjTranspose * Ψ_t B) -
            Matrix.trace ((Ψ_t A).conjTranspose * B)‖ ≤
          ‖Matrix.trace (A.conjTranspose * (Ψ_t B - ((weightedLift S π)^[t]) B))‖ +
            ‖Matrix.trace ((Ψ_t A - ((weightedLift S π)^[t]) A).conjTranspose * B)‖) ∧
      (∀ {n D_dim : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
        (_hCP : CompletelyPositive (weightedMap S π))
        (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
        (_hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
        (_hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
        (p r_step N_ε B_c B_M K : ℕ)
        (T : RoundedTargets n)
        (_hT : compileTargets n C P (registeredScanLogCountPrecision p r_step N_ε B_c B_M K) = some T)
        (s q : ℕ)
        (_hq : sharedFullBankSelectorBits n T.registerBits
          (registeredScanLogCountPrecision p r_step N_ε B_c B_M K) ≤ q)
        (_hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q) (_hn_s : n ≤ 2 ^ s)
        (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
        (_hchk : ∀ x : Fin n,
          compileCheckedBlock T (registeredScanLogCountPrecision p r_step N_ε B_c B_M K) x =
            some (checked x))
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
        (_hδ_step :
          δ_step ≤
            (2 : ℝ) ^ B_M *
              (1 / (2 : ℝ) ^ (registeredScanLogCountPrecision p r_step N_ε B_c B_M K + 2))),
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
          (1 / 2 : ℝ) ^ K)) ∧
    -- Pillar IV: Classical Markov variance contraction, Poincare inequality & phase Frobenius decay
    (∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
      (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1),
      let S_ref := refreshSource S π α hα0 hα1
      let π_ref := refreshLaw S π α hα0 hα1
      (∀ f : Fin n → ℝ,
        dirichletForm S_ref π.prob f =
          (1 - α) * dirichletForm S π.prob f + α * stationaryVariance π.prob f) ∧
      (∀ f : Fin n → ℝ,
        α * stationaryVariance π.prob f ≤ dirichletForm S_ref π.prob f) ∧
      (∀ (t : ℕ) (f : Fin n → ℝ),
        stationaryVariance π.prob (iterKernelAct S_ref t f) ≤
          (1 - α) ^ (2 * t) * stationaryVariance π.prob f) ∧
      (∀ (z : Fin n → ℂ), UnitPhases z →
        ∑ x : Fin n, (π.prob x : ℂ) * z x = 0 →
        weightedLift S π (phaseProjector π z) = phaseProjector π z →
        ∀ m : ℕ,
          (Matrix.trace
            ((((weightedLift S_ref π_ref)^[m]) (phaseProjector π z) -
                sourceTarget π_ref).conjTranspose *
              (((weightedLift S_ref π_ref)^[m]) (phaseProjector π z) -
                sourceTarget π_ref))).re =
            2 * (1 - α) ^ (2 * m))) := by
  refine ⟨g2_logarithmic_three_regime_master_synthesis.1,
    ?_,
    ⟨fun S π hDB _ _ _ _ hk Ψ_t δ_t hδ_t a x hx ha =>
      iterated_channel_diagonal_kms_precision_budget S π hDB hk Ψ_t δ_t hδ_t a x hx ha,
     fun S π hAR t Ψ_t A B =>
      iterated_channel_hilbertSchmidt_approx S π hAR t Ψ_t A B,
     g2_logarithmic_three_regime_master_synthesis.2.2⟩,
    fun S π α hα0 hα1 => ?_⟩
  · obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
      hC_init, hC_loop, hAsymp⟩ :=
      g2_asymptotic_degree_positive_height_endpoint
    refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
      hC_init, hC_loop, ?_⟩
    intro m B R J p n κ S G π P D hN hR hprob_lt hratio_lt
      hB hcap hp hd C ep er hC0 hep her hC hpe hre
      r_step N_ε B_c B_M K hr_step γ c hγ0 hγ1 hN_ε hc0 hcB hmass hstep_r
      hepb herb ρ hρ
    have h2 := hAsymp G π P D hN hR hprob_lt hratio_lt
      hB hcap hp hd C ep er hC0 hep her hC hpe hre
      r_step N_ε B_c B_M K hr_step γ c hγ0 hγ1 hN_ε hc0 hcB hmass hstep_r
      hepb herb ρ hρ
    refine ⟨h2.2.1.2.2.2.2.2.2.1, h2.2.1.2.2.2.2.2.2.2.1, h2.2.1.2.2.2.2.2.2.2.2.1,
      ?_, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2⟩
    intro k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace
    obtain ⟨h12, h23, h34, h45, h56, h14, h15, h16,
      _, hRunInit_asymp, _, _, hRunML_asymp, _, _, hTrB_asymp, _⟩ :=
      h2.2.2.2.1 k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace
    exact ⟨h12, h23, h34, h45, h56, h14, h15, h16,
      hRunInit_asymp, hRunML_asymp, hTrB_asymp⟩
  · have h4 := general_spectral_contraction_and_variance_master_synthesis S π α hα0 hα1
    exact ⟨h4.1, h4.2.1, h4.2.2.1,
      fun z hz hmean hphase m =>
        refreshSource_phase_iterate_frobenius_sq_re_of_sum_zero S π α hα0 hα1 hz hmean hphase m⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis
  (logarithmicAsymptoticEnvelope
   logarithmicBivariateEnvelope
   g2_asymptotic_degree_positive_height_endpoint
   uniformCoalescingSource_asymptotic_master_endpoint
   swapRefreshSource3_asymptotic_and_poincare_master_endpoint
   g2_complete_four_pillar_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis
  (logarithmicAsymptoticEnvelope
   logarithmicBivariateEnvelope
   g2_asymptotic_degree_positive_height_endpoint
   uniformCoalescingSource_asymptotic_master_endpoint
   swapRefreshSource3_asymptotic_and_poincare_master_endpoint
   g2_complete_four_pillar_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis
  (logarithmicAsymptoticEnvelope
   logarithmicBivariateEnvelope
   g2_asymptotic_degree_positive_height_endpoint
   uniformCoalescingSource_asymptotic_master_endpoint
   swapRefreshSource3_asymptotic_and_poincare_master_endpoint
   g2_complete_four_pillar_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
