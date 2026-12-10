import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGAsymptoticDegreeSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGLogarithmicComplexitySynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanLogarithmicMasterSynthesis
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedHermitianSpectrum
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedStage.CertifiedHermitianSpectrum
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# Closed-Form Logarithmic-Schedule Degree Dominance & Six-Level Execution Hierarchy

This module unifies the single-parameter host-scale power-law envelope
(`asymptoticHostScaleEnvelope`) and bivariate degree envelope
(`bivariateExecutionDegreeEnvelope`) of `GrandDAGAsymptoticDegreeSynthesis` with the
closed-form logarithmic precision schedules (`registeredScanLogCountPrecision`,
`registeredScanLogAngleBits`, `positiveHeightMixingSchedule`) of
`GrandDAGLogarithmicComplexitySynthesis` and the master G2 endpoints of
`RegisteredScanLogarithmicMasterSynthesis`:

1. **Part 1 — Closed-Form Logarithmic Host-Scale & Bivariate Degree Envelopes + Monotonicity**
   (`asymptoticLogHostScaleEnvelope`, `bivariateLogHostScaleBound`,
   `bivariateLogDegreeEnvelope`, `bivariateHostScaleBound_mono`,
   `bivariateExecutionDegreeEnvelope_mono`, `asymptoticLogHostScaleEnvelope_mono`,
   `bivariateLogHostScaleBound_mono`, `bivariateLogDegreeEnvelope_mono`):
   Evaluates `asymptoticHostScaleEnvelope` and `bivariateExecutionDegreeEnvelope` at
   `k_log := registeredScanLogCountPrecision p r_step N_ε B_c B_M K`,
   `b_log := registeredScanLogAngleBits p r_step N_ε B_c K`, and
   `j_sched := positiveHeightMixingSchedule r_step N_ε B_c K`, and proves full monotonicity
   in `(m, B, R, J, C_init, C_loop, p, r_step, N_ε, B_c, B_M, K)`.
2. **Part 2 — Logarithmic Degree Dominance Chain & Six-Level Execution Ledger Hierarchy**
   (`logarithmicHostScalePoly_le_bivariateLogHostScaleBound`,
   `logarithmicExecutionPolyEnvelope_le_asymptoticLogHostScale`,
   `asymptoticLogHostScaleEnvelope_le_bivariateLogDegree`,
   `logarithmicExecutionPolyEnvelope_le_bivariateLogDegree`,
   `logarithmic_envelope_five_level_chain`,
   `TotalExecutionLedger.Le.trans6`, `TotalExecutionLedger.Le.trans7`,
   `logarithmic_six_level_ledger_hierarchy`):
   Certifies the six-level logarithmic execution complexity hierarchy:
   `actual ≤ logarithmicPrimitiveEnvelope ≤ logarithmicUniversalEnvelope ≤ logarithmicExecutionPolyEnvelope ≤ asymptoticLogHostScaleEnvelope ≤ bivariateLogDegreeEnvelope`.
3. **Part 3 — Self-Contained Logarithmic Degree-Dominance Total Execution Endpoint**
   (`logarithmic_degree_dominance_total_execution_endpoint`):
   Unites `g2_logarithmic_positive_height_master_endpoint` with the six-level logarithmic
   degree dominance hierarchy on universally synthesized `ofBlock`-free tables with zero
   external table or precision hypotheses.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLogarithmicDegreeDominance

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Turing


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingCost
open Matrix GrandDAGScan FixedAngle GrandObserved
open RegisteredScanMass RegisteredScanCleanupLayout
open RegisteredScanController RegisteredScanFiniteSourcePlan
open RegisteredScanExternalEventStep RegisteredScanExternalTranscript
open RegisteredScanDriverLoopTrace RegisteredScanPrimitiveTableBudget GrandDAGTableHostBill
open GrandDAGLookupTableSynthesis GrandDAGTotalHostComplexity RegisteredScan
open GrandDAGUniversalHostAndTableSynthesis GrandDAGCardinalityPolynomialSynthesis
open RegisteredScanQuantitativeSchedule RegisteredScanPrecisionToComplexity
open GrandDAGMasterComplexityDominance GrandDAGLogarithmicComplexitySynthesis
open GrandDAGAsymptoticDegreeSynthesis RegisteredScanLogarithmicMasterSynthesis
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Closed-Form Logarithmic Host-Scale & Bivariate Degree Envelopes + Monotonicity -/

/-- Closed-form single-parameter power-law execution envelope evaluated at the logarithmic
host scale `U_log = logarithmicHostScalePoly m B R J p r_step N_ε B_c B_M K` and repeat
horizon `j_sched = positiveHeightMixingSchedule r_step N_ε B_c K`. -/
def asymptoticLogHostScaleEnvelope
    (m B R J C_init C_loop p r_step N_ε B_c B_M K : ℕ) : TotalExecutionLedger :=
  asymptoticHostScaleEnvelope
    (logarithmicHostScalePoly m B R J p r_step N_ε B_c B_M K)
    C_init C_loop
    (positiveHeightMixingSchedule r_step N_ε B_c K)

/-- Bivariate quadratic-plus-logarithmic host scale bound evaluated at
`k_log = registeredScanLogCountPrecision p r_step N_ε B_c B_M K`,
`b_log = registeredScanLogAngleBits p r_step N_ε B_c K`, and
`j_sched = positiveHeightMixingSchedule r_step N_ε B_c K`. -/
def bivariateLogHostScaleBound (m B R J p r_step N_ε B_c B_M K : ℕ) : ℕ :=
  bivariateHostScaleBound m B R J
    (registeredScanLogCountPrecision p r_step N_ε B_c B_M K)
    (registeredScanLogAngleBits p r_step N_ε B_c K)
    (positiveHeightMixingSchedule r_step N_ε B_c K)

/-- Closed-form bivariate execution degree envelope evaluated at the logarithmic precision
and mixing schedules `(k_log, b_log, j_sched)`. -/
def bivariateLogDegreeEnvelope
    (m B R J C_init C_loop p r_step N_ε B_c B_M K : ℕ) : TotalExecutionLedger :=
  bivariateExecutionDegreeEnvelope m B R J C_init C_loop
    (registeredScanLogCountPrecision p r_step N_ε B_c B_M K)
    (registeredScanLogAngleBits p r_step N_ε B_c K)
    (positiveHeightMixingSchedule r_step N_ε B_c K)

theorem bivariateHostScaleBound_mono
    {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ k₁ k₂ b₁ b₂ j₁ j₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂)
    (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) (hj : j₁ ≤ j₂) :
    bivariateHostScaleBound m₁ B₁ R₁ J₁ k₁ b₁ j₁ ≤
      bivariateHostScaleBound m₂ B₂ R₂ J₂ k₂ b₂ j₂ := by
  have hM := uniformTableDimEnvelope_mono hm hB hR hJ
  have hM2 := Nat.pow_le_pow_left hM 2
  dsimp only [bivariateHostScaleBound]
  omega

theorem bivariateExecutionDegreeEnvelope_mono
    {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ C_init₁ C_init₂ C_loop₁ C_loop₂ k₁ k₂ b₁ b₂ j₁ j₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂)
    (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂)
    (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) (hj : j₁ ≤ j₂) :
    (bivariateExecutionDegreeEnvelope m₁ B₁ R₁ J₁ C_init₁ C_loop₁ k₁ b₁ j₁).Le
      (bivariateExecutionDegreeEnvelope m₂ B₂ R₂ J₂ C_init₂ C_loop₂ k₂ b₂ j₂) :=
  asymptoticHostScaleEnvelope_mono
    (bivariateHostScaleBound_mono hm hB hR hJ hk hb hj) hCi hCl hj

theorem asymptoticLogHostScaleEnvelope_mono
    {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ C_init₁ C_init₂ C_loop₁ C_loop₂
      p₁ p₂ r₁ r₂ N₁ N₂ Bc₁ Bc₂ BM₁ BM₂ K₁ K₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂)
    (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂)
    (hp : p₁ ≤ p₂) (hr : r₁ ≤ r₂) (hN : N₁ ≤ N₂)
    (hBc : Bc₁ ≤ Bc₂) (hBM : BM₁ ≤ BM₂) (hK : K₁ ≤ K₂) :
    (asymptoticLogHostScaleEnvelope m₁ B₁ R₁ J₁ C_init₁ C_loop₁ p₁ r₁ N₁ Bc₁ BM₁ K₁).Le
      (asymptoticLogHostScaleEnvelope m₂ B₂ R₂ J₂ C_init₂ C_loop₂ p₂ r₂ N₂ Bc₂ BM₂ K₂) :=
  asymptoticHostScaleEnvelope_mono
    (logarithmicHostScalePoly_mono hm hB hR hJ hp hr hN hBc hBM hK)
    hCi hCl (positiveHeightMixingSchedule_mono hr hN hBc hK)

theorem bivariateLogHostScaleBound_mono
    {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ p₁ p₂ r₁ r₂ N₁ N₂ Bc₁ Bc₂ BM₁ BM₂ K₁ K₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂)
    (hp : p₁ ≤ p₂) (hr : r₁ ≤ r₂) (hN : N₁ ≤ N₂)
    (hBc : Bc₁ ≤ Bc₂) (hBM : BM₁ ≤ BM₂) (hK : K₁ ≤ K₂) :
    bivariateLogHostScaleBound m₁ B₁ R₁ J₁ p₁ r₁ N₁ Bc₁ BM₁ K₁ ≤
      bivariateLogHostScaleBound m₂ B₂ R₂ J₂ p₂ r₂ N₂ Bc₂ BM₂ K₂ :=
  bivariateHostScaleBound_mono hm hB hR hJ
    (registeredScanLogCountPrecision_mono hp hr hN hBc hBM hK)
    (registeredScanLogAngleBits_mono hp hr hN hBc hK)
    (positiveHeightMixingSchedule_mono hr hN hBc hK)

theorem bivariateLogDegreeEnvelope_mono
    {m₁ m₂ B₁ B₂ R₁ R₂ J₁ J₂ C_init₁ C_init₂ C_loop₁ C_loop₂
      p₁ p₂ r₁ r₂ N₁ N₂ Bc₁ Bc₂ BM₁ BM₂ K₁ K₂ : ℕ}
    (hm : m₁ ≤ m₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (hJ : J₁ ≤ J₂)
    (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂)
    (hp : p₁ ≤ p₂) (hr : r₁ ≤ r₂) (hN : N₁ ≤ N₂)
    (hBc : Bc₁ ≤ Bc₂) (hBM : BM₁ ≤ BM₂) (hK : K₁ ≤ K₂) :
    (bivariateLogDegreeEnvelope m₁ B₁ R₁ J₁ C_init₁ C_loop₁ p₁ r₁ N₁ Bc₁ BM₁ K₁).Le
      (bivariateLogDegreeEnvelope m₂ B₂ R₂ J₂ C_init₂ C_loop₂ p₂ r₂ N₂ Bc₂ BM₂ K₂) :=
  bivariateExecutionDegreeEnvelope_mono hm hB hR hJ hCi hCl
    (registeredScanLogCountPrecision_mono hp hr hN hBc hBM hK)
    (registeredScanLogAngleBits_mono hp hr hN hBc hK)
    (positiveHeightMixingSchedule_mono hr hN hBc hK)

/-! ## Part 2: Logarithmic Degree Dominance Chain & Six-Level Execution Ledger Hierarchy -/

theorem logarithmicHostScalePoly_le_bivariateLogHostScaleBound
    (m B R J p r_step N_ε B_c B_M K : ℕ) :
    logarithmicHostScalePoly m B R J p r_step N_ε B_c B_M K ≤
      bivariateLogHostScaleBound m B R J p r_step N_ε B_c B_M K :=
  cardinalityHostScalePoly_le_bivariate m B R J
    (registeredScanLogCountPrecision p r_step N_ε B_c B_M K)
    (registeredScanLogAngleBits p r_step N_ε B_c K)
    (positiveHeightMixingSchedule r_step N_ε B_c K)

theorem logarithmicExecutionPolyEnvelope_le_asymptoticLogHostScale
    {m B R J p : ℕ} (C_init C_loop r_step N_ε B_c B_M K : ℕ)
    (hcap : R + J = p + 1) :
    (logarithmicExecutionPolyEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K).Le
      (asymptoticLogHostScaleEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K) :=
  cardinalityExecutionPolyEnvelope_le_asymptoticHostScale C_init C_loop
    (registeredScanLogCountPrecision p r_step N_ε B_c B_M K)
    (registeredScanLogAngleBits p r_step N_ε B_c K)
    (positiveHeightMixingSchedule r_step N_ε B_c K) hcap

theorem asymptoticLogHostScaleEnvelope_le_bivariateLogDegree
    (m B R J C_init C_loop p r_step N_ε B_c B_M K : ℕ) :
    (asymptoticLogHostScaleEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K).Le
      (bivariateLogDegreeEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K) :=
  asymptoticHostScaleEnvelope_le_bivariate m B R J C_init C_loop
    (registeredScanLogCountPrecision p r_step N_ε B_c B_M K)
    (registeredScanLogAngleBits p r_step N_ε B_c K)
    (positiveHeightMixingSchedule r_step N_ε B_c K)

theorem logarithmicExecutionPolyEnvelope_le_bivariateLogDegree
    {m B R J p : ℕ} (C_init C_loop r_step N_ε B_c B_M K : ℕ)
    (hcap : R + J = p + 1) :
    (logarithmicExecutionPolyEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K).Le
      (bivariateLogDegreeEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K) :=
  cardinalityExecutionPolyEnvelope_le_bivariateDegree C_init C_loop
    (registeredScanLogCountPrecision p r_step N_ε B_c B_M K)
    (registeredScanLogAngleBits p r_step N_ε B_c K)
    (positiveHeightMixingSchedule r_step N_ε B_c K) hcap

theorem TotalExecutionLedger.Le.trans6
    {L₁ L₂ L₃ L₄ L₅ L₆ L₇ : TotalExecutionLedger}
    (h₁₂ : L₁.Le L₂) (h₂₃ : L₂.Le L₃) (h₃₄ : L₃.Le L₄)
    (h₄₅ : L₄.Le L₅) (h₅₆ : L₅.Le L₆) (h₆₇ : L₆.Le L₇) :
    L₁.Le L₇ :=
  (TotalExecutionLedger.Le.trans5 h₁₂ h₂₃ h₃₄ h₄₅ h₅₆).trans h₆₇

theorem TotalExecutionLedger.Le.trans7
    {L₁ L₂ L₃ L₄ L₅ L₆ L₇ L₈ : TotalExecutionLedger}
    (h₁₂ : L₁.Le L₂) (h₂₃ : L₂.Le L₃) (h₃₄ : L₃.Le L₄)
    (h₄₅ : L₄.Le L₅) (h₅₆ : L₅.Le L₆) (h₆₇ : L₆.Le L₇) (h₇₈ : L₇.Le L₈) :
    L₁.Le L₈ :=
  (TotalExecutionLedger.Le.trans6 h₁₂ h₂₃ h₃₄ h₄₅ h₅₆ h₆₇).trans h₇₈

/-- Five-level logarithmic-schedule envelope domination chain:
`logarithmicPrimitiveEnvelope ≤ logarithmicUniversalEnvelope ≤ logarithmicExecutionPolyEnvelope ≤ asymptoticLogHostScaleEnvelope ≤ bivariateLogDegreeEnvelope`. -/
theorem logarithmic_envelope_five_level_chain {n κ : ℕ} {S : CouplingSource (Fin n)}
    {m B R J p : ℕ}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop r_step N_ε B_c B_M K : ℕ)
    (hcap : R + J = p + 1) :
    let prim_log := logarithmicPrimitiveEnvelope m B R J G lookup D
      C_init C_loop p r_step N_ε B_c B_M K
    let univ_log := logarithmicUniversalEnvelope m B R J
      C_init C_loop p r_step N_ε B_c B_M K
    let poly_log := logarithmicExecutionPolyEnvelope m B R J
      C_init C_loop p r_step N_ε B_c B_M K
    let asymp_log := asymptoticLogHostScaleEnvelope m B R J
      C_init C_loop p r_step N_ε B_c B_M K
    let bivar_log := bivariateLogDegreeEnvelope m B R J
      C_init C_loop p r_step N_ε B_c B_M K
    prim_log.Le univ_log ∧
    univ_log.Le poly_log ∧
    poly_log.Le asymp_log ∧
    asymp_log.Le bivar_log ∧
    prim_log.Le poly_log ∧
    prim_log.Le asymp_log ∧
    prim_log.Le bivar_log := by
  dsimp only
  have h13 := logarithmic_envelope_three_level_chain m B R J G lookup D
    C_init C_loop p r_step N_ε B_c B_M K
  dsimp only at h13
  have h34 := logarithmicExecutionPolyEnvelope_le_asymptoticLogHostScale
    (m := m) (B := B) C_init C_loop r_step N_ε B_c B_M K hcap
  have h45 := asymptoticLogHostScaleEnvelope_le_bivariateLogDegree
    m B R J C_init C_loop p r_step N_ε B_c B_M K
  exact ⟨h13.1, h13.2.1, h34, h45, h13.2.2,
    h13.2.2.trans h34,
    TotalExecutionLedger.Le.trans4 h13.1 h13.2.1 h34 h45⟩

/-- Six-Level Logarithmic Execution Ledger Hierarchy Theorem:
For any finite classical coupling source `(G, lookup, D)` and any run `(FirstEvent,
ExternalTranscript, tr)` of the synthesized table-lowered program at the closed-form
logarithmic schedules `k_log = registeredScanLogCountPrecision p r_step N_ε B_c B_M K`,
`b_log = registeredScanLogAngleBits p r_step N_ε B_c K`, and
`j_sched = positiveHeightMixingSchedule r_step N_ε B_c K`, certifies all domination
relations across all six complexity levels:
`actual ≤ logarithmicPrimitiveEnvelope ≤ logarithmicUniversalEnvelope ≤ logarithmicExecutionPolyEnvelope ≤ asymptoticLogHostScaleEnvelope ≤ bivariateLogDegreeEnvelope`. -/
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
    let k_log := registeredScanLogCountPrecision p r_step N_ε B_c B_M K
    let b_log := registeredScanLogAngleBits p r_step N_ε B_c K
    let hb := pos_registeredScanLogAngleBits p r_step N_ε B_c K
    let j_sched := positiveHeightMixingSchedule r_step N_ε B_c K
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
      k_log hB hcap b_log hb himage hpre hprob hratio C_init C_loop j_sched k₀ totalSteps tr
    let prim_log := logarithmicPrimitiveEnvelope m B R J G lookup D
      C_init C_loop p r_step N_ε B_c B_M K
    let univ_log := logarithmicUniversalEnvelope m B R J
      C_init C_loop p r_step N_ε B_c B_M K
    let poly_log := logarithmicExecutionPolyEnvelope m B R J
      C_init C_loop p r_step N_ε B_c B_M K
    let asymp_log := asymptoticLogHostScaleEnvelope m B R J
      C_init C_loop p r_step N_ε B_c B_M K
    let bivar_log := bivariateLogDegreeEnvelope m B R J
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

/-! ## Part 3: Self-Contained Logarithmic Degree-Dominance Total Execution Endpoint -/

theorem synth_rollingCost_le_bivariateLogHostScaleBound
    {n κ m B R J : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (p r_step N_ε B_c B_M K : ℕ) :
    let k := registeredScanLogCountPrecision p r_step N_ε B_c B_M K
    let b := registeredScanLogAngleBits p r_step N_ε B_c K
    let c := fullSourceRollingCost
      (synthImageTable G m R)
      (synthPreimageTable m R J lookup)
      (synthProbTable D R B)
      (synthRatioTable D m B) k b
    let U_bivar := bivariateLogHostScaleBound m B R J p r_step N_ε B_c B_M K
    c.workSteps ≤ 20000 * U_bivar ^ 4 ∧
    c.bitTraffic ≤ 51200200000 * U_bivar ^ 8 ∧
    c.peakLiveBits ≤ 12300000000000 * U_bivar ^ 8 := by
  dsimp only
  have hlog := synth_rollingCost_le_logarithmicHostScalePoly (m := m) (B := B) (R := R)
    G lookup D p r_step N_ε B_c B_M K
  dsimp only at hlog
  have hU := logarithmicHostScalePoly_le_bivariateLogHostScaleBound
    m B R J p r_step N_ε B_c B_M K
  exact ⟨hlog.1.trans (Nat.mul_le_mul_left 20000 (Nat.pow_le_pow_left hU 4)),
    hlog.2.1.trans (Nat.mul_le_mul_left 51200200000 (Nat.pow_le_pow_left hU 8)),
    hlog.2.2.trans (Nat.mul_le_mul_left 12300000000000 (Nat.pow_le_pow_left hU 8))⟩

/-- Self-contained universal synthesized-table positive-height (`R + J = p + 1`) endpoint
uniting `g2_logarithmic_positive_height_master_endpoint` with the six-level logarithmic
execution complexity hierarchy:
`actual ≤ prim_log ≤ univ_log ≤ env_log ≤ asymp_log ≤ bivar_log`. -/
theorem logarithmic_degree_dominance_total_execution_endpoint :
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
        let U_bivar := bivariateLogHostScaleBound m B R J p r_step N_ε B_c B_M K
        let c_roll := fullSourceRollingCost imageT preT probT ratioT k b
        let prim_log := logarithmicPrimitiveEnvelope m B R J G P.lookup D
          C_init C_loop p r_step N_ε B_c B_M K
        let univ_log := logarithmicUniversalEnvelope m B R J
          C_init C_loop p r_step N_ε B_c B_M K
        let env_log := logarithmicExecutionPolyEnvelope m B R J
          C_init C_loop p r_step N_ε B_c B_M K
        let asymp_log := asymptoticLogHostScaleEnvelope m B R J
          C_init C_loop p r_step N_ε B_c B_M K
        let bivar_log := bivariateLogDegreeEnvelope m B R J
          C_init C_loop p r_step N_ε B_c B_M K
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
        -- (2) Host scale chain, rolling-table construction cost, and five-level envelope chain
        (primitiveDescriptorBill imageT preT probT ratioT ≤ U ∧
          U ≤ U_log ∧
          U_log ≤ U_bivar ∧
          slots p ≤ U_log ∧
          c_roll.workSteps ≤ 20000 * U_log ^ 4 ∧
          c_roll.bitTraffic ≤ 51200200000 * U_log ^ 8 ∧
          c_roll.peakLiveBits ≤ 12300000000000 * U_log ^ 8 ∧
          c_roll.workSteps ≤ 20000 * U_bivar ^ 4 ∧
          c_roll.bitTraffic ≤ 51200200000 * U_bivar ^ 8 ∧
          c_roll.peakLiveBits ≤ 12300000000000 * U_bivar ^ 8 ∧
          prim_log.Le univ_log ∧
          univ_log.Le env_log ∧
          env_log.Le asymp_log ∧
          asymp_log.Le bivar_log ∧
          L ≤ bivar_log.layoutWidth ∧
          W'.length ≤ bivar_log.wordGates ∧
          B_loop ≤ bivar_log.driverLoopBudgetBits ∧
          B_emit ≤ bivar_log.initialEmitBudgetBits ∧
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
        -- (4) Full 6-level ledger hierarchy, bounded TM0 runs & DenoteUnfolds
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
            bivar_log.initialEmitTM0Steps bivar_log.initialEmitTM0Steps ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * bivar_log.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * bivar_log.driverLoopBudgetBits ^ 3) ∧
          ExternalTranscriptRunsBounded MG MM C_loop bivar_log.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          RegisteredScanControllerStorage.Shape W' ws V j stFinal ∧
          eventStateDenote W' ws V ev₀ st₀ = prog ∧
          DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal) ∧
          k₀ + totalSteps + stateBudget W' ws V stFinal ≤ stateBudget W' ws V (initial j) ∧
          k₀ + totalSteps ≤ bivar_log.transcriptControllerSteps ∧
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
            tr.gates ≤ bivar_log.quantumGates ∧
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
  have hInst := hLog G π P D hN hR hprob_lt hratio_lt
    hB hcap hp hd C ep er hC0 hep her hC hpe hre
    r_step N_ε B_c B_M K hr_step γ c hγ0 hγ1 hN_ε hc0 hcB hmass hstep_r
    hepb herb ρ hρ
  dsimp only at hInst
  obtain ⟨h1,
    ⟨_, hD_U, hU_log, hslots_log, hwork_log, htraff_log, hpeak_log,
      hL_log, hW_log, hBloop_log, hBemit_log, hBloop_emit⟩,
    hInit, hTrans, ⟨hwf, htraces, hY_dens, hY_err⟩⟩ := hInst
  have hU_bivar := logarithmicHostScalePoly_le_bivariateLogHostScaleBound
    m B R J p r_step N_ε B_c B_M K
  have hroll_bivar := synth_rollingCost_le_bivariateLogHostScaleBound
    (m := m) (B := B) (R := R) G P.lookup D p r_step N_ε B_c B_M K
  have hchain5 := logarithmic_envelope_five_level_chain (m := m) (B := B) G P.lookup D
    C_init C_loop r_step N_ε B_c B_M K hcap
  dsimp only at hchain5
  have hEbivar := logarithmicExecutionPolyEnvelope_le_bivariateLogDegree
    (m := m) (B := B) C_init C_loop r_step N_ε B_c B_M K hcap
  refine ⟨h1,
    ⟨hD_U, hU_log, hU_bivar, hslots_log,
      hwork_log, htraff_log, hpeak_log,
      hroll_bivar.1, hroll_bivar.2.1, hroll_bivar.2.2,
      hchain5.1, hchain5.2.1, hchain5.2.2.1, hchain5.2.2.2.1,
      hL_log.trans hEbivar.2.2.1,
      hW_log.trans hEbivar.2.2.2.1,
      hBloop_log.trans hEbivar.2.2.2.2.2.1,
      hBemit_log.trans hEbivar.2.2.2.2.1,
      hBloop_emit⟩,
    hInit, ?_, ⟨hwf, ?_, hY_dens, hY_err⟩⟩
  · intro k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace
    obtain ⟨_, hRunInit, hRunML, hTrBounded, hShape, hev₀, hunfold,
      hstateBud, hsteps_le, hexecRep⟩ :=
      hTrans k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace
    have h6 := logarithmic_six_level_ledger_hierarchy G P.lookup D hB hcap
      C_init C_loop r_step N_ε B_c B_M K h₀ htr htrace
    dsimp only at h6
    have hInitSteps_le := hEbivar.2.2.2.2.2.2.1
    have hLoopBits_le := hEbivar.2.2.2.2.2.1
    have hMLSteps_le :
        C_loop * k₀ *
          (logarithmicExecutionPolyEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K).driverLoopBudgetBits ^ 3 ≤
        C_loop * k₀ *
          (bivariateLogDegreeEnvelope m B R J C_init C_loop p r_step N_ε B_c B_M K).driverLoopBudgetBits ^ 3 :=
      Nat.mul_le_mul_left (C_loop * k₀) (Nat.pow_le_pow_left hLoopBits_le 3)
    exact ⟨h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1,
      h6.2.2.2.2.2.1, h6.2.2.2.2.2.2.1, h6.2.2.2.2.2.2.2,
      runs_mono hRunInit hInitSteps_le hInitSteps_le,
      runs_mono hRunML hMLSteps_le hMLSteps_le,
      GrandDAGUniversalHostAndTableSynthesis.ExternalTranscriptRunsBounded.mono hTrBounded hLoopBits_le,
      hShape, hev₀, hunfold, hstateBud,
      hsteps_le.trans hEbivar.2.2.2.2.2.2.2.1,
      hexecRep⟩
  · intro ψ tr htrace
    obtain ⟨hq_tr, hg_tr, hm_tr⟩ := htraces ψ tr htrace
    exact ⟨hq_tr,
      hg_tr.trans hEbivar.2.2.2.2.2.2.2.2.2.2.1,
      hm_tr.trans hEbivar.2.2.2.2.2.2.2.2.2.2.2⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLogarithmicDegreeDominance

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

export GrandDAGLogarithmicDegreeDominance
  (asymptoticLogHostScaleEnvelope bivariateLogHostScaleBound bivariateLogDegreeEnvelope
   bivariateHostScaleBound_mono bivariateExecutionDegreeEnvelope_mono
   asymptoticLogHostScaleEnvelope_mono bivariateLogHostScaleBound_mono
   bivariateLogDegreeEnvelope_mono
   logarithmicHostScalePoly_le_bivariateLogHostScaleBound
   logarithmicExecutionPolyEnvelope_le_asymptoticLogHostScale
   asymptoticLogHostScaleEnvelope_le_bivariateLogDegree
   logarithmicExecutionPolyEnvelope_le_bivariateLogDegree
   logarithmic_envelope_five_level_chain
   logarithmic_six_level_ledger_hierarchy
   synth_rollingCost_le_bivariateLogHostScaleBound
   logarithmic_degree_dominance_total_execution_endpoint)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace TotalExecutionLedger.Le
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLogarithmicDegreeDominance.TotalExecutionLedger.Le
  (trans6 trans7)
end TotalExecutionLedger.Le

export GrandDAGLogarithmicDegreeDominance
  (asymptoticLogHostScaleEnvelope bivariateLogHostScaleBound bivariateLogDegreeEnvelope
   bivariateHostScaleBound_mono bivariateExecutionDegreeEnvelope_mono
   asymptoticLogHostScaleEnvelope_mono bivariateLogHostScaleBound_mono
   bivariateLogDegreeEnvelope_mono
   logarithmicHostScalePoly_le_bivariateLogHostScaleBound
   logarithmicExecutionPolyEnvelope_le_asymptoticLogHostScale
   asymptoticLogHostScaleEnvelope_le_bivariateLogDegree
   logarithmicExecutionPolyEnvelope_le_bivariateLogDegree
   logarithmic_envelope_five_level_chain
   logarithmic_six_level_ledger_hierarchy
   synth_rollingCost_le_bivariateLogHostScaleBound
   logarithmic_degree_dominance_total_execution_endpoint)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

namespace TotalExecutionLedger.Le
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLogarithmicDegreeDominance.TotalExecutionLedger.Le
  (trans6 trans7)
end TotalExecutionLedger.Le

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLogarithmicDegreeDominance
  (asymptoticLogHostScaleEnvelope bivariateLogHostScaleBound bivariateLogDegreeEnvelope
   bivariateHostScaleBound_mono bivariateExecutionDegreeEnvelope_mono
   asymptoticLogHostScaleEnvelope_mono bivariateLogHostScaleBound_mono
   bivariateLogDegreeEnvelope_mono
   logarithmicHostScalePoly_le_bivariateLogHostScaleBound
   logarithmicExecutionPolyEnvelope_le_asymptoticLogHostScale
   asymptoticLogHostScaleEnvelope_le_bivariateLogDegree
   logarithmicExecutionPolyEnvelope_le_bivariateLogDegree
   logarithmic_envelope_five_level_chain
   logarithmic_six_level_ledger_hierarchy
   synth_rollingCost_le_bivariateLogHostScaleBound
   logarithmic_degree_dominance_total_execution_endpoint)

end QuantumAlgorithmResearch.CouplingCPCharacterization
