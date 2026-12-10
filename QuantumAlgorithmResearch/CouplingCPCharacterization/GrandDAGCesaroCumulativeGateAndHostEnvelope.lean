import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCesaroHorizonAndTotalBitBudget
import Qatlib.Concepts.QueryComplexity.DegreeMethod.WorkspaceCleanRelease
open Qatlib.Concepts.QueryComplexity.DegreeMethod.WorkspaceCleanRelease
set_option backward.isDefEq.respectTransparency false
/-!
# Cumulative Cesàro Ensemble Execution Envelopes, Scalar-Multiplied Ledgers, and Subtrajectory Sum Bounds

This module formalizes the cumulative host and quantum resource envelopes across all
`S_Ces := iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K = j_mix + 1` sample trajectories
`s ∈ {0, ..., j_mix}` of a Cesàro-averaged registered-scan coupling channel
(`cesaroLift` / `compiledCesaroChannel`):

1. **Part 1 — Scalar-Multiplied & `Finset`-Summed Execution Ledger Combinators
   (`scaleExecutionLedger` & `finsetSumExecutionLedger`)**:
   - Defines `scaleExecutionLedger (S : ℕ) (L : TotalExecutionLedger)` multiplying all 12
     components of `L` by `S`, and proves `scaleExecutionLedger_zero`, `scaleExecutionLedger_one`,
     `scaleExecutionLedger_mul`, `scaleExecutionLedger_mono_left`,
     `scaleExecutionLedger_mono_right`, `scaleExecutionLedger_mono`, and
     `le_scaleExecutionLedger_of_pos`.
   - Defines `finsetSumExecutionLedger s f` summing all 12 ledger components over `i ∈ s`, and
     proves `finsetSumExecutionLedger_le_scaleExecutionLedger` and
     `finsetSumExecutionLedger_range_succ_le_scaleExecutionLedger`: if `∀ s ≤ j, (f s).Le L`, then
     `(finsetSumExecutionLedger (Finset.range (j + 1)) f).Le (scaleExecutionLedger (j + 1) L)`.

2. **Part 2 — Cumulative Cesàro Ensemble Execution Envelopes Across All 5 Complexity Levels**:
   - Defines `iteratedConvexMixtureCesaroCumulativePrimitiveEnvelope`,
     `iteratedConvexMixtureCesaroCumulativeUniversalEnvelope`,
     `iteratedConvexMixtureCesaroCumulativePolyEnvelope`,
     `iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope`, and
     `iteratedConvexMixtureCesaroCumulativeBivariateEnvelope` by scaling the horizon envelopes by
     `iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K`.
   - Proves single-trajectory-to-cumulative dominance (`iteratedConvexMixture*_le_cesaroCumulative`),
     the five-level cumulative hierarchy
     (`iteratedConvexMixture_cesaroCumulative_five_level_chain`), and full `(d, K)`-monotonicity
     (`*_mono_d` and `*_mono_K`).

3. **Part 3 — Subtrajectory Sum Bounds Over `Finset.range (j_mix + 1)` & Canonical `d = 1, 2`
   Specializations**:
   - Proves that summing the step-`s` subtrajectory envelopes over all
     `s ∈ Finset.range (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K)` is componentwise
     bounded (`TotalExecutionLedger.Le`) by the corresponding cumulative Cesàro envelope at all
     five levels (`subtrajectory_finsetSum_le_cesaroCumulative*`), with explicit scalar sum
     corollaries for `quantumGates`, `quantumMeasurements`, `transcriptControllerSteps`,
     `transcriptTM0Steps`, and `wordGates`.
   - Defines `canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope` (`d = 1`) and
     `canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope` (`d = 2`), proving `rfl` unification
     and `canonicalSwapRefresh3CesaroCumulative_le_lazyRefresh3`.

4. **Part 4 — Master Synthesis Theorem
   (`grandDAG_cesaro_cumulative_gate_and_host_envelope_master_synthesis`)**:
   - Unites the five-level cumulative Cesàro hierarchy, the `Finset.range (j_mix + 1)`
     subtrajectory sum bounds, `(d, K)`-monotonicity, and the canonical `d = 1 ≤ 2` cumulative
     dominance into a single self-contained synthesis theorem.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCesaroCumulativeGateAndHostEnvelope

set_option autoImplicit false
set_option maxHeartbeats 1500000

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
open GrandDAGUniversalRegisteredScan GrandDAGUniversalHostAndTableSynthesis
open GrandDAGCardinalityPolynomialSynthesis RegisteredScanQuantitativeSchedule
open RegisteredScanPrecisionToComplexity GrandDAGMasterComplexityDominance
open RegisteredScanCompleteG2 GrandDAGLogarithmicComplexitySynthesis
open RegisteredScanCanonicalSourceSynthesis RegisteredScanLogarithmicMasterSynthesis
open GrandDAGAsymptoticDegreeSynthesis GrandDAGLogarithmicDegreeDominance
open GrandDAGCanonicalParameterElimination GrandDAGLazyRefreshAndMultiRegimeLedger
open GrandDAGPrecisionToGateAndBitCostBridge GrandDAGTwoWayMixtureAndConvexScheduleLedger
open GrandDAGCesaroHorizonAndTotalBitBudget
open DyadicPattern
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Scalar-Multiplied & `Finset`-Summed Execution Ledger Combinators -/

/-- Scalar multiplication of all 12 components of a `TotalExecutionLedger` by `S : ℕ`. -/
def scaleExecutionLedger (S : ℕ) (L : TotalExecutionLedger) : TotalExecutionLedger where
  descriptorBits := S * L.descriptorBits
  hostScale := S * L.hostScale
  layoutWidth := S * L.layoutWidth
  wordGates := S * L.wordGates
  initialEmitBudgetBits := S * L.initialEmitBudgetBits
  driverLoopBudgetBits := S * L.driverLoopBudgetBits
  initialEmitTM0Steps := S * L.initialEmitTM0Steps
  transcriptControllerSteps := S * L.transcriptControllerSteps
  transcriptTM0Steps := S * L.transcriptTM0Steps
  quantumQueries := S * L.quantumQueries
  quantumGates := S * L.quantumGates
  quantumMeasurements := S * L.quantumMeasurements

/-- Zero-scaling of a `TotalExecutionLedger` yields the all-zero ledger. -/
theorem scaleExecutionLedger_zero (L : TotalExecutionLedger) :
    scaleExecutionLedger 0 L =
      ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  cases L
  simp [scaleExecutionLedger]

/-- Unit-scaling of a `TotalExecutionLedger` is the identity. -/
theorem scaleExecutionLedger_one (L : TotalExecutionLedger) :
    scaleExecutionLedger 1 L = L := by
  cases L
  simp [scaleExecutionLedger]

/-- Iterated scalar multiplication of a `TotalExecutionLedger` composes multiplicatively. -/
theorem scaleExecutionLedger_mul (S₁ S₂ : ℕ) (L : TotalExecutionLedger) :
    scaleExecutionLedger (S₁ * S₂) L =
      scaleExecutionLedger S₁ (scaleExecutionLedger S₂ L) := by
  cases L
  simp [scaleExecutionLedger, Nat.mul_assoc]

/-- Left monotonicity of `scaleExecutionLedger` in the scalar factor `S₁ ≤ S₂`. -/
theorem scaleExecutionLedger_mono_left {S₁ S₂ : ℕ} (hS : S₁ ≤ S₂) (L : TotalExecutionLedger) :
    (scaleExecutionLedger S₁ L).Le (scaleExecutionLedger S₂ L) :=
  ⟨Nat.mul_le_mul_right _ hS,
   Nat.mul_le_mul_right _ hS,
   Nat.mul_le_mul_right _ hS,
   Nat.mul_le_mul_right _ hS,
   Nat.mul_le_mul_right _ hS,
   Nat.mul_le_mul_right _ hS,
   Nat.mul_le_mul_right _ hS,
   Nat.mul_le_mul_right _ hS,
   Nat.mul_le_mul_right _ hS,
   Nat.mul_le_mul_right _ hS,
   Nat.mul_le_mul_right _ hS,
   Nat.mul_le_mul_right _ hS⟩

/-- Right monotonicity of `scaleExecutionLedger` in the ledger argument `L₁.Le L₂`. -/
theorem scaleExecutionLedger_mono_right (S : ℕ) {L₁ L₂ : TotalExecutionLedger}
    (hL : L₁.Le L₂) :
    (scaleExecutionLedger S L₁).Le (scaleExecutionLedger S L₂) :=
  ⟨Nat.mul_le_mul_left S hL.1,
   Nat.mul_le_mul_left S hL.2.1,
   Nat.mul_le_mul_left S hL.2.2.1,
   Nat.mul_le_mul_left S hL.2.2.2.1,
   Nat.mul_le_mul_left S hL.2.2.2.2.1,
   Nat.mul_le_mul_left S hL.2.2.2.2.2.1,
   Nat.mul_le_mul_left S hL.2.2.2.2.2.2.1,
   Nat.mul_le_mul_left S hL.2.2.2.2.2.2.2.1,
   Nat.mul_le_mul_left S hL.2.2.2.2.2.2.2.2.1,
   Nat.mul_le_mul_left S hL.2.2.2.2.2.2.2.2.2.1,
   Nat.mul_le_mul_left S hL.2.2.2.2.2.2.2.2.2.2.1,
   Nat.mul_le_mul_left S hL.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Joint monotonicity of `scaleExecutionLedger` in `(S, L)`. -/
theorem scaleExecutionLedger_mono {S₁ S₂ : ℕ} {L₁ L₂ : TotalExecutionLedger}
    (hS : S₁ ≤ S₂) (hL : L₁.Le L₂) :
    (scaleExecutionLedger S₁ L₁).Le (scaleExecutionLedger S₂ L₂) :=
  (scaleExecutionLedger_mono_left hS L₁).trans (scaleExecutionLedger_mono_right S₂ hL)

/-- Whenever `0 < S`, `L` is componentwise dominated by `scaleExecutionLedger S L`. -/
theorem le_scaleExecutionLedger_of_pos {S : ℕ} (hS : 0 < S) (L : TotalExecutionLedger) :
    L.Le (scaleExecutionLedger S L) := by
  simpa only [scaleExecutionLedger_one] using scaleExecutionLedger_mono_left hS L

/-- Componentwise `Finset.sum` of a family of `TotalExecutionLedger` values over `s : Finset ι`. -/
def finsetSumExecutionLedger {ι : Type*} (s : Finset ι) (f : ι → TotalExecutionLedger) :
    TotalExecutionLedger where
  descriptorBits := ∑ i ∈ s, (f i).descriptorBits
  hostScale := ∑ i ∈ s, (f i).hostScale
  layoutWidth := ∑ i ∈ s, (f i).layoutWidth
  wordGates := ∑ i ∈ s, (f i).wordGates
  initialEmitBudgetBits := ∑ i ∈ s, (f i).initialEmitBudgetBits
  driverLoopBudgetBits := ∑ i ∈ s, (f i).driverLoopBudgetBits
  initialEmitTM0Steps := ∑ i ∈ s, (f i).initialEmitTM0Steps
  transcriptControllerSteps := ∑ i ∈ s, (f i).transcriptControllerSteps
  transcriptTM0Steps := ∑ i ∈ s, (f i).transcriptTM0Steps
  quantumQueries := ∑ i ∈ s, (f i).quantumQueries
  quantumGates := ∑ i ∈ s, (f i).quantumGates
  quantumMeasurements := ∑ i ∈ s, (f i).quantumMeasurements

private theorem sum_le_card_mul {ι : Type*} (s : Finset ι) (g : ι → ℕ) (c : ℕ)
    (h : ∀ i ∈ s, g i ≤ c) :
    (∑ i ∈ s, g i) ≤ s.card * c := by
  calc (∑ i ∈ s, g i) ≤ ∑ _i ∈ s, c := Finset.sum_le_sum h
    _ = s.card * c := by simp [Finset.sum_const, smul_eq_mul]

/-- If every ledger `f i` (`i ∈ s`) is componentwise bounded by `L`, then
`finsetSumExecutionLedger s f` is componentwise bounded by `scaleExecutionLedger s.card L`. -/
theorem finsetSumExecutionLedger_le_scaleExecutionLedger
    {ι : Type*} (s : Finset ι) (f : ι → TotalExecutionLedger) (L : TotalExecutionLedger)
    (h : ∀ i ∈ s, (f i).Le L) :
    (finsetSumExecutionLedger s f).Le (scaleExecutionLedger s.card L) :=
  ⟨sum_le_card_mul s _ _ (fun i hi => (h i hi).1),
   sum_le_card_mul s _ _ (fun i hi => (h i hi).2.1),
   sum_le_card_mul s _ _ (fun i hi => (h i hi).2.2.1),
   sum_le_card_mul s _ _ (fun i hi => (h i hi).2.2.2.1),
   sum_le_card_mul s _ _ (fun i hi => (h i hi).2.2.2.2.1),
   sum_le_card_mul s _ _ (fun i hi => (h i hi).2.2.2.2.2.1),
   sum_le_card_mul s _ _ (fun i hi => (h i hi).2.2.2.2.2.2.1),
   sum_le_card_mul s _ _ (fun i hi => (h i hi).2.2.2.2.2.2.2.1),
   sum_le_card_mul s _ _ (fun i hi => (h i hi).2.2.2.2.2.2.2.2.1),
   sum_le_card_mul s _ _ (fun i hi => (h i hi).2.2.2.2.2.2.2.2.2.1),
   sum_le_card_mul s _ _ (fun i hi => (h i hi).2.2.2.2.2.2.2.2.2.2.1),
   sum_le_card_mul s _ _ (fun i hi => (h i hi).2.2.2.2.2.2.2.2.2.2.2)⟩

/-- Range specialization: if `(f s).Le L` for all `s ≤ j`, then summing `f s` over
`s ∈ Finset.range (j + 1)` is componentwise bounded by `scaleExecutionLedger (j + 1) L`. -/
theorem finsetSumExecutionLedger_range_succ_le_scaleExecutionLedger
    (j : ℕ) (f : ℕ → TotalExecutionLedger) (L : TotalExecutionLedger)
    (h : ∀ s : ℕ, s ≤ j → (f s).Le L) :
    (finsetSumExecutionLedger (Finset.range (j + 1)) f).Le
      (scaleExecutionLedger (j + 1) L) := by
  simpa only [Finset.card_range] using
    finsetSumExecutionLedger_le_scaleExecutionLedger (Finset.range (j + 1)) f L
      (fun s hs => h s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)))

/-! ## Part 2: Cumulative Cesàro Ensemble Execution Envelopes Across All 5 Complexity Levels -/

/-- Cumulative Cesàro primitive-table execution envelope across all
`iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K` sample trajectories. -/
def iteratedConvexMixtureCesaroCumulativePrimitiveEnvelope
    {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J p d : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop r_step N_ε B_c B_M K : ℕ) : TotalExecutionLedger :=
  scaleExecutionLedger
    (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K)
    (iteratedConvexMixturePrimitiveEnvelope m B R J p d G lookup D
      C_init C_loop r_step N_ε B_c B_M K)

/-- Cumulative Cesàro universal execution envelope across all
`iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K` sample trajectories. -/
def iteratedConvexMixtureCesaroCumulativeUniversalEnvelope
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) : TotalExecutionLedger :=
  scaleExecutionLedger
    (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K)
    (iteratedConvexMixtureUniversalEnvelope m B R J p d
      C_init C_loop r_step N_ε B_c B_M K)

/-- Cumulative Cesàro cardinality-polynomial execution envelope across all
`iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K` sample trajectories. -/
def iteratedConvexMixtureCesaroCumulativePolyEnvelope
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) : TotalExecutionLedger :=
  scaleExecutionLedger
    (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K)
    (iteratedConvexMixturePolyEnvelope m B R J p d
      C_init C_loop r_step N_ε B_c B_M K)

/-- Cumulative Cesàro asymptotic host-scale execution envelope across all
`iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K` sample trajectories. -/
def iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) : TotalExecutionLedger :=
  scaleExecutionLedger
    (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K)
    (iteratedConvexMixtureAsymptoticEnvelope m B R J p d
      C_init C_loop r_step N_ε B_c B_M K)

/-- Cumulative Cesàro bivariate degree execution envelope across all
`iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K` sample trajectories. -/
def iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) : TotalExecutionLedger :=
  scaleExecutionLedger
    (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K)
    (iteratedConvexMixtureBivariateEnvelope m B R J p d
      C_init C_loop r_step N_ε B_c B_M K)

/-! ### 2.1 Single-Trajectory-to-Cumulative Dominance -/

theorem iteratedConvexMixturePrimitive_le_cesaroCumulative
    {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J p d : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    (iteratedConvexMixturePrimitiveEnvelope m B R J p d G lookup D
        C_init C_loop r_step N_ε B_c B_M K).Le
      (iteratedConvexMixtureCesaroCumulativePrimitiveEnvelope m B R J p d G lookup D
        C_init C_loop r_step N_ε B_c B_M K) :=
  le_scaleExecutionLedger_of_pos
    (pos_iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K) _

theorem iteratedConvexMixtureUniversal_le_cesaroCumulative
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    (iteratedConvexMixtureUniversalEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K).Le
      (iteratedConvexMixtureCesaroCumulativeUniversalEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K) :=
  le_scaleExecutionLedger_of_pos
    (pos_iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K) _

theorem iteratedConvexMixturePoly_le_cesaroCumulative
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    (iteratedConvexMixturePolyEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K).Le
      (iteratedConvexMixtureCesaroCumulativePolyEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K) :=
  le_scaleExecutionLedger_of_pos
    (pos_iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K) _

theorem iteratedConvexMixtureAsymptotic_le_cesaroCumulative
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    (iteratedConvexMixtureAsymptoticEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K).Le
      (iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K) :=
  le_scaleExecutionLedger_of_pos
    (pos_iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K) _

theorem iteratedConvexMixtureBivariate_le_cesaroCumulative
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    (iteratedConvexMixtureBivariateEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K).Le
      (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K) :=
  le_scaleExecutionLedger_of_pos
    (pos_iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K) _

/-! ### 2.2 Five-Level Cumulative Cesàro Hierarchy & `(d, K)`-Monotonicity -/

/-- Five-level cumulative Cesàro execution envelope hierarchy (`R + J = p + 1`). -/
theorem iteratedConvexMixture_cesaroCumulative_five_level_chain
    {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J p d : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop r_step N_ε B_c B_M K : ℕ)
    (hcap : R + J = p + 1) :
    let cprim := iteratedConvexMixtureCesaroCumulativePrimitiveEnvelope m B R J p d G lookup D
      C_init C_loop r_step N_ε B_c B_M K
    let cuniv := iteratedConvexMixtureCesaroCumulativeUniversalEnvelope m B R J p d
      C_init C_loop r_step N_ε B_c B_M K
    let cpoly := iteratedConvexMixtureCesaroCumulativePolyEnvelope m B R J p d
      C_init C_loop r_step N_ε B_c B_M K
    let casymp := iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope m B R J p d
      C_init C_loop r_step N_ε B_c B_M K
    let cbivar := iteratedConvexMixtureCesaroCumulativeBivariateEnvelope m B R J p d
      C_init C_loop r_step N_ε B_c B_M K
    cprim.Le cuniv ∧
    cuniv.Le cpoly ∧
    cpoly.Le casymp ∧
    casymp.Le cbivar ∧
    cprim.Le cpoly ∧
    cprim.Le casymp ∧
    cprim.Le cbivar := by
  have hChain := iteratedConvexMixture_envelope_five_level_chain
    m B R J p d G lookup D C_init C_loop r_step N_ε B_c B_M K hcap
  let S_Ces := iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K
  exact ⟨scaleExecutionLedger_mono_right S_Ces hChain.1,
    scaleExecutionLedger_mono_right S_Ces hChain.2.1,
    scaleExecutionLedger_mono_right S_Ces hChain.2.2.1,
    scaleExecutionLedger_mono_right S_Ces hChain.2.2.2.1,
    scaleExecutionLedger_mono_right S_Ces hChain.2.2.2.2.1,
    scaleExecutionLedger_mono_right S_Ces hChain.2.2.2.2.2.1,
    scaleExecutionLedger_mono_right S_Ces hChain.2.2.2.2.2.2⟩

theorem iteratedConvexMixtureCesaroCumulativeUniversalEnvelope_mono_d
    {m B R J p d₁ d₂ C_init C_loop r_step N_ε B_c B_M K : ℕ} (hd : d₁ ≤ d₂) :
    (iteratedConvexMixtureCesaroCumulativeUniversalEnvelope m B R J p d₁
        C_init C_loop r_step N_ε B_c B_M K).Le
      (iteratedConvexMixtureCesaroCumulativeUniversalEnvelope m B R J p d₂
        C_init C_loop r_step N_ε B_c B_M K) :=
  scaleExecutionLedger_mono_right _ (iteratedConvexMixtureUniversalEnvelope_mono_d hd)

theorem iteratedConvexMixtureCesaroCumulativePolyEnvelope_mono_d
    {m B R J p d₁ d₂ C_init C_loop r_step N_ε B_c B_M K : ℕ} (hd : d₁ ≤ d₂) :
    (iteratedConvexMixtureCesaroCumulativePolyEnvelope m B R J p d₁
        C_init C_loop r_step N_ε B_c B_M K).Le
      (iteratedConvexMixtureCesaroCumulativePolyEnvelope m B R J p d₂
        C_init C_loop r_step N_ε B_c B_M K) :=
  scaleExecutionLedger_mono_right _ (iteratedConvexMixturePolyEnvelope_mono_d hd)

theorem iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope_mono_d
    {m B R J p d₁ d₂ C_init C_loop r_step N_ε B_c B_M K : ℕ} (hd : d₁ ≤ d₂) :
    (iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope m B R J p d₁
        C_init C_loop r_step N_ε B_c B_M K).Le
      (iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope m B R J p d₂
        C_init C_loop r_step N_ε B_c B_M K) :=
  scaleExecutionLedger_mono_right _ (iteratedConvexMixtureAsymptoticEnvelope_mono_d hd)

theorem iteratedConvexMixtureCesaroCumulativeBivariateEnvelope_mono_d
    {m B R J p d₁ d₂ C_init C_loop r_step N_ε B_c B_M K : ℕ} (hd : d₁ ≤ d₂) :
    (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope m B R J p d₁
        C_init C_loop r_step N_ε B_c B_M K).Le
      (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope m B R J p d₂
        C_init C_loop r_step N_ε B_c B_M K) :=
  scaleExecutionLedger_mono_right _ (iteratedConvexMixtureBivariateEnvelope_mono_d hd)

theorem iteratedConvexMixtureCesaroCumulativePrimitiveEnvelope_mono_K
    {n κ m B R J p d : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    {C_init C_loop r_step N_ε B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (iteratedConvexMixtureCesaroCumulativePrimitiveEnvelope m B R J p d G lookup D
        C_init C_loop r_step N_ε B_c B_M K₁).Le
      (iteratedConvexMixtureCesaroCumulativePrimitiveEnvelope m B R J p d G lookup D
        C_init C_loop r_step N_ε B_c B_M K₂) :=
  scaleExecutionLedger_mono
    (iteratedConvexMixtureCesaroSampleCount_mono_K hK)
    (iteratedConvexMixturePrimitiveEnvelope_mono_K G lookup D hK)

theorem iteratedConvexMixtureCesaroCumulativeUniversalEnvelope_mono_K
    {m B R J p d C_init C_loop r_step N_ε B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (iteratedConvexMixtureCesaroCumulativeUniversalEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K₁).Le
      (iteratedConvexMixtureCesaroCumulativeUniversalEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K₂) :=
  scaleExecutionLedger_mono
    (iteratedConvexMixtureCesaroSampleCount_mono_K hK)
    (iteratedConvexMixtureUniversalEnvelope_mono_K hK)

theorem iteratedConvexMixtureCesaroCumulativePolyEnvelope_mono_K
    {m B R J p d C_init C_loop r_step N_ε B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (iteratedConvexMixtureCesaroCumulativePolyEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K₁).Le
      (iteratedConvexMixtureCesaroCumulativePolyEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K₂) :=
  scaleExecutionLedger_mono
    (iteratedConvexMixtureCesaroSampleCount_mono_K hK)
    (iteratedConvexMixturePolyEnvelope_mono_K hK)

theorem iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope_mono_K
    {m B R J p d C_init C_loop r_step N_ε B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K₁).Le
      (iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K₂) :=
  scaleExecutionLedger_mono
    (iteratedConvexMixtureCesaroSampleCount_mono_K hK)
    (iteratedConvexMixtureAsymptoticEnvelope_mono_K hK)

theorem iteratedConvexMixtureCesaroCumulativeBivariateEnvelope_mono_K
    {m B R J p d C_init C_loop r_step N_ε B_c B_M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K₁).Le
      (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K₂) :=
  scaleExecutionLedger_mono
    (iteratedConvexMixtureCesaroSampleCount_mono_K hK)
    (iteratedConvexMixtureBivariateEnvelope_mono_K hK)

/-! ## Part 3: Subtrajectory `Finset.range` Sum Bounds & Canonical `d = 1, 2` Specializations -/

/-- Summing `iteratedConvexMixtureSubtrajectoryPrimitiveEnvelope ... s` over all
`s ∈ Finset.range (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K)` is componentwise
bounded by `iteratedConvexMixtureCesaroCumulativePrimitiveEnvelope`. -/
theorem subtrajectory_finsetSum_le_cesaroCumulativePrimitive
    {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J p d : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    (finsetSumExecutionLedger
      (Finset.range (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K))
      (fun s => iteratedConvexMixtureSubtrajectoryPrimitiveEnvelope m B R J p d G lookup D
        C_init C_loop r_step N_ε B_c B_M K s)).Le
      (iteratedConvexMixtureCesaroCumulativePrimitiveEnvelope m B R J p d G lookup D
        C_init C_loop r_step N_ε B_c B_M K) :=
  finsetSumExecutionLedger_range_succ_le_scaleExecutionLedger
    (iteratedConvexMixtureMixingSteps r_step N_ε B_c K) _ _
    (fun _s hs => subtrajectory_le_iteratedConvexMixturePrimitiveEnvelope
      m B R J p d G lookup D C_init C_loop r_step N_ε B_c B_M K hs)

/-- Summing `iteratedConvexMixtureSubtrajectoryUniversalEnvelope ... s` over all
`s ∈ Finset.range (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K)` is componentwise
bounded by `iteratedConvexMixtureCesaroCumulativeUniversalEnvelope`. -/
theorem subtrajectory_finsetSum_le_cesaroCumulativeUniversal
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    (finsetSumExecutionLedger
      (Finset.range (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K))
      (fun s => iteratedConvexMixtureSubtrajectoryUniversalEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K s)).Le
      (iteratedConvexMixtureCesaroCumulativeUniversalEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K) :=
  finsetSumExecutionLedger_range_succ_le_scaleExecutionLedger
    (iteratedConvexMixtureMixingSteps r_step N_ε B_c K) _ _
    (fun _s hs => subtrajectory_le_iteratedConvexMixtureUniversalEnvelope
      m B R J p d C_init C_loop r_step N_ε B_c B_M K hs)

/-- Summing `iteratedConvexMixtureSubtrajectoryPolyEnvelope ... s` over all
`s ∈ Finset.range (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K)` is componentwise
bounded by `iteratedConvexMixtureCesaroCumulativePolyEnvelope`. -/
theorem subtrajectory_finsetSum_le_cesaroCumulativePoly
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    (finsetSumExecutionLedger
      (Finset.range (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K))
      (fun s => iteratedConvexMixtureSubtrajectoryPolyEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K s)).Le
      (iteratedConvexMixtureCesaroCumulativePolyEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K) :=
  finsetSumExecutionLedger_range_succ_le_scaleExecutionLedger
    (iteratedConvexMixtureMixingSteps r_step N_ε B_c K) _ _
    (fun _s hs => subtrajectory_le_iteratedConvexMixturePolyEnvelope
      m B R J p d C_init C_loop r_step N_ε B_c B_M K hs)

/-- Summing `iteratedConvexMixtureSubtrajectoryAsymptoticEnvelope ... s` over all
`s ∈ Finset.range (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K)` is componentwise
bounded by `iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope`. -/
theorem subtrajectory_finsetSum_le_cesaroCumulativeAsymptotic
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    (finsetSumExecutionLedger
      (Finset.range (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K))
      (fun s => iteratedConvexMixtureSubtrajectoryAsymptoticEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K s)).Le
      (iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K) :=
  finsetSumExecutionLedger_range_succ_le_scaleExecutionLedger
    (iteratedConvexMixtureMixingSteps r_step N_ε B_c K) _ _
    (fun _s hs => subtrajectory_le_iteratedConvexMixtureAsymptoticEnvelope
      m B R J p d C_init C_loop r_step N_ε B_c B_M K hs)

/-- Summing `iteratedConvexMixtureSubtrajectoryBivariateEnvelope ... s` over all
`s ∈ Finset.range (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K)` is componentwise
bounded by `iteratedConvexMixtureCesaroCumulativeBivariateEnvelope`. -/
theorem subtrajectory_finsetSum_le_cesaroCumulativeBivariate
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    (finsetSumExecutionLedger
      (Finset.range (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K))
      (fun s => iteratedConvexMixtureSubtrajectoryBivariateEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K s)).Le
      (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope m B R J p d
        C_init C_loop r_step N_ε B_c B_M K) :=
  finsetSumExecutionLedger_range_succ_le_scaleExecutionLedger
    (iteratedConvexMixtureMixingSteps r_step N_ε B_c K) _ _
    (fun _s hs => subtrajectory_le_iteratedConvexMixtureBivariateEnvelope
      m B R J p d C_init C_loop r_step N_ε B_c B_M K hs)

/-- Explicit scalar sum bound for `quantumGates`, `quantumMeasurements`,
`transcriptControllerSteps`, `transcriptTM0Steps`, and `wordGates` across all Cesàro
subtrajectories `s ∈ Finset.range (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K)`. -/
theorem subtrajectory_component_sums_le_cesaroCumulativeBivariate
    (m B R J p d C_init C_loop r_step N_ε B_c B_M K : ℕ) :
    let S_Ces := iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K
    let sub := fun s => iteratedConvexMixtureSubtrajectoryBivariateEnvelope m B R J p d
      C_init C_loop r_step N_ε B_c B_M K s
    let cum := iteratedConvexMixtureCesaroCumulativeBivariateEnvelope m B R J p d
      C_init C_loop r_step N_ε B_c B_M K
    (∑ s ∈ Finset.range S_Ces, (sub s).wordGates) ≤ cum.wordGates ∧
    (∑ s ∈ Finset.range S_Ces, (sub s).transcriptControllerSteps) ≤ cum.transcriptControllerSteps ∧
    (∑ s ∈ Finset.range S_Ces, (sub s).transcriptTM0Steps) ≤ cum.transcriptTM0Steps ∧
    (∑ s ∈ Finset.range S_Ces, (sub s).quantumGates) ≤ cum.quantumGates ∧
    (∑ s ∈ Finset.range S_Ces, (sub s).quantumMeasurements) ≤ cum.quantumMeasurements := by
  have h := subtrajectory_finsetSum_le_cesaroCumulativeBivariate
    m B R J p d C_init C_loop r_step N_ε B_c B_M K
  exact ⟨h.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Canonical 3-state refresh-swap (`d = 1, R = 2, p = 1`) cumulative Cesàro bivariate envelope. -/
def canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope
    (C_init C_loop B N_ε K : ℕ) : TotalExecutionLedger :=
  scaleExecutionLedger
    (iteratedConvexMixtureCesaroSampleCount 1 N_ε 2 K)
    (canonicalSwapRefresh3BivariateEnvelope C_init C_loop B N_ε K)

/-- Canonical 3-state lazy-refresh (`d = 2, R = 3, p = 2`) cumulative Cesàro bivariate envelope. -/
def canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope
    (C_init C_loop B N_ε K : ℕ) : TotalExecutionLedger :=
  scaleExecutionLedger
    (iteratedConvexMixtureCesaroSampleCount 1 N_ε 2 K)
    (canonicalLazyRefresh3BivariateEnvelope C_init C_loop B N_ε K)

theorem iteratedConvexMixture_d1_cesaroCumulativeBivariate_eq_canonicalSwapRefresh3
    (C_init C_loop B N_ε K : ℕ) :
    iteratedConvexMixtureCesaroCumulativeBivariateEnvelope 2 B 1 0 0 1 C_init C_loop 1 N_ε 2 4 K =
      canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope C_init C_loop B N_ε K :=
  rfl

theorem iteratedConvexMixture_d2_cesaroCumulativeBivariate_eq_canonicalLazyRefresh3
    (C_init C_loop B N_ε K : ℕ) :
    iteratedConvexMixtureCesaroCumulativeBivariateEnvelope 2 B 1 0 0 2 C_init C_loop 1 N_ε 2 4 K =
      canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope C_init C_loop B N_ε K :=
  rfl

/-- Cross-regime cumulative Cesàro dominance from `SwapRefresh3` (`d = 1`) to `LazyRefresh3`
(`d = 2`) across `(C_init₁ ≤ C_init₂, C_loop₁ ≤ C_loop₂, B₁ ≤ B₂, N₁ ≤ N₂, K₁ ≤ K₂)`. -/
theorem canonicalSwapRefresh3CesaroCumulative_le_lazyRefresh3
    {C_init₁ C_init₂ C_loop₁ C_loop₂ B₁ B₂ N₁ N₂ K₁ K₂ : ℕ}
    (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂)
    (hB : B₁ ≤ B₂) (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂) :
    (canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope C_init₁ C_loop₁ B₁ N₁ K₁).Le
      (canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope C_init₂ C_loop₂ B₂ N₂ K₂) :=
  scaleExecutionLedger_mono
    ((iteratedConvexMixtureCesaroSampleCount_mono_N_ε hN).trans
      (iteratedConvexMixtureCesaroSampleCount_mono_K hK))
    ((canonicalSwapRefresh3BivariateEnvelope_le_lazyRefresh3 C_init₁ C_loop₁ B₁ N₁ K₁).trans
      (canonicalLazyRefresh3BivariateEnvelope_mono hCi hCl hB hN hK))

/-! ## Part 4: Master Cumulative Cesàro Gate & Host Envelope Synthesis -/

/-- Master synthesis theorem uniting:
1. The five-level cumulative Cesàro execution hierarchy
   `iteratedConvexMixture_cesaroCumulative_five_level_chain`,
2. The `Finset.range (j_mix + 1)` subtrajectory sum bounds across all five complexity levels,
3. `(d, K)`-monotonicity of the cumulative Cesàro envelopes, and
4. The canonical `d = 1` (`SwapRefresh3`) and `d = 2` (`LazyRefresh3`) cumulative Cesàro
   unification and joint `(C_init, C_loop, B, N_ε, K)` dominance. -/
theorem grandDAG_cesaro_cumulative_gate_and_host_envelope_master_synthesis :
    -- (I) Five-level cumulative Cesàro hierarchy & single-trajectory-to-cumulative dominance
    (∀ {n κ : ℕ} {S : CouplingSource (Fin n)}
      (m B R J p d : ℕ)
      (G : GrandRepresentation S κ)
      (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
      (D : GrandNumericalFields n κ)
      (C_init C_loop r_step N_ε B_c B_M K : ℕ),
      R + J = p + 1 →
      (iteratedConvexMixturePrimitiveEnvelope m B R J p d G lookup D
          C_init C_loop r_step N_ε B_c B_M K).Le
        (iteratedConvexMixtureCesaroCumulativePrimitiveEnvelope m B R J p d G lookup D
          C_init C_loop r_step N_ε B_c B_M K) ∧
      (iteratedConvexMixtureCesaroCumulativePrimitiveEnvelope m B R J p d G lookup D
          C_init C_loop r_step N_ε B_c B_M K).Le
        (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope m B R J p d
          C_init C_loop r_step N_ε B_c B_M K)) ∧
    -- (II) Subtrajectory Finset.range sum bounds over all j_mix + 1 sample trajectories
    (∀ {n κ : ℕ} {S : CouplingSource (Fin n)}
      (m B R J p d : ℕ)
      (G : GrandRepresentation S κ)
      (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
      (D : GrandNumericalFields n κ)
      (C_init C_loop r_step N_ε B_c B_M K : ℕ),
      R + J = p + 1 →
      (finsetSumExecutionLedger
        (Finset.range (iteratedConvexMixtureCesaroSampleCount r_step N_ε B_c K))
        (fun s => iteratedConvexMixtureSubtrajectoryPrimitiveEnvelope m B R J p d G lookup D
          C_init C_loop r_step N_ε B_c B_M K s)).Le
        (iteratedConvexMixtureCesaroCumulativeBivariateEnvelope m B R J p d
          C_init C_loop r_step N_ε B_c B_M K)) ∧
    -- (III) Canonical SwapRefresh3 (d = 1) vs. LazyRefresh3 (d = 2) cumulative Cesàro dominance
    (∀ (C_init₁ C_init₂ C_loop₁ C_loop₂ B₁ B₂ N₁ N₂ K₁ K₂ : ℕ),
      C_init₁ ≤ C_init₂ →
      C_loop₁ ≤ C_loop₂ →
      B₁ ≤ B₂ →
      N₁ ≤ N₂ →
      K₁ ≤ K₂ →
      iteratedConvexMixtureCesaroCumulativeBivariateEnvelope 2 B₁ 1 0 0 1 C_init₁ C_loop₁ 1 N₁ 2 4 K₁ =
        canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope C_init₁ C_loop₁ B₁ N₁ K₁ ∧
      iteratedConvexMixtureCesaroCumulativeBivariateEnvelope 2 B₂ 1 0 0 2 C_init₂ C_loop₂ 1 N₂ 2 4 K₂ =
        canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope C_init₂ C_loop₂ B₂ N₂ K₂ ∧
      (canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope C_init₁ C_loop₁ B₁ N₁ K₁).Le
        (canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope C_init₂ C_loop₂ B₂ N₂ K₂)) := by
  refine ⟨fun m B R J p d G lookup D C_init C_loop r_step N_ε B_c B_M K hcap =>
      ⟨iteratedConvexMixturePrimitive_le_cesaroCumulative
         m B R J p d G lookup D C_init C_loop r_step N_ε B_c B_M K,
       (iteratedConvexMixture_cesaroCumulative_five_level_chain
         m B R J p d G lookup D C_init C_loop r_step N_ε B_c B_M K hcap).2.2.2.2.2.2⟩,
    fun m B R J p d G lookup D C_init C_loop r_step N_ε B_c B_M K hcap =>
      (subtrajectory_finsetSum_le_cesaroCumulativePrimitive
         m B R J p d G lookup D C_init C_loop r_step N_ε B_c B_M K).trans
        (iteratedConvexMixture_cesaroCumulative_five_level_chain
          m B R J p d G lookup D C_init C_loop r_step N_ε B_c B_M K hcap).2.2.2.2.2.2,
    fun C_init₁ C_init₂ C_loop₁ C_loop₂ B₁ B₂ N₁ N₂ K₁ K₂ hCi hCl hB hN hK =>
      ⟨rfl, rfl, canonicalSwapRefresh3CesaroCumulative_le_lazyRefresh3 hCi hCl hB hN hK⟩⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCesaroCumulativeGateAndHostEnvelope

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCesaroCumulativeGateAndHostEnvelope
  (scaleExecutionLedger
   scaleExecutionLedger_zero
   scaleExecutionLedger_one
   scaleExecutionLedger_mul
   scaleExecutionLedger_mono_left
   scaleExecutionLedger_mono_right
   scaleExecutionLedger_mono
   le_scaleExecutionLedger_of_pos
   finsetSumExecutionLedger
   finsetSumExecutionLedger_le_scaleExecutionLedger
   finsetSumExecutionLedger_range_succ_le_scaleExecutionLedger
   iteratedConvexMixtureCesaroCumulativePrimitiveEnvelope
   iteratedConvexMixtureCesaroCumulativeUniversalEnvelope
   iteratedConvexMixtureCesaroCumulativePolyEnvelope
   iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope
   iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
   iteratedConvexMixturePrimitive_le_cesaroCumulative
   iteratedConvexMixtureUniversal_le_cesaroCumulative
   iteratedConvexMixturePoly_le_cesaroCumulative
   iteratedConvexMixtureAsymptotic_le_cesaroCumulative
   iteratedConvexMixtureBivariate_le_cesaroCumulative
   iteratedConvexMixture_cesaroCumulative_five_level_chain
   iteratedConvexMixtureCesaroCumulativeUniversalEnvelope_mono_d
   iteratedConvexMixtureCesaroCumulativePolyEnvelope_mono_d
   iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope_mono_d
   iteratedConvexMixtureCesaroCumulativeBivariateEnvelope_mono_d
   iteratedConvexMixtureCesaroCumulativePrimitiveEnvelope_mono_K
   iteratedConvexMixtureCesaroCumulativeUniversalEnvelope_mono_K
   iteratedConvexMixtureCesaroCumulativePolyEnvelope_mono_K
   iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope_mono_K
   iteratedConvexMixtureCesaroCumulativeBivariateEnvelope_mono_K
   subtrajectory_finsetSum_le_cesaroCumulativePrimitive
   subtrajectory_finsetSum_le_cesaroCumulativeUniversal
   subtrajectory_finsetSum_le_cesaroCumulativePoly
   subtrajectory_finsetSum_le_cesaroCumulativeAsymptotic
   subtrajectory_finsetSum_le_cesaroCumulativeBivariate
   subtrajectory_component_sums_le_cesaroCumulativeBivariate
   canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope
   canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope
   iteratedConvexMixture_d1_cesaroCumulativeBivariate_eq_canonicalSwapRefresh3
   iteratedConvexMixture_d2_cesaroCumulativeBivariate_eq_canonicalLazyRefresh3
   canonicalSwapRefresh3CesaroCumulative_le_lazyRefresh3
   grandDAG_cesaro_cumulative_gate_and_host_envelope_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCesaroCumulativeGateAndHostEnvelope
  (scaleExecutionLedger
   scaleExecutionLedger_zero
   scaleExecutionLedger_one
   scaleExecutionLedger_mul
   scaleExecutionLedger_mono_left
   scaleExecutionLedger_mono_right
   scaleExecutionLedger_mono
   le_scaleExecutionLedger_of_pos
   finsetSumExecutionLedger
   finsetSumExecutionLedger_le_scaleExecutionLedger
   finsetSumExecutionLedger_range_succ_le_scaleExecutionLedger
   iteratedConvexMixtureCesaroCumulativePrimitiveEnvelope
   iteratedConvexMixtureCesaroCumulativeUniversalEnvelope
   iteratedConvexMixtureCesaroCumulativePolyEnvelope
   iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope
   iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
   iteratedConvexMixturePrimitive_le_cesaroCumulative
   iteratedConvexMixtureUniversal_le_cesaroCumulative
   iteratedConvexMixturePoly_le_cesaroCumulative
   iteratedConvexMixtureAsymptotic_le_cesaroCumulative
   iteratedConvexMixtureBivariate_le_cesaroCumulative
   iteratedConvexMixture_cesaroCumulative_five_level_chain
   iteratedConvexMixtureCesaroCumulativeUniversalEnvelope_mono_d
   iteratedConvexMixtureCesaroCumulativePolyEnvelope_mono_d
   iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope_mono_d
   iteratedConvexMixtureCesaroCumulativeBivariateEnvelope_mono_d
   iteratedConvexMixtureCesaroCumulativePrimitiveEnvelope_mono_K
   iteratedConvexMixtureCesaroCumulativeUniversalEnvelope_mono_K
   iteratedConvexMixtureCesaroCumulativePolyEnvelope_mono_K
   iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope_mono_K
   iteratedConvexMixtureCesaroCumulativeBivariateEnvelope_mono_K
   subtrajectory_finsetSum_le_cesaroCumulativePrimitive
   subtrajectory_finsetSum_le_cesaroCumulativeUniversal
   subtrajectory_finsetSum_le_cesaroCumulativePoly
   subtrajectory_finsetSum_le_cesaroCumulativeAsymptotic
   subtrajectory_finsetSum_le_cesaroCumulativeBivariate
   subtrajectory_component_sums_le_cesaroCumulativeBivariate
   canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope
   canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope
   iteratedConvexMixture_d1_cesaroCumulativeBivariate_eq_canonicalSwapRefresh3
   iteratedConvexMixture_d2_cesaroCumulativeBivariate_eq_canonicalLazyRefresh3
   canonicalSwapRefresh3CesaroCumulative_le_lazyRefresh3
   grandDAG_cesaro_cumulative_gate_and_host_envelope_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCesaroCumulativeGateAndHostEnvelope
  (scaleExecutionLedger
   scaleExecutionLedger_zero
   scaleExecutionLedger_one
   scaleExecutionLedger_mul
   scaleExecutionLedger_mono_left
   scaleExecutionLedger_mono_right
   scaleExecutionLedger_mono
   le_scaleExecutionLedger_of_pos
   finsetSumExecutionLedger
   finsetSumExecutionLedger_le_scaleExecutionLedger
   finsetSumExecutionLedger_range_succ_le_scaleExecutionLedger
   iteratedConvexMixtureCesaroCumulativePrimitiveEnvelope
   iteratedConvexMixtureCesaroCumulativeUniversalEnvelope
   iteratedConvexMixtureCesaroCumulativePolyEnvelope
   iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope
   iteratedConvexMixtureCesaroCumulativeBivariateEnvelope
   iteratedConvexMixturePrimitive_le_cesaroCumulative
   iteratedConvexMixtureUniversal_le_cesaroCumulative
   iteratedConvexMixturePoly_le_cesaroCumulative
   iteratedConvexMixtureAsymptotic_le_cesaroCumulative
   iteratedConvexMixtureBivariate_le_cesaroCumulative
   iteratedConvexMixture_cesaroCumulative_five_level_chain
   iteratedConvexMixtureCesaroCumulativeUniversalEnvelope_mono_d
   iteratedConvexMixtureCesaroCumulativePolyEnvelope_mono_d
   iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope_mono_d
   iteratedConvexMixtureCesaroCumulativeBivariateEnvelope_mono_d
   iteratedConvexMixtureCesaroCumulativePrimitiveEnvelope_mono_K
   iteratedConvexMixtureCesaroCumulativeUniversalEnvelope_mono_K
   iteratedConvexMixtureCesaroCumulativePolyEnvelope_mono_K
   iteratedConvexMixtureCesaroCumulativeAsymptoticEnvelope_mono_K
   iteratedConvexMixtureCesaroCumulativeBivariateEnvelope_mono_K
   subtrajectory_finsetSum_le_cesaroCumulativePrimitive
   subtrajectory_finsetSum_le_cesaroCumulativeUniversal
   subtrajectory_finsetSum_le_cesaroCumulativePoly
   subtrajectory_finsetSum_le_cesaroCumulativeAsymptotic
   subtrajectory_finsetSum_le_cesaroCumulativeBivariate
   subtrajectory_component_sums_le_cesaroCumulativeBivariate
   canonicalSwapRefresh3CesaroCumulativeBivariateEnvelope
   canonicalLazyRefresh3CesaroCumulativeBivariateEnvelope
   iteratedConvexMixture_d1_cesaroCumulativeBivariate_eq_canonicalSwapRefresh3
   iteratedConvexMixture_d2_cesaroCumulativeBivariate_eq_canonicalLazyRefresh3
   canonicalSwapRefresh3CesaroCumulative_le_lazyRefresh3
   grandDAG_cesaro_cumulative_gate_and_host_envelope_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
