import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGLookupTableSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGTableHostBill
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingTableCost
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGTotalHostComplexity
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.QueryComplexity.DegreeMethod.WorkspaceCleanRelease
import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedHermitianSpectrum
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedStage.CertifiedHermitianSpectrum
open Qatlib.Concepts.QueryComplexity.DegreeMethod.WorkspaceCleanRelease
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# Universal Source-Table Synthesis & Dimension-Only Host/Quantum Execution Envelopes

This module connects the universal `ofBlock`-free decision-tree synthesizer
(`GrandDAGLookupTableSynthesis`) with the bit-level descriptor bill and host scale `U`
(`GrandDAGTableHostBill`), the rolling-table construction cost calculus
(`GrandDAGRollingTableCost`), and the 12-component total host and quantum execution
complexity ledger (`GrandDAGTotalHostComplexity`).

For any finite classical coupling source `S : CouplingSource (Fin n)` with grand
representation `G : GrandRepresentation S κ`, any slot lookup
`lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n)`, and any numerical fields
`D : GrandNumericalFields n κ` fitting in `(m, B, R, J)` bit-widths, it provides:

1. **Explicit Dimension-Only Node Bounds** (`synthImageNodeBound`, `synthPreimageNodeBound`,
   `synthProbNodeBound`, `synthRatioNodeBound`, `nodes_synthImageTable_le`,
   `nodes_synthPreimageTable_le`, `nodes_synthProbTable_le`, `nodes_synthRatioTable_le`):
   Closed-form node bounds depending only on `(m, B, R, J)` and independent of the
   particular source `(G, lookup, D)`.
2. **Explicit Dimension-Only Universal Cost Envelopes**
   (`universalPrimitiveDescriptorBillBound`, `universalHostScaleUBound`,
   `universalSlotTableNodeBound`, `universalLeafArrayTableNodeBound`,
   `universalScannerTableNodeBound`, `universalCleanupWidthBound`,
   `universalWordGateBound`, `universalDriverBudgetBitsBound`,
   `universalInitialEmitBudgetBound`, `universalMaxControllerStepsBound`,
   `universalRollingStepBound`, `universalRollingWidthBound`,
   `universalRollingLiveBitBound`, `universalExecutionEnvelope`):
   Closed-form host descriptor, scale, rolling-table construction, driver bit-budget,
   raw TM0 step, and quantum gate/measurement envelopes parameterized purely by
   `(m, B, R, J, C_init, C_loop, p, k, b, j)`.
3. **Monotonicity & Synthesized-Table Domination Lemmas**
   (`synth_primitiveDescriptorBill_le`, `synth_hostScaleU_le`,
   `synth_rollingStepCost_le`, `synth_rollingWidthCost_le`,
   `synth_rollingLiveBitCost_le`, `synth_primitiveExecutionEnvelope_le`):
   Proves that the synthesized primitive tables for any `(G, lookup, D)` are bounded
   by the dimension-only universal envelopes.
4. **Flagship Universal Endpoints (Zero External `TableBlock` or `General.Matches` Hypotheses)**
   (`universal_host_bill_and_driver_budget_endpoint`,
   `universal_rolling_cost_endpoint`,
   `universal_total_host_and_quantum_execution_endpoint`):
   End-to-end host descriptor bill, rolling-table construction, raw TM0 transcript,
   and quantum trace complexity theorems directly for any `(G, lookup, D)`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGUniversalHostAndTableSynthesis
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Turing

open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingCost
open GrandDAGScan GrandObserved
open RegisteredScanMass RegisteredScanCleanupLayout
open RegisteredScanController RegisteredScanFiniteSourcePlan
open RegisteredScanExternalEventStep RegisteredScanExternalTranscript
open RegisteredScanPrimitiveTableBudget GrandDAGTableHostBill
open GrandDAGLookupTableSynthesis GrandDAGTotalHostComplexity RegisteredScan
open RegisteredScanDriverLoopTrace (FirstEvent)
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Explicit Dimension-Only Node Bounds for Synthesized Primitive Tables -/

/-- Closed-form upper bound on `(synthImageTable G m R).nodes` depending only on `(m, R)`. -/
def synthImageNodeBound (m R : ℕ) : ℕ :=
  2 ^ (m + R) * (3 * m + 2)

/-- Closed-form upper bound on `(synthPreimageTable m R J lookup).nodes` depending only on `(m, R, J)`. -/
def synthPreimageNodeBound (m R J : ℕ) : ℕ :=
  2 ^ (m + R + J) * (3 * (m + 1) + 2)

/-- Closed-form upper bound on `(synthProbTable D R B).nodes` depending only on `(R, B)`. -/
def synthProbNodeBound (R B : ℕ) : ℕ :=
  2 ^ R * (3 * (2 * B) + 2)

/-- Closed-form upper bound on `(synthRatioTable D m B).nodes` depending only on `(m, B)`. -/
def synthRatioNodeBound (m B : ℕ) : ℕ :=
  2 ^ (2 * m) * (3 * (2 * B) + 2)

/-- `(synthImageTable G m R).nodes` is bounded above by `synthImageNodeBound m R`. -/
theorem nodes_synthImageTable_le {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (m R : ℕ) :
    (synthImageTable G m R).nodes ≤ synthImageNodeBound m R :=
  synthTable_nodes_le (m + R) m (imageSpec G m R)

/-- `(synthPreimageTable m R J lookup).nodes` is bounded above by `synthPreimageNodeBound m R J`. -/
theorem nodes_synthPreimageTable_le {n κ : ℕ} (m R J : ℕ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n)) :
    (synthPreimageTable m R J lookup).nodes ≤ synthPreimageNodeBound m R J :=
  synthTable_nodes_le (m + R + J) (m + 1) (preimageSpec m R J lookup)

/-- `(synthProbTable D R B).nodes` is bounded above by `synthProbNodeBound R B`. -/
theorem nodes_synthProbTable_le {n κ : ℕ}
    (D : GrandNumericalFields n κ) (R B : ℕ) :
    (synthProbTable D R B).nodes ≤ synthProbNodeBound R B :=
  synthTable_nodes_le R (2 * B) (probSpec D R B)

/-- `(synthRatioTable D m B).nodes` is bounded above by `synthRatioNodeBound m B`. -/
theorem nodes_synthRatioTable_le {n κ : ℕ}
    (D : GrandNumericalFields n κ) (m B : ℕ) :
    (synthRatioTable D m B).nodes ≤ synthRatioNodeBound m B :=
  synthTable_nodes_le (2 * m) (2 * B) (ratioSpec D m B)

/-! ## Part 2: Explicit Dimension-Only Universal Cost Envelopes -/

/-- Dimension-only upper bound on the four-table primitive descriptor bit-bill `D_prim`. -/
def universalPrimitiveDescriptorBillBound (m B R J : ℕ) : ℕ :=
  tableBlockBitBill (m + R) (synthImageNodeBound m R) m +
    tableBlockBitBill (m + R + J) (synthPreimageNodeBound m R J) (m + 1) +
    tableBlockBitBill R (synthProbNodeBound R B) (2 * B) +
    tableBlockBitBill (2 * m) (synthRatioNodeBound m B) (2 * B)

/-- Dimension-only upper bound on the parameterized host scale `hostScaleU`. -/
def universalHostScaleUBound (m B R J k b j : ℕ) : ℕ :=
  2 + universalPrimitiveDescriptorBillBound m B R J +
    m + R + J + B + k + b + (2 ^ R * 2 ^ J) + (natBits j).length

/-- Dimension-only upper bound on `slotTableNodeBound`. -/
def universalSlotTableNodeBound (m B R J k : ℕ) : ℕ :=
  synthProbNodeBound R B + synthPreimageNodeBound m R J + synthRatioNodeBound m B +
    22 * B ^ 2 + 63 * B + 20 * (k + 2 * B) ^ 2 + 6 * (k + 2 * B) + 3 * m + 15

/-- Dimension-only upper bound on `leafArrayTableNodeBound`. -/
def universalLeafArrayTableNodeBound (m B R J p k : ℕ) : ℕ :=
  1 + slots p * universalSlotTableNodeBound m B R J k

/-- Dimension-only upper bound on `scannerTableNodeBound`. -/
def universalScannerTableNodeBound (m R J : ℕ) : ℕ :=
  synthImageNodeBound m R + 1 +
    2 ^ J * (synthPreimageNodeBound m R J + 3 * m + 4 + 3 * J)

/-- Dimension-only upper bound on `countFrameWidthBound`. -/
def universalCountFrameWidthBound (m B R J p k b : ℕ) : ℕ :=
  layerWidthBound (k + 1) p b + (m + universalLeafArrayTableNodeBound m B R J p k)

/-- Dimension-only upper bound on the physical cleanup layout width `L`. -/
def universalCleanupWidthBound (m B R J p k b : ℕ) : ℕ :=
  let w := massWidth (k + 1) p
  (2 * w + (256 * b * (w + b + 3) ^ 2 + 10 * w + 65 * b + 65) + 16 * b + 19) +
    (bankWidth (k + 1) p + RegisteredScanChooser.nodeCount (k + 1) p) +
    (m + universalLeafArrayTableNodeBound m B R J p k) +
    (m + (synthPreimageNodeBound m R J + universalScannerTableNodeBound m R J))

/-- Dimension-only upper bound on the partial-cleanup gate-word length `W'.length`. -/
def universalWordGateBound (m B R J p k b : ℕ) : ℕ :=
  2 * (30 * universalLeafArrayTableNodeBound m B R J p k +
      slots p * (k + 1)) +
    (p + 1) * RegisteredScanDepth.stageGateBound (k + 1) p b + 2 * p +
    (30 * (synthPreimageNodeBound m R J + universalScannerTableNodeBound m R J) + 2 * m + J)

/-- Dimension-only upper bound on the classical driver-loop bit budget `budgetBits W' ws V j`. -/
def universalDriverBudgetBitsBound (m B R J p k b j : ℕ) : ℕ :=
  let L_bound := universalCleanupWidthBound m B R J p k b
  let G_bound := universalWordGateBound m B R J p k b
  (G_bound + 3 * m) * (7 + 2 * (natBits L_bound).length) +
    R * (1 + (natBits L_bound).length) +
    (natBits L_bound).length + (natBits j).length + 16

/-- Dimension-only upper bound on the initial-emitter bit budget `RegisteredScanInitialEmit.budget W' ws V j`. -/
def universalInitialEmitBudgetBound (m B R J p k b j : ℕ) : ℕ :=
  let G_bound := universalWordGateBound m B R J p k b
  3 * universalDriverBudgetBitsBound m B R J p k b j +
    45 * (G_bound + 3 * m) + 28 * R + 110

/-- Dimension-only upper bound on the cumulative controller step count `k₀ + totalSteps`. -/
def universalMaxControllerStepsBound (m B R J p k b j : ℕ) : ℕ :=
  j * (universalWordGateBound m B R J p k b + 3 * m + 4 * R + 4) + 2

/-- Dimension-only upper bound on the rolling-table construction step count `fullSourceStepBound`. -/
def universalRollingStepBound (m B R J k b : ℕ) : ℕ :=
  let nSlot := universalSlotTableNodeBound m B R J k
  let nArr := 1 + (2 ^ R * 2 ^ J) * nSlot
  let oArr := GrandDAGCounts.OutputWidth R J k
  let wMass := massWidth (k + 1) (R + J)
  let nScan := universalScannerTableNodeBound m R J
  dataRecordCount m nSlot (k + 1) +
    dataRecordCount m nArr oArr +
    dataRecordCount m nArr oArr +
    dataRecordCount (bankWidth (k + 1) (R + J))
      (RegisteredScanChooser.nodeCount (k + 1) (R + J)) (2 * wMass) +
    dataRecordCount (2 * wMass) (arithmeticNodeBound wMass b)
      (RegisteredArithmetic.outputWidth b) +
    dataRecordCount (2 * wMass) (RegisteredCompare.nodes wMass) 1 +
    dataRecordCount (m + R + J) (synthPreimageNodeBound m R J) m +
    dataRecordCount (m + R) nScan (m + J) +
    dataRecordCount (m + R) nScan (m + J)

/-- Dimension-only upper bound on the rolling-table record bit-width `fullSourceWidthBound`. -/
def universalRollingWidthBound (m B R J k b : ℕ) : ℕ :=
  nodeRecordBitBound (32 * universalRollingStepBound m B R J k b)

/-- Dimension-only upper bound on the rolling-table peak live bits `fullSourceLiveBitBound`. -/
def universalRollingLiveBitBound (m B R J k b : ℕ) : ℕ :=
  let M := 32 * universalRollingStepBound m B R J k b
  tableBlockBitBill M M M + dataBitBill M M M M

/-- Dimension-only 12-component total host and quantum execution complexity envelope. -/
def universalExecutionEnvelope (m B R J C_init C_loop p k b j : ℕ) : TotalExecutionLedger :=
  let G_bound := universalWordGateBound m B R J p k b
  let B_emit := universalInitialEmitBudgetBound m B R J p k b j
  let B_loop := universalDriverBudgetBitsBound m B R J p k b j
  let S_ctrl := universalMaxControllerStepsBound m B R J p k b j
  { descriptorBits := universalPrimitiveDescriptorBillBound m B R J
    hostScale := universalHostScaleUBound m B R J k b j
    layoutWidth := universalCleanupWidthBound m B R J p k b
    wordGates := G_bound
    initialEmitBudgetBits := B_emit
    driverLoopBudgetBits := B_loop
    initialEmitTM0Steps := C_init * S_ctrl * B_emit ^ 12
    transcriptControllerSteps := S_ctrl
    transcriptTM0Steps := C_loop * S_ctrl * B_loop ^ 3
    quantumQueries := 0
    quantumGates := j * (G_bound + R + 3 * m)
    quantumMeasurements := j * R }

/-! ## Part 3: Monotonicity & Synthesized-Table Domination Lemmas -/

/-- `ExternalStepRunsBounded` is monotone in the bit-budget bound `B_bound`. -/
theorem ExternalStepRunsBounded.mono {N : ℕ} {qG qM : ℕ}
    {MG : TM0.Machine Symbol (Fin (qG + 1))}
    {MM : TM0.Machine Symbol (Fin (qM + 1))}
    {C B₁ B₂ : ℕ} {W : List FiniteGateCode} {ws : List (Fin N)}
    {V : List FiniteGateCode}
    {ev₁ : Event N} {st₁ : State N} {fb : Option (Fin 2)}
    {k : ℕ} {ev₂ : Event N} {st₂ : State N}
    (h : ExternalStepRunsBounded MG MM C B₁ W ws V ev₁ st₁ fb k ev₂ st₂)
    (hB : B₁ ≤ B₂) :
    ExternalStepRunsBounded MG MM C B₂ W ws V ev₁ st₁ fb k ev₂ st₂ := by
  have hle : C * k * B₁ ^ 3 ≤ C * k * B₂ ^ 3 :=
    Nat.mul_le_mul_left (C * k) (Nat.pow_le_pow_left hB 3)
  cases ev₁ with
  | silent => exact h
  | finish => exact h
  | gate g =>
    cases st₁ with
    | pending _ _ => exact h
    | finished => exact h
    | running ts =>
      cases fb with
      | some _ => exact h
      | none =>
        dsimp only [ExternalStepRunsBounded] at h ⊢
        exact runs_mono h hle hle
  | measure w =>
    cases st₁ with
    | running _ => exact h
    | finished => exact h
    | pending w' tasks =>
      rcases tasks with _ | ⟨t, ts⟩
      · exact h
      · cases t with
        | word _ => exact h
        | «repeat» _ => exact h
        | erase rest =>
          cases fb with
          | none => exact h
          | some o =>
            dsimp only [ExternalStepRunsBounded] at h ⊢
            exact runs_mono h hle hle

/-- `ExternalTranscriptRunsBounded` is monotone in the bit-budget bound `B_bound`. -/
theorem ExternalTranscriptRunsBounded.mono {N : ℕ} {qG qM : ℕ}
    {MG : TM0.Machine Symbol (Fin (qG + 1))}
    {MM : TM0.Machine Symbol (Fin (qM + 1))}
    {C B₁ B₂ : ℕ} {W : List FiniteGateCode} {ws : List (Fin N)}
    {V : List FiniteGateCode} {j : ℕ}
    {ev₁ : Event N} {st₁ : State N} {fbs : List (Option (Fin 2))}
    {total : ℕ} {ev₂ : Event N} {st₂ : State N}
    (h : ExternalTranscriptRunsBounded MG MM C B₁ W ws V j ev₁ st₁ fbs total ev₂ st₂)
    (hB : B₁ ≤ B₂) :
    ExternalTranscriptRunsBounded MG MM C B₂ W ws V j ev₁ st₁ fbs total ev₂ st₂ := by
  induction h with
  | nil ev st hfuel =>
    exact .nil ev st hfuel
  | cons hstep hfuel hrun _ ih =>
    exact .cons hstep hfuel (ExternalStepRunsBounded.mono hrun hB) ih

theorem primitiveDescriptorBillBound_le_universal {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (hImg : imageT.nodes ≤ synthImageNodeBound m R)
    (hPre : preT.nodes ≤ synthPreimageNodeBound m R J)
    (hProb : probT.nodes ≤ synthProbNodeBound R B)
    (hRatio : ratioT.nodes ≤ synthRatioNodeBound m B) :
    primitiveDescriptorBillBound imageT preT probT ratioT ≤
      universalPrimitiveDescriptorBillBound m B R J := by
  have h1 := tableBlockBitBill_mono (Nat.le_refl (m + R)) hImg (Nat.le_refl m)
  have h2 := tableBlockBitBill_mono (Nat.le_refl (m + R + J)) hPre (Nat.le_refl (m + 1))
  have h3 := tableBlockBitBill_mono (Nat.le_refl R) hProb (Nat.le_refl (2 * B))
  have h4 := tableBlockBitBill_mono (Nat.le_refl (2 * m)) hRatio (Nat.le_refl (2 * B))
  dsimp only [primitiveDescriptorBillBound, universalPrimitiveDescriptorBillBound]
  omega

theorem hostScaleUBound_le_universal {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k b j : ℕ)
    (hImg : imageT.nodes ≤ synthImageNodeBound m R)
    (hPre : preT.nodes ≤ synthPreimageNodeBound m R J)
    (hProb : probT.nodes ≤ synthProbNodeBound R B)
    (hRatio : ratioT.nodes ≤ synthRatioNodeBound m B) :
    hostScaleUBound imageT preT probT ratioT k b j ≤
      universalHostScaleUBound m B R J k b j := by
  have h := primitiveDescriptorBillBound_le_universal imageT preT probT ratioT
    hImg hPre hProb hRatio
  dsimp only [hostScaleUBound, universalHostScaleUBound]
  omega

theorem slotTableNodeBound_le_universal {m B R J : ℕ}
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k : ℕ)
    (hPre : preT.nodes ≤ synthPreimageNodeBound m R J)
    (hProb : probT.nodes ≤ synthProbNodeBound R B)
    (hRatio : ratioT.nodes ≤ synthRatioNodeBound m B) :
    slotTableNodeBound preT probT ratioT k ≤
      universalSlotTableNodeBound m B R J k := by
  dsimp only [slotTableNodeBound, universalSlotTableNodeBound]
  omega

theorem leafArrayTableNodeBound_le_universal {m B R J : ℕ}
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (p k : ℕ)
    (hPre : preT.nodes ≤ synthPreimageNodeBound m R J)
    (hProb : probT.nodes ≤ synthProbNodeBound R B)
    (hRatio : ratioT.nodes ≤ synthRatioNodeBound m B) :
    leafArrayTableNodeBound preT probT ratioT p k ≤
      universalLeafArrayTableNodeBound m B R J p k := by
  have hs := slotTableNodeBound_le_universal preT probT ratioT k hPre hProb hRatio
  have hmul := Nat.mul_le_mul_left (slots p) hs
  dsimp only [leafArrayTableNodeBound, universalLeafArrayTableNodeBound]
  omega

theorem scannerTableNodeBound_le_universal {m R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (hImg : imageT.nodes ≤ synthImageNodeBound m R)
    (hPre : preT.nodes ≤ synthPreimageNodeBound m R J) :
    scannerTableNodeBound imageT preT ≤
      universalScannerTableNodeBound m R J := by
  have hmul :
      2 ^ J * (preT.nodes + 3 * m + 4 + 3 * J) ≤
        2 ^ J * (synthPreimageNodeBound m R J + 3 * m + 4 + 3 * J) :=
    Nat.mul_le_mul_left (2 ^ J) (by omega)
  dsimp only [scannerTableNodeBound, universalScannerTableNodeBound]
  omega

theorem countFrameWidthBound_le_universal {m B R J : ℕ}
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (p k b : ℕ)
    (hPre : preT.nodes ≤ synthPreimageNodeBound m R J)
    (hProb : probT.nodes ≤ synthProbNodeBound R B)
    (hRatio : ratioT.nodes ≤ synthRatioNodeBound m B) :
    countFrameWidthBound preT probT ratioT p k b ≤
      universalCountFrameWidthBound m B R J p k b := by
  have hleaf := leafArrayTableNodeBound_le_universal preT probT ratioT p k hPre hProb hRatio
  dsimp only [countFrameWidthBound, universalCountFrameWidthBound]
  omega

theorem primitiveCleanupWidthBound_le_universal {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (p k b : ℕ)
    (hImg : imageT.nodes ≤ synthImageNodeBound m R)
    (hPre : preT.nodes ≤ synthPreimageNodeBound m R J)
    (hProb : probT.nodes ≤ synthProbNodeBound R B)
    (hRatio : ratioT.nodes ≤ synthRatioNodeBound m B) :
    primitiveCleanupWidthBound imageT preT probT ratioT p k b ≤
      universalCleanupWidthBound m B R J p k b := by
  have hleaf := leafArrayTableNodeBound_le_universal preT probT ratioT p k hPre hProb hRatio
  have hscan := scannerTableNodeBound_le_universal imageT preT hImg hPre
  dsimp only [primitiveCleanupWidthBound, universalCleanupWidthBound]
  omega

theorem primitiveWordGateBound_le_universal {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (p k b : ℕ)
    (hImg : imageT.nodes ≤ synthImageNodeBound m R)
    (hPre : preT.nodes ≤ synthPreimageNodeBound m R J)
    (hProb : probT.nodes ≤ synthProbNodeBound R B)
    (hRatio : ratioT.nodes ≤ synthRatioNodeBound m B) :
    primitiveWordGateBound imageT preT probT ratioT p k b ≤
      universalWordGateBound m B R J p k b := by
  have hleaf := leafArrayTableNodeBound_le_universal preT probT ratioT p k hPre hProb hRatio
  have hscan := scannerTableNodeBound_le_universal imageT preT hImg hPre
  dsimp only [primitiveWordGateBound, universalWordGateBound]
  omega

theorem primitiveDriverBudgetBitsBound_le_universal {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (p k b j : ℕ)
    (hImg : imageT.nodes ≤ synthImageNodeBound m R)
    (hPre : preT.nodes ≤ synthPreimageNodeBound m R J)
    (hProb : probT.nodes ≤ synthProbNodeBound R B)
    (hRatio : ratioT.nodes ≤ synthRatioNodeBound m B) :
    primitiveDriverBudgetBitsBound imageT preT probT ratioT p k b j ≤
      universalDriverBudgetBitsBound m B R J p k b j := by
  have hL := primitiveCleanupWidthBound_le_universal imageT preT probT ratioT p k b
    hImg hPre hProb hRatio
  have hG := primitiveWordGateBound_le_universal imageT preT probT ratioT p k b
    hImg hPre hProb hRatio
  have hL_bits := RegisteredScanDriverLoopStorage.field_mono hL
  have hmul1 :
      (primitiveWordGateBound imageT preT probT ratioT p k b + 3 * m) *
        (7 + 2 * (natBits (primitiveCleanupWidthBound imageT preT probT ratioT p k b)).length) ≤
        (universalWordGateBound m B R J p k b + 3 * m) *
          (7 + 2 * (natBits (universalCleanupWidthBound m B R J p k b)).length) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hmul2 :
      R * (1 + (natBits (primitiveCleanupWidthBound imageT preT probT ratioT p k b)).length) ≤
        R * (1 + (natBits (universalCleanupWidthBound m B R J p k b)).length) :=
    Nat.mul_le_mul_left R (by omega)
  dsimp only [primitiveDriverBudgetBitsBound, universalDriverBudgetBitsBound]
  omega

theorem primitiveInitialEmitBudgetBound_le_universal {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (p k b j : ℕ)
    (hImg : imageT.nodes ≤ synthImageNodeBound m R)
    (hPre : preT.nodes ≤ synthPreimageNodeBound m R J)
    (hProb : probT.nodes ≤ synthProbNodeBound R B)
    (hRatio : ratioT.nodes ≤ synthRatioNodeBound m B) :
    primitiveInitialEmitBudgetBound imageT preT probT ratioT p k b j ≤
      universalInitialEmitBudgetBound m B R J p k b j := by
  have hD := primitiveDriverBudgetBitsBound_le_universal imageT preT probT ratioT p k b j
    hImg hPre hProb hRatio
  have hG := primitiveWordGateBound_le_universal imageT preT probT ratioT p k b
    hImg hPre hProb hRatio
  dsimp only [primitiveInitialEmitBudgetBound, universalInitialEmitBudgetBound]
  omega

theorem maxControllerStepsBound_le_universal {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (p k b j : ℕ)
    (hImg : imageT.nodes ≤ synthImageNodeBound m R)
    (hPre : preT.nodes ≤ synthPreimageNodeBound m R J)
    (hProb : probT.nodes ≤ synthProbNodeBound R B)
    (hRatio : ratioT.nodes ≤ synthRatioNodeBound m B) :
    maxControllerStepsBound imageT preT probT ratioT p k b j ≤
      universalMaxControllerStepsBound m B R J p k b j := by
  have hG := primitiveWordGateBound_le_universal imageT preT probT ratioT p k b
    hImg hPre hProb hRatio
  have hmul :
      j * (primitiveWordGateBound imageT preT probT ratioT p k b + 3 * m + 4 * R + 4) ≤
        j * (universalWordGateBound m B R J p k b + 3 * m + 4 * R + 4) :=
    Nat.mul_le_mul_left j (by omega)
  dsimp only [maxControllerStepsBound, universalMaxControllerStepsBound]
  omega

theorem fullSourceStepBound_le_universal {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k b : ℕ)
    (hImg : imageT.nodes ≤ synthImageNodeBound m R)
    (hPre : preT.nodes ≤ synthPreimageNodeBound m R J)
    (hProb : probT.nodes ≤ synthProbNodeBound R B)
    (hRatio : ratioT.nodes ≤ synthRatioNodeBound m B) :
    fullSourceStepBound imageT preT probT ratioT k b ≤
      universalRollingStepBound m B R J k b := by
  have hslot := slotTableNodeBound_le_universal preT probT ratioT k hPre hProb hRatio
  have harr := Nat.mul_le_mul_left (2 ^ R * 2 ^ J) hslot
  have hscan := scannerTableNodeBound_le_universal imageT preT hImg hPre
  dsimp only [fullSourceStepBound, universalRollingStepBound, dataRecordCount]
  omega

theorem fullSourceWidthBound_le_universal {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k b : ℕ)
    (hImg : imageT.nodes ≤ synthImageNodeBound m R)
    (hPre : preT.nodes ≤ synthPreimageNodeBound m R J)
    (hProb : probT.nodes ≤ synthProbNodeBound R B)
    (hRatio : ratioT.nodes ≤ synthRatioNodeBound m B) :
    fullSourceWidthBound imageT preT probT ratioT k b ≤
      universalRollingWidthBound m B R J k b := by
  have hS := fullSourceStepBound_le_universal imageT preT probT ratioT k b
    hImg hPre hProb hRatio
  exact nodeRecordBitBound_mono (Nat.mul_le_mul_left 32 hS)

theorem fullSourceLiveBitBound_le_universal {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k b : ℕ)
    (hImg : imageT.nodes ≤ synthImageNodeBound m R)
    (hPre : preT.nodes ≤ synthPreimageNodeBound m R J)
    (hProb : probT.nodes ≤ synthProbNodeBound R B)
    (hRatio : ratioT.nodes ≤ synthRatioNodeBound m B) :
    fullSourceLiveBitBound imageT preT probT ratioT k b ≤
      universalRollingLiveBitBound m B R J k b := by
  have hS := fullSourceStepBound_le_universal imageT preT probT ratioT k b
    hImg hPre hProb hRatio
  have hM : 32 * fullSourceStepBound imageT preT probT ratioT k b ≤
      32 * universalRollingStepBound m B R J k b :=
    Nat.mul_le_mul_left 32 hS
  exact Nat.add_le_add (tableBlockBitBill_mono hM hM hM) (dataBitBill_mono hM hM hM hM)

/-- Descriptor bit-bill bound for the synthesized primitive tables of any `(G, lookup, D)`. -/
theorem synth_primitiveDescriptorBill_le {n κ m B R J : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ) :
    primitiveDescriptorBill
      (synthImageTable G m R)
      (synthPreimageTable m R J lookup)
      (synthProbTable D R B)
      (synthRatioTable D m B) ≤
      universalPrimitiveDescriptorBillBound m B R J :=
  (primitiveDescriptorBill_le_bound
    (synthImageTable G m R)
    (synthPreimageTable m R J lookup)
    (synthProbTable D R B)
    (synthRatioTable D m B)).trans
    (primitiveDescriptorBillBound_le_universal
      (synthImageTable G m R)
      (synthPreimageTable m R J lookup)
      (synthProbTable D R B)
      (synthRatioTable D m B)
      (nodes_synthImageTable_le G m R)
      (nodes_synthPreimageTable_le m R J lookup)
      (nodes_synthProbTable_le D R B)
      (nodes_synthRatioTable_le D m B))

/-- Host scale `hostScaleU` bound for the synthesized primitive tables of any `(G, lookup, D)`. -/
theorem synth_hostScaleU_le {n κ m B R J : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (k b j : ℕ) :
    hostScaleU
      (synthImageTable G m R)
      (synthPreimageTable m R J lookup)
      (synthProbTable D R B)
      (synthRatioTable D m B)
      k b j ≤
      universalHostScaleUBound m B R J k b j :=
  (hostScaleU_le_bound
    (synthImageTable G m R)
    (synthPreimageTable m R J lookup)
    (synthProbTable D R B)
    (synthRatioTable D m B) k b j).trans
    (hostScaleUBound_le_universal
      (synthImageTable G m R)
      (synthPreimageTable m R J lookup)
      (synthProbTable D R B)
      (synthRatioTable D m B) k b j
      (nodes_synthImageTable_le G m R)
      (nodes_synthPreimageTable_le m R J lookup)
      (nodes_synthProbTable_le D R B)
      (nodes_synthRatioTable_le D m B))

/-- Rolling-table step bound for the synthesized primitive tables of any `(G, lookup, D)`. -/
theorem synth_rollingStepCost_le {n κ m B R J : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (k b : ℕ) :
    fullSourceStepBound
      (synthImageTable G m R)
      (synthPreimageTable m R J lookup)
      (synthProbTable D R B)
      (synthRatioTable D m B) k b ≤
      universalRollingStepBound m B R J k b :=
  fullSourceStepBound_le_universal
    (synthImageTable G m R)
    (synthPreimageTable m R J lookup)
    (synthProbTable D R B)
    (synthRatioTable D m B) k b
    (nodes_synthImageTable_le G m R)
    (nodes_synthPreimageTable_le m R J lookup)
    (nodes_synthProbTable_le D R B)
    (nodes_synthRatioTable_le D m B)

/-- Rolling-table width bound for the synthesized primitive tables of any `(G, lookup, D)`. -/
theorem synth_rollingWidthCost_le {n κ m B R J : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (k b : ℕ) :
    fullSourceWidthBound
      (synthImageTable G m R)
      (synthPreimageTable m R J lookup)
      (synthProbTable D R B)
      (synthRatioTable D m B) k b ≤
      universalRollingWidthBound m B R J k b :=
  fullSourceWidthBound_le_universal
    (synthImageTable G m R)
    (synthPreimageTable m R J lookup)
    (synthProbTable D R B)
    (synthRatioTable D m B) k b
    (nodes_synthImageTable_le G m R)
    (nodes_synthPreimageTable_le m R J lookup)
    (nodes_synthProbTable_le D R B)
    (nodes_synthRatioTable_le D m B)

/-- Rolling-table peak live-bit bound for the synthesized primitive tables of any `(G, lookup, D)`. -/
theorem synth_rollingLiveBitCost_le {n κ m B R J : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (k b : ℕ) :
    fullSourceLiveBitBound
      (synthImageTable G m R)
      (synthPreimageTable m R J lookup)
      (synthProbTable D R B)
      (synthRatioTable D m B) k b ≤
      universalRollingLiveBitBound m B R J k b :=
  fullSourceLiveBitBound_le_universal
    (synthImageTable G m R)
    (synthPreimageTable m R J lookup)
    (synthProbTable D R B)
    (synthRatioTable D m B) k b
    (nodes_synthImageTable_le G m R)
    (nodes_synthPreimageTable_le m R J lookup)
    (nodes_synthProbTable_le D R B)
    (nodes_synthRatioTable_le D m B)

/-- `BoundedBy` certificate for `fullSourceRollingCost` on the synthesized primitive tables
with respect to `(universalRollingStepBound, universalRollingWidthBound, universalRollingLiveBitBound)`. -/
theorem synth_fullSourceRollingCost_bounded {n κ m B R J : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (k b : ℕ) :
    (fullSourceRollingCost
      (synthImageTable G m R)
      (synthPreimageTable m R J lookup)
      (synthProbTable D R B)
      (synthRatioTable D m B) k b).BoundedBy
      (universalRollingStepBound m B R J k b)
      (universalRollingWidthBound m B R J k b)
      (universalRollingLiveBitBound m B R J k b) :=
  (fullSourceRollingCost_bounded
    (synthImageTable G m R)
    (synthPreimageTable m R J lookup)
    (synthProbTable D R B)
    (synthRatioTable D m B) k b).mono
    (synth_rollingStepCost_le G lookup D k b)
    (synth_rollingWidthCost_le G lookup D k b)
    (synth_rollingLiveBitCost_le G lookup D k b)

/-- Componentwise domination of `primitiveExecutionEnvelope` on the synthesized tables
by the dimension-only `universalExecutionEnvelope`. -/
theorem synth_primitiveExecutionEnvelope_le {n κ m B R J : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop p k b j : ℕ) :
    TotalExecutionLedger.Le
      (primitiveExecutionEnvelope
        (synthImageTable G m R)
        (synthPreimageTable m R J lookup)
        (synthProbTable D R B)
        (synthRatioTable D m B)
        C_init C_loop p k b j)
      (universalExecutionEnvelope m B R J C_init C_loop p k b j) := by
  have hImg := nodes_synthImageTable_le G m R
  have hPre := nodes_synthPreimageTable_le m R J lookup
  have hProb := nodes_synthProbTable_le D R B
  have hRatio := nodes_synthRatioTable_le D m B
  have hD := primitiveDescriptorBillBound_le_universal
    (synthImageTable G m R) (synthPreimageTable m R J lookup)
    (synthProbTable D R B) (synthRatioTable D m B) hImg hPre hProb hRatio
  have hU := hostScaleUBound_le_universal
    (synthImageTable G m R) (synthPreimageTable m R J lookup)
    (synthProbTable D R B) (synthRatioTable D m B) k b j hImg hPre hProb hRatio
  have hL := primitiveCleanupWidthBound_le_universal
    (synthImageTable G m R) (synthPreimageTable m R J lookup)
    (synthProbTable D R B) (synthRatioTable D m B) p k b hImg hPre hProb hRatio
  have hG := primitiveWordGateBound_le_universal
    (synthImageTable G m R) (synthPreimageTable m R J lookup)
    (synthProbTable D R B) (synthRatioTable D m B) p k b hImg hPre hProb hRatio
  have hBemit := primitiveInitialEmitBudgetBound_le_universal
    (synthImageTable G m R) (synthPreimageTable m R J lookup)
    (synthProbTable D R B) (synthRatioTable D m B) p k b j hImg hPre hProb hRatio
  have hBloop := primitiveDriverBudgetBitsBound_le_universal
    (synthImageTable G m R) (synthPreimageTable m R J lookup)
    (synthProbTable D R B) (synthRatioTable D m B) p k b j hImg hPre hProb hRatio
  have hSctrl := maxControllerStepsBound_le_universal
    (synthImageTable G m R) (synthPreimageTable m R J lookup)
    (synthProbTable D R B) (synthRatioTable D m B) p k b j hImg hPre hProb hRatio
  refine ⟨hD, hU, hL, hG, hBemit, hBloop,
    Nat.mul_le_mul (Nat.mul_le_mul_left C_init hSctrl) (Nat.pow_le_pow_left hBemit 12),
    hSctrl,
    Nat.mul_le_mul (Nat.mul_le_mul_left C_loop hSctrl) (Nat.pow_le_pow_left hBloop 3),
    Nat.le_refl 0,
    Nat.mul_le_mul_left j (by omega),
    Nat.le_refl (j * R)⟩

/-! ## Part 4: Flagship Universal Endpoints (Zero External `TableBlock` or `General.Matches` Hypotheses) -/

/-- Flagship Universal Endpoint 1 — Universal Host Descriptor Bill & Driver Bit-Budget Endpoint:
For any finite classical source `(G, lookup, D)` fitting in `(m, B, R, J)` bit-widths,
synthesizes the four `ofBlock`-free primitive tables `(synthImageTable G m R,
synthPreimageTable m R J lookup, synthProbTable D R B, synthRatioTable D m B)` and
certifies exact source realization (`MatchesLookup` and `fields = D`), descriptor bit-bills,
host scale `U`, physical layout width, gate-word length, driver bit budgets, and quantum trace
bounds in terms of the dimension-only universal envelopes. -/
theorem universal_host_bill_and_driver_budget_endpoint {n κ m B R J p : ℕ}
    {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (hN : n ≤ 2 ^ m) (hR : κ ≤ 2 ^ R)
    (hprob_lt : ∀ r : Fin κ, (D.probability r).1 < 2 ^ B ∧ (D.probability r).2 < 2 ^ B)
    (hratio_lt : ∀ x a : Fin n, (D.ratio x a).1 < 2 ^ B ∧ (D.ratio x a).2 < 2 ^ B)
    (j : ℕ) :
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
    let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
    let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
    let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
    let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
    let ws := GrandObserved.seedWires e
    let V := GrandReturned.swapWord e
    GrandDAGScan.MatchesLookup G lookup image pre ∧
    GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio = D ∧
    primitiveDescriptorBill imageT preT probT ratioT ≤
      universalPrimitiveDescriptorBillBound m B R J ∧
    primitiveDescriptorBill imageT preT probT ratioT ≤
      hostScaleU imageT preT probT ratioT k b j ∧
    hostScaleU imageT preT probT ratioT k b j ≤
      universalHostScaleUBound m B R J k b j ∧
    slots p ≤ hostScaleU imageT preT probT ratioT k b j ∧
    slots p ≤ universalHostScaleUBound m B R J k b j ∧
    L ≤ universalCleanupWidthBound m B R J p k b ∧
    W'.length ≤ universalWordGateBound m B R J p k b ∧
    RegisteredScanDriverLoopStorage.budgetBits W' ws V j ≤
      universalDriverBudgetBitsBound m B R J p k b j ∧
    RegisteredScanInitialEmit.budget W' ws V j ≤
      universalInitialEmitBudgetBound m B R J p k b j ∧
    (∀ ψ tr, tr ∈ observedTraces 1 (RegisteredScanReturned.repeatedProgram g image pre b hb hcap j) ψ →
      tr.queries = 0 ∧
      tr.gates ≤ j * (universalWordGateBound m B R J p k b + R + 3 * m) ∧
      tr.measurements ≤ j * R) := by
  dsimp only
  have hsynth := universal_source_table_synthesis G lookup D hN hR hprob_lt hratio_lt
  have hhost := host_bill_and_driver_budget_endpoint κ
    (synthImageTable G m R) (synthImageBlock G m R)
    (synthPreimageTable m R J lookup) (synthPreimageBlock m R J lookup)
    (synthProbTable D R B) (synthProbBlock D R B)
    (synthRatioTable D m B) (synthRatioBlock D m B)
    k hB hcap b hb
    (matches_synthImageTable G m R)
    (matches_synthPreimageTable m R J lookup)
    (matches_synthProbTable D R B)
    (matches_synthRatioTable D m B) j
  have hImg := nodes_synthImageTable_le G m R
  have hPre := nodes_synthPreimageTable_le m R J lookup
  have hProb := nodes_synthProbTable_le D R B
  have hRatio := nodes_synthRatioTable_le D m B
  have hL := hhost.2.2.2.2.2.2.2.2.2.2.1.trans
    (primitiveCleanupWidthBound_le_universal
      (synthImageTable G m R) (synthPreimageTable m R J lookup)
      (synthProbTable D R B) (synthRatioTable D m B) p k b hImg hPre hProb hRatio)
  have hG_le := primitiveWordGateBound_le_universal
    (synthImageTable G m R) (synthPreimageTable m R J lookup)
    (synthProbTable D R B) (synthRatioTable D m B) p k b hImg hPre hProb hRatio
  have hW := hhost.2.2.2.2.2.2.2.2.2.2.2.1.trans hG_le
  have hBloop := hhost.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
    (primitiveDriverBudgetBitsBound_le_universal
      (synthImageTable G m R) (synthPreimageTable m R J lookup)
      (synthProbTable D R B) (synthRatioTable D m B) p k b j hImg hPre hProb hRatio)
  have hBemit := hhost.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
    (primitiveInitialEmitBudgetBound_le_universal
      (synthImageTable G m R) (synthPreimageTable m R J lookup)
      (synthProbTable D R B) (synthRatioTable D m B) p k b j hImg hPre hProb hRatio)
  have hU_le := synth_hostScaleU_le (m := m) (B := B) (R := R) G lookup D k b j
  refine ⟨hsynth.2.2.2.2.1,
    hsynth.2.2.2.2.2.1,
    synth_primitiveDescriptorBill_le (m := m) (B := B) (R := R) G lookup D,
    hhost.2.1,
    hU_le,
    hhost.2.2.2.1,
    hhost.2.2.2.1.trans hU_le,
    hL,
    hW,
    hBloop,
    hBemit,
    ?_⟩
  intro ψ tr htr
  have hq := hhost.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ψ tr htr
  refine ⟨hq.1, ?_, hq.2.2⟩
  exact hq.2.1.trans (Nat.mul_le_mul_left j (by omega))

/-- Flagship Universal Endpoint 2 — Universal Rolling-Table Cost & Host Scale Endpoint:
For any finite classical source `(G, lookup, D)` fitting in `(m, B, R, J)` bit-widths,
certifies the rolling-table construction cost `fullSourceRollingCost` of the synthesized
primitive tables against both the dimension-only rolling bounds
`(universalRollingStepBound, universalRollingWidthBound, universalRollingLiveBitBound)`
and polynomial powers of `universalHostScaleUBound`. -/
theorem universal_rolling_cost_endpoint {n κ m B R J p : ℕ}
    {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (hN : n ≤ 2 ^ m) (hR : κ ≤ 2 ^ R)
    (hprob_lt : ∀ r : Fin κ, (D.probability r).1 < 2 ^ B ∧ (D.probability r).2 < 2 ^ B)
    (hratio_lt : ∀ x a : Fin n, (D.ratio x a).1 < 2 ^ B ∧ (D.ratio x a).2 < 2 ^ B)
    (j : ℕ) :
    let imageT := synthImageTable G m R
    let image := synthImageBlock G m R
    let preT := synthPreimageTable m R J lookup
    let pre := synthPreimageBlock m R J lookup
    let probT := synthProbTable D R B
    let prob := synthProbBlock D R B
    let ratioT := synthRatioTable D m B
    let ratio := synthRatioBlock D m B
    let c := fullSourceRollingCost imageT preT probT ratioT k b
    let U_univ := universalHostScaleUBound m B R J k b j
    GrandDAGScan.MatchesLookup G lookup image pre ∧
    GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio = D ∧
    c.BoundedBy
      (universalRollingStepBound m B R J k b)
      (universalRollingWidthBound m B R J k b)
      (universalRollingLiveBitBound m B R J k b) ∧
    c.workSteps ≤ universalRollingStepBound m B R J k b ∧
    c.bitTraffic ≤ universalRollingStepBound m B R J k b *
      universalRollingWidthBound m B R J k b ∧
    c.peakLiveBits ≤ universalRollingLiveBitBound m B R J k b ∧
    c.workSteps ≤ 20000 * U_univ ^ 4 ∧
    c.bitTraffic ≤ 51200200000 * U_univ ^ 8 ∧
    c.peakLiveBits ≤ 12300000000000 * U_univ ^ 8 ∧
    primitiveDescriptorBill imageT preT probT ratioT ≤
      universalPrimitiveDescriptorBillBound m B R J ∧
    hostScaleU imageT preT probT ratioT k b j ≤ U_univ := by
  dsimp only
  have _ : 0 < B ∧ R + J = p + 1 ∧ 0 < b := ⟨hB, hcap, hb⟩
  have hsynth := universal_source_table_synthesis G lookup D hN hR hprob_lt hratio_lt
  have hbounded := synth_fullSourceRollingCost_bounded (m := m) (B := B) (R := R) G lookup D k b
  have hpoly := fullSource_bounds_le_poly_hostScaleU
    (synthImageTable G m R) (synthPreimageTable m R J lookup)
    (synthProbTable D R B) (synthRatioTable D m B) k b j
  have hU := synth_hostScaleU_le (m := m) (B := B) (R := R) G lookup D k b j
  have hU4 : (hostScaleU (synthImageTable G m R) (synthPreimageTable m R J lookup)
      (synthProbTable D R B) (synthRatioTable D m B) k b j) ^ 4 ≤
      (universalHostScaleUBound m B R J k b j) ^ 4 :=
    Nat.pow_le_pow_left hU 4
  have hU8 : (hostScaleU (synthImageTable G m R) (synthPreimageTable m R J lookup)
      (synthProbTable D R B) (synthRatioTable D m B) k b j) ^ 8 ≤
      (universalHostScaleUBound m B R J k b j) ^ 8 :=
    Nat.pow_le_pow_left hU 8
  exact ⟨hsynth.2.2.2.2.1,
    hsynth.2.2.2.2.2.1,
    hbounded,
    hbounded.1,
    hbounded.2.1,
    hbounded.2.2,
    hpoly.2.2.2.1.trans (Nat.mul_le_mul_left 20000 hU4),
    hpoly.2.2.2.2.1.trans (Nat.mul_le_mul_left 51200200000 hU8),
    hpoly.2.2.2.2.2.1.trans (Nat.mul_le_mul_left 12300000000000 hU8),
    synth_primitiveDescriptorBill_le (m := m) (B := B) (R := R) G lookup D,
    hU⟩

/-- Flagship Universal Endpoint 3 — Universal Total Host & Quantum Execution Complexity Endpoint:
There exist fixed universal raw TM0 machines `(M_init, ML, MG, MM)` with constants
`C_init, C_loop > 0` such that for any finite classical coupling source `(G, lookup, D)`
fitting in `(m, B, R, J)` bit-widths, any `FirstEvent` and `ExternalTranscript`, and any
quantum trace `tr ∈ observedTraces 1 prog ψ` of the synthesized table-lowered program,
the realized 12-component execution ledger is bounded by the dimension-only
`universalExecutionEnvelope m B R J C_init C_loop p k b j`, and all raw TM0 steps and
transcript segments execute within that universal envelope. -/
theorem universal_total_host_and_quantum_execution_endpoint :
    ∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop ∧
      ∀ {n κ m B R J p : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S κ)
        (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
        (D : GrandNumericalFields n κ)
        (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
        (_hN : n ≤ 2 ^ m) (_hR : κ ≤ 2 ^ R)
        (_hprob_lt : ∀ r : Fin κ, (D.probability r).1 < 2 ^ B ∧ (D.probability r).2 < 2 ^ B)
        (_hratio_lt : ∀ x a : Fin n, (D.ratio x a).1 < 2 ^ B ∧ (D.ratio x a).2 < 2 ^ B)
        (j : ℕ)
        {k₀ totalSteps : ℕ} {ev₀ evFinal st₀ stFinal}
        {fbs : List (Option (Fin 2))} {ψ tr},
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
        let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes
          (GrandDAGScan.block image pre).nodes
        let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let ws := GrandObserved.seedWires e
        let V := GrandReturned.swapWord e
        let prog := repeatedProgramFromTables κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let env := universalExecutionEnvelope m B R J C_init C_loop p k b j
        FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
        ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
        tr ∈ observedTraces 1 prog ψ →
        GrandDAGScan.MatchesLookup G lookup image pre ∧
        GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio = D ∧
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
        (∃ executedRepeats : ℕ,
          executedRepeats + stateRepeatFuel stFinal = j ∧
          (evFinal = .finish → executedRepeats = j)) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, hMain⟩ := total_host_and_quantum_execution_endpoint
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, ?_⟩
  intro n κ m B R J p S G lookup D k hB hcap b hb hN hR hprob_lt hratio_lt j
    k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr
  dsimp only
  intro h₀ htr htrace
  have hsynth := universal_source_table_synthesis G lookup D hN hR hprob_lt hratio_lt
  obtain ⟨hLe_prim, hRunInit, hRunML, hTrBounded, hShape, hExecRep⟩ :=
    hMain κ
      (synthImageTable G m R) (synthImageBlock G m R)
      (synthPreimageTable m R J lookup) (synthPreimageBlock m R J lookup)
      (synthProbTable D R B) (synthProbBlock D R B)
      (synthRatioTable D m B) (synthRatioBlock D m B)
      k hB hcap b hb
      (matches_synthImageTable G m R)
      (matches_synthPreimageTable m R J lookup)
      (matches_synthProbTable D R B)
      (matches_synthRatioTable D m B)
      j h₀ htr htrace
  have hEnv_le := synth_primitiveExecutionEnvelope_le (m := m) (B := B) (R := R) G lookup D
    C_init C_loop p k b j
  have hLe_univ := TotalExecutionLedger.Le.trans hLe_prim hEnv_le
  have hInitSteps_le := hEnv_le.2.2.2.2.2.2.1
  have hLoopBits_le := hEnv_le.2.2.2.2.2.1
  have hMLSteps_le :
      C_loop * k₀ *
        (primitiveExecutionEnvelope
          (synthImageTable G m R) (synthPreimageTable m R J lookup)
          (synthProbTable D R B) (synthRatioTable D m B) C_init C_loop p k b j).driverLoopBudgetBits ^ 3 ≤
      C_loop * k₀ * (universalExecutionEnvelope m B R J C_init C_loop p k b j).driverLoopBudgetBits ^ 3 :=
    Nat.mul_le_mul_left (C_loop * k₀) (Nat.pow_le_pow_left hLoopBits_le 3)
  exact ⟨hsynth.2.2.2.2.1,
    hsynth.2.2.2.2.2.1,
    hLe_univ,
    runs_mono hRunInit hInitSteps_le hInitSteps_le,
    runs_mono hRunML hMLSteps_le hMLSteps_le,
    ExternalTranscriptRunsBounded.mono hTrBounded hLoopBits_le,
    hShape,
    hExecRep⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGUniversalHostAndTableSynthesis

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGUniversalHostAndTableSynthesis
export QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGUniversalHostAndTableSynthesis
  (synthImageNodeBound synthPreimageNodeBound synthProbNodeBound synthRatioNodeBound
   nodes_synthImageTable_le nodes_synthPreimageTable_le
   nodes_synthProbTable_le nodes_synthRatioTable_le
   universalPrimitiveDescriptorBillBound universalHostScaleUBound
   universalSlotTableNodeBound universalLeafArrayTableNodeBound
   universalScannerTableNodeBound universalCountFrameWidthBound
   universalCleanupWidthBound universalWordGateBound
   universalDriverBudgetBitsBound universalInitialEmitBudgetBound
   universalMaxControllerStepsBound
   universalRollingStepBound universalRollingWidthBound
   universalRollingLiveBitBound universalExecutionEnvelope
   primitiveDescriptorBillBound_le_universal hostScaleUBound_le_universal
   slotTableNodeBound_le_universal leafArrayTableNodeBound_le_universal
   scannerTableNodeBound_le_universal countFrameWidthBound_le_universal
   primitiveCleanupWidthBound_le_universal primitiveWordGateBound_le_universal
   primitiveDriverBudgetBitsBound_le_universal primitiveInitialEmitBudgetBound_le_universal
   maxControllerStepsBound_le_universal
   fullSourceStepBound_le_universal fullSourceWidthBound_le_universal
   fullSourceLiveBitBound_le_universal
   synth_primitiveDescriptorBill_le synth_hostScaleU_le
   synth_rollingStepCost_le synth_rollingWidthCost_le synth_rollingLiveBitCost_le
   synth_fullSourceRollingCost_bounded synth_primitiveExecutionEnvelope_le
   universal_host_bill_and_driver_budget_endpoint
   universal_rolling_cost_endpoint
   universal_total_host_and_quantum_execution_endpoint)
end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGUniversalHostAndTableSynthesis

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
export QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGUniversalHostAndTableSynthesis
  (synthImageNodeBound synthPreimageNodeBound synthProbNodeBound synthRatioNodeBound
   nodes_synthImageTable_le nodes_synthPreimageTable_le
   nodes_synthProbTable_le nodes_synthRatioTable_le
   universalPrimitiveDescriptorBillBound universalHostScaleUBound
   universalSlotTableNodeBound universalLeafArrayTableNodeBound
   universalScannerTableNodeBound universalCountFrameWidthBound
   universalCleanupWidthBound universalWordGateBound
   universalDriverBudgetBitsBound universalInitialEmitBudgetBound
   universalMaxControllerStepsBound
   universalRollingStepBound universalRollingWidthBound
   universalRollingLiveBitBound universalExecutionEnvelope
   primitiveDescriptorBillBound_le_universal hostScaleUBound_le_universal
   slotTableNodeBound_le_universal leafArrayTableNodeBound_le_universal
   scannerTableNodeBound_le_universal countFrameWidthBound_le_universal
   primitiveCleanupWidthBound_le_universal primitiveWordGateBound_le_universal
   primitiveDriverBudgetBitsBound_le_universal primitiveInitialEmitBudgetBound_le_universal
   maxControllerStepsBound_le_universal
   fullSourceStepBound_le_universal fullSourceWidthBound_le_universal
   fullSourceLiveBitBound_le_universal
   synth_primitiveDescriptorBill_le synth_hostScaleU_le
   synth_rollingStepCost_le synth_rollingWidthCost_le synth_rollingLiveBitCost_le
   synth_fullSourceRollingCost_bounded synth_primitiveExecutionEnvelope_le
   universal_host_bill_and_driver_budget_endpoint
   universal_rolling_cost_endpoint
   universal_total_host_and_quantum_execution_endpoint)
end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization
export GrandDAGUniversalHostAndTableSynthesis
  (synthImageNodeBound synthPreimageNodeBound synthProbNodeBound synthRatioNodeBound
   nodes_synthImageTable_le nodes_synthPreimageTable_le
   nodes_synthProbTable_le nodes_synthRatioTable_le
   universalPrimitiveDescriptorBillBound universalHostScaleUBound
   universalSlotTableNodeBound universalLeafArrayTableNodeBound
   universalScannerTableNodeBound universalCountFrameWidthBound
   universalCleanupWidthBound universalWordGateBound
   universalDriverBudgetBitsBound universalInitialEmitBudgetBound
   universalMaxControllerStepsBound
   universalRollingStepBound universalRollingWidthBound
   universalRollingLiveBitBound universalExecutionEnvelope
   primitiveDescriptorBillBound_le_universal hostScaleUBound_le_universal
   slotTableNodeBound_le_universal leafArrayTableNodeBound_le_universal
   scannerTableNodeBound_le_universal countFrameWidthBound_le_universal
   primitiveCleanupWidthBound_le_universal primitiveWordGateBound_le_universal
   primitiveDriverBudgetBitsBound_le_universal primitiveInitialEmitBudgetBound_le_universal
   maxControllerStepsBound_le_universal
   fullSourceStepBound_le_universal fullSourceWidthBound_le_universal
   fullSourceLiveBitBound_le_universal
   synth_primitiveDescriptorBill_le synth_hostScaleU_le
   synth_rollingStepCost_le synth_rollingWidthCost_le synth_rollingLiveBitCost_le
   synth_fullSourceRollingCost_bounded synth_primitiveExecutionEnvelope_le
   universal_host_bill_and_driver_budget_endpoint
   universal_rolling_cost_endpoint
   universal_total_host_and_quantum_execution_endpoint)
end QuantumAlgorithmResearch.CouplingCPCharacterization
