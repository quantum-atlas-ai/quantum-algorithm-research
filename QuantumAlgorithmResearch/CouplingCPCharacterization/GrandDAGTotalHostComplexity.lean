import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGTableHostBill
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGConcreteTableInstances
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanTableEndpoint
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanExternalTranscript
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

/-! # Total Host & Quantum Execution Complexity Ledger and Concrete End-to-End Instantiation

Unifies the bit-level primitive descriptor bills and parameterized host scale `U`
(`GrandDAGTableHostBill`), the concrete `TableBlock` instances
(`GrandDAGConcreteTableInstances`), the table-lowered quantum channel and paid raw
TM0 driver endpoint (`RegisteredScanTableEndpoint`), and the multi-event external
transcript calculus (`RegisteredScanExternalTranscript`) into a single 12-component
total execution complexity ledger:

1. **Closed-Form Budget Lifting (`ExternalStepRunsBounded`, `ExternalTranscriptRunsBounded`,
   `ExternalStepRuns.toBounded`, `ExternalTranscriptRuns.toBounded`)**:
   - Lifts step-by-step raw TM0 transcript realizability from the dynamic
     `budgetBits W ws V j` to any closed-form upper bound `B_bound : ℕ`.
2. **Unified `TotalExecutionLedger` Structure & Closed-Form Envelope
   (`TotalExecutionLedger`, `TotalExecutionLedger.Le`, `TotalExecutionLedger.Le.refl`,
   `TotalExecutionLedger.Le.trans`, `maxControllerStepsBound`,
   `primitiveExecutionEnvelope`, `actualExecutionLedger`)**:
   - Packages all 12 host descriptor, scale, physical width, gate-word, classical
     driver bit-budget, raw TM0 step, controller step, and quantum trace resources
     together with componentwise domination `TotalExecutionLedger.Le`.
3. **Main Theorem 1 — Closed-Form Multi-Event Transcript & Total Execution Endpoint
   (`total_host_and_quantum_execution_endpoint`)**:
   - Certifies universal raw TM0 machines `(M_init, ML, MG, MM)` with constants
     `C_init, C_loop > 0` such that for any matched primitive tables
     `(imageT, preT, probT, ratioT)`, any initial `FirstEvent` and
     `ExternalTranscript`, and any quantum trace `tr ∈ observedTraces 1 prog ψ`,
     `actual.Le env`, `M_init` and `ML` run within `env`'s closed-form budgets,
     and `ExternalTranscriptRunsBounded` holds across the entire transcript.
4. **Main Theorem 2 — Concrete End-to-End Instantiation
   (`concreteExecutionEnvelope`, `concrete_total_execution_complexity_endpoint`)**:
   - Specializes `primitiveExecutionEnvelope` and
     `total_host_and_quantum_execution_endpoint` to
     `(identityImageTable m R, identityPreimageTable m R J, unitPairTable R B, unitPairTable (2 * m) B)`
     with zero external `General.Matches` hypotheses.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGTotalHostComplexity
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix GrandDAGScan FixedAngle GrandObserved
open Turing

open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open RegisteredScanMass RegisteredScanCleanupLayout
open RegisteredScanController RegisteredScanFiniteSourcePlan
open RegisteredScanExternalEventStep RegisteredScanExternalTranscript
open RegisteredScanPrimitiveTableBudget GrandDAGTableHostBill
open GrandDAGConcreteTableInstances RegisteredScan
open RegisteredScanDriverLoopTrace (FirstEvent)
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Closed-Form Budget Lifting for `ExternalStepRuns` and `ExternalTranscriptRuns` -/

/-- Uniform raw TM0 realizability of a single `ExternalStep` within
`C * k * B_bound ^ 3` time and space, parameterized by any upper bound `B_bound`
on `RegisteredScanDriverLoopStorage.budgetBits W ws V j`. -/
def ExternalStepRunsBounded {N : ℕ} {qG qM : ℕ}
    (MG : TM0.Machine Symbol (Fin (qG + 1)))
    (MM : TM0.Machine Symbol (Fin (qM + 1)))
    (C B_bound : ℕ) (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode)
    (ev₁ : Event N) (st₁ : State N) (fb : Option (Fin 2))
    (k : ℕ) (ev₂ : Event N) (st₂ : State N) : Prop :=
  match ev₁, st₁, fb with
  | .gate g, .running ts, none =>
      Runs MG (RegisteredScanDispatcher.reply W ws V (.gate g) (.running ts))
        (RegisteredScanDispatcher.reply W ws V ev₂ st₂)
        (C * k * B_bound ^ 3) (C * k * B_bound ^ 3)
  | .measure w, .pending _ (.erase rest :: ts), some o =>
      Runs MM
        (decide (o ≠ 0) ::
          RegisteredScanConfiguredMeasurement.response W ws V w (.erase rest :: ts))
        (RegisteredScanDispatcher.reply W ws V ev₂ st₂)
        (C * k * B_bound ^ 3) (C * k * B_bound ^ 3)
  | _, _, _ => False

/-- Step-by-step raw TM0 realizability across an entire `ExternalTranscript`
within `C * k * B_bound ^ 3` time and space per segment, together with
`stateRepeatFuel` bounded by `j` at every state. -/
inductive ExternalTranscriptRunsBounded {N : ℕ} {qG qM : ℕ}
    (MG : TM0.Machine Symbol (Fin (qG + 1)))
    (MM : TM0.Machine Symbol (Fin (qM + 1)))
    (C B_bound : ℕ) (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) :
    Event N → State N → List (Option (Fin 2)) → ℕ → Event N → State N → Prop where
  | nil (ev : Event N) (st : State N) (hfuel : stateRepeatFuel st ≤ j) :
      ExternalTranscriptRunsBounded MG MM C B_bound W ws V j ev st [] 0 ev st
  | cons {ev₁ ev₂ ev₃ : Event N} {st₁ st₂ st₃ : State N}
      {fb : Option (Fin 2)} {fbs : List (Option (Fin 2))} {k total : ℕ} :
      ExternalStep W ws V ev₁ st₁ fb k ev₂ st₂ →
      stateRepeatFuel st₁ ≤ j →
      ExternalStepRunsBounded MG MM C B_bound W ws V ev₁ st₁ fb k ev₂ st₂ →
      ExternalTranscriptRunsBounded MG MM C B_bound W ws V j ev₂ st₂ fbs total ev₃ st₃ →
      ExternalTranscriptRunsBounded MG MM C B_bound W ws V j ev₁ st₁ (fb :: fbs) (k + total) ev₃ st₃

/-- Lifts `ExternalStepRuns` from `budgetBits W ws V j` to any upper bound `B_bound`. -/
theorem ExternalStepRuns.toBounded {N : ℕ} {qG qM : ℕ}
    {MG : TM0.Machine Symbol (Fin (qG + 1))}
    {MM : TM0.Machine Symbol (Fin (qM + 1))}
    {C B_bound : ℕ} {W : List FiniteGateCode} {ws : List (Fin N)}
    {V : List FiniteGateCode} {j : ℕ}
    {ev₁ : Event N} {st₁ : State N} {fb : Option (Fin 2)}
    {k : ℕ} {ev₂ : Event N} {st₂ : State N}
    (h : ExternalStepRuns MG MM C W ws V j ev₁ st₁ fb k ev₂ st₂)
    (hB : RegisteredScanDriverLoopStorage.budgetBits W ws V j ≤ B_bound) :
    ExternalStepRunsBounded MG MM C B_bound W ws V ev₁ st₁ fb k ev₂ st₂ := by
  have hle :
      C * k * (RegisteredScanDriverLoopStorage.budgetBits W ws V j) ^ 3 ≤
        C * k * B_bound ^ 3 :=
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
        dsimp only [ExternalStepRuns, ExternalStepRunsBounded] at h ⊢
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
            dsimp only [ExternalStepRuns, ExternalStepRunsBounded] at h ⊢
            exact runs_mono h hle hle

/-- Lifts `ExternalTranscriptRuns` from `budgetBits W ws V j` to any upper bound `B_bound`. -/
theorem ExternalTranscriptRuns.toBounded {N : ℕ} {qG qM : ℕ}
    {MG : TM0.Machine Symbol (Fin (qG + 1))}
    {MM : TM0.Machine Symbol (Fin (qM + 1))}
    {C B_bound : ℕ} {W : List FiniteGateCode} {ws : List (Fin N)}
    {V : List FiniteGateCode} {j : ℕ}
    {ev₁ : Event N} {st₁ : State N} {fbs : List (Option (Fin 2))}
    {total : ℕ} {ev₂ : Event N} {st₂ : State N}
    (h : ExternalTranscriptRuns MG MM C W ws V j ev₁ st₁ fbs total ev₂ st₂)
    (hB : RegisteredScanDriverLoopStorage.budgetBits W ws V j ≤ B_bound) :
    ExternalTranscriptRunsBounded MG MM C B_bound W ws V j ev₁ st₁ fbs total ev₂ st₂ := by
  induction h with
  | nil ev st hfuel =>
    exact .nil ev st hfuel
  | cons hstep hfuel hrun _ ih =>
    exact .cons hstep hfuel (ExternalStepRuns.toBounded hrun hB) ih

/-! ## Part 2: Unified `TotalExecutionLedger` Structure & Closed-Form Envelope -/

/-- Unified 12-component total host and quantum execution complexity ledger. -/
structure TotalExecutionLedger where
  descriptorBits : ℕ
  hostScale : ℕ
  layoutWidth : ℕ
  wordGates : ℕ
  initialEmitBudgetBits : ℕ
  driverLoopBudgetBits : ℕ
  initialEmitTM0Steps : ℕ
  transcriptControllerSteps : ℕ
  transcriptTM0Steps : ℕ
  quantumQueries : ℕ
  quantumGates : ℕ
  quantumMeasurements : ℕ
  deriving DecidableEq, Repr

namespace TotalExecutionLedger

/-- Componentwise order on `TotalExecutionLedger`. -/
def Le (a b : TotalExecutionLedger) : Prop :=
  a.descriptorBits ≤ b.descriptorBits ∧
  a.hostScale ≤ b.hostScale ∧
  a.layoutWidth ≤ b.layoutWidth ∧
  a.wordGates ≤ b.wordGates ∧
  a.initialEmitBudgetBits ≤ b.initialEmitBudgetBits ∧
  a.driverLoopBudgetBits ≤ b.driverLoopBudgetBits ∧
  a.initialEmitTM0Steps ≤ b.initialEmitTM0Steps ∧
  a.transcriptControllerSteps ≤ b.transcriptControllerSteps ∧
  a.transcriptTM0Steps ≤ b.transcriptTM0Steps ∧
  a.quantumQueries ≤ b.quantumQueries ∧
  a.quantumGates ≤ b.quantumGates ∧
  a.quantumMeasurements ≤ b.quantumMeasurements

namespace Le

theorem refl (a : TotalExecutionLedger) : a.Le a :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
   Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
   Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem trans {a b c : TotalExecutionLedger} (hab : a.Le b) (hbc : b.Le c) : a.Le c :=
  ⟨hab.1.trans hbc.1,
   hab.2.1.trans hbc.2.1,
   hab.2.2.1.trans hbc.2.2.1,
   hab.2.2.2.1.trans hbc.2.2.2.1,
   hab.2.2.2.2.1.trans hbc.2.2.2.2.1,
   hab.2.2.2.2.2.1.trans hbc.2.2.2.2.2.1,
   hab.2.2.2.2.2.2.1.trans hbc.2.2.2.2.2.2.1,
   hab.2.2.2.2.2.2.2.1.trans hbc.2.2.2.2.2.2.2.1,
   hab.2.2.2.2.2.2.2.2.1.trans hbc.2.2.2.2.2.2.2.2.1,
   hab.2.2.2.2.2.2.2.2.2.1.trans hbc.2.2.2.2.2.2.2.2.2.1,
   hab.2.2.2.2.2.2.2.2.2.2.1.trans hbc.2.2.2.2.2.2.2.2.2.2.1,
   hab.2.2.2.2.2.2.2.2.2.2.2.trans hbc.2.2.2.2.2.2.2.2.2.2.2⟩

end Le
end TotalExecutionLedger

/-- Closed-form upper bound on the cumulative controller step count `k₀ + totalSteps`
across `FirstEvent` and any `ExternalTranscript` from `initial j`, in terms of
`(imageT, preT, probT, ratioT, p, k, b, j)`. -/
def maxControllerStepsBound {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (p k b j : ℕ) : ℕ :=
  j * (primitiveWordGateBound imageT preT probT ratioT p k b + 3 * m + 4 * R + 4) + 2

/-- Closed-form total execution complexity envelope parameterized purely by the
four primitive tables `(imageT, preT, probT, ratioT)` and `(C_init, C_loop, p, k, b, j)`. -/
def primitiveExecutionEnvelope {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (C_init C_loop p k b j : ℕ) : TotalExecutionLedger :=
  let G_bound := primitiveWordGateBound imageT preT probT ratioT p k b
  let B_emit := primitiveInitialEmitBudgetBound imageT preT probT ratioT p k b j
  let B_loop := primitiveDriverBudgetBitsBound imageT preT probT ratioT p k b j
  let S_ctrl := maxControllerStepsBound imageT preT probT ratioT p k b j
  { descriptorBits := primitiveDescriptorBillBound imageT preT probT ratioT
    hostScale := hostScaleUBound imageT preT probT ratioT k b j
    layoutWidth := primitiveCleanupWidthBound imageT preT probT ratioT p k b
    wordGates := G_bound
    initialEmitBudgetBits := B_emit
    driverLoopBudgetBits := B_loop
    initialEmitTM0Steps := C_init * S_ctrl * B_emit ^ 12
    transcriptControllerSteps := S_ctrl
    transcriptTM0Steps := C_loop * S_ctrl * B_loop ^ 3
    quantumQueries := 0
    quantumGates := j * (G_bound + R + 3 * m)
    quantumMeasurements := j * R }

/-- Actual 12-component execution ledger realized by a table-lowered registered-scan
run along `(k₀, totalSteps)` controller steps and quantum trace `tr`. -/
def actualExecutionLedger {m B R J p : ℕ} {I : Type} (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio)
    (C_init C_loop j k₀ totalSteps : ℕ) (tr : BranchTrace I) : TotalExecutionLedger :=
  let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
  let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
  let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
  let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio
  let ws := GrandObserved.seedWires e
  let V := GrandReturned.swapWord e
  let B_emit := RegisteredScanInitialEmit.budget W' ws V j
  let B_loop := RegisteredScanDriverLoopStorage.budgetBits W' ws V j
  { descriptorBits := primitiveDescriptorBill imageT preT probT ratioT
    hostScale := hostScaleU imageT preT probT ratioT k b j
    layoutWidth := L
    wordGates := W'.length
    initialEmitBudgetBits := B_emit
    driverLoopBudgetBits := B_loop
    initialEmitTM0Steps := C_init * k₀ * B_emit ^ 12
    transcriptControllerSteps := k₀ + totalSteps
    transcriptTM0Steps := C_loop * (k₀ + totalSteps) * B_loop ^ 3
    quantumQueries := tr.queries
    quantumGates := tr.gates
    quantumMeasurements := tr.measurements }

/-! ## Part 3: Main Theorem 1 — Closed-Form Multi-Event Transcript & Total Execution Endpoint -/

/-- Closed-form multi-event transcript and total host/quantum execution complexity endpoint:
there exist fixed universal raw TM0 machines `(M_init, ML, MG, MM)` with constants
`C_init, C_loop > 0` such that for any matched primitive tables `(imageT, preT, probT, ratioT)`,
any `FirstEvent` and `ExternalTranscript`, and any quantum trace `tr ∈ observedTraces 1 prog ψ`,
the actual 12-component execution ledger satisfies `actual.Le env` (where
`env = primitiveExecutionEnvelope imageT preT probT ratioT C_init C_loop p k b j`),
`M_init` and `ML` run within `env`'s closed-form budgets, and `ExternalTranscriptRunsBounded`
holds across the entire transcript with `env.driverLoopBudgetBits`. -/
theorem total_host_and_quantum_execution_endpoint :
    ∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop ∧
      ∀ {m B R J p : ℕ} (κ : ℕ)
        (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
        (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
        (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
        (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
        (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
        (himage : General.Matches (WireEnum.fin m) imageT image)
        (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
        (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
        (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio)
        (j : ℕ)
        {k₀ totalSteps : ℕ} {ev₀ evFinal st₀ stFinal}
        {fbs : List (Option (Fin 2))} {ψ tr},
        let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes
          (GrandDAGScan.block image pre).nodes
        let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let ws := GrandObserved.seedWires e
        let V := GrandReturned.swapWord e
        let prog := repeatedProgramFromTables κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let env := primitiveExecutionEnvelope imageT preT probT ratioT C_init C_loop p k b j
        FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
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
        (∃ executedRepeats : ℕ,
          executedRepeats + stateRepeatFuel stFinal = j ∧
          (evFinal = .finish → executedRepeats = j)) := by
  obtain ⟨q_init, M_init, C_init, hC_init, hInit⟩ := raw_first_event_from_source
  obtain ⟨qL, ML, qG, MG, qM, MM, C_loop, hC_loop, hLoop⟩ :=
    ExternalTranscript.raw_machines
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, ?_⟩
  intro m B R J p κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio j
    k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr
  dsimp only
  intro h₀ htr htrace
  let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
  let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes
    (GrandDAGScan.block image pre).nodes
  let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio
  let ws := GrandObserved.seedWires e
  let V := GrandReturned.swapWord e
  let env := primitiveExecutionEnvelope imageT preT probT ratioT C_init C_loop p k b j
  have hbud := partialCleanupFromTables_primitive_budgets κ imageT image preT pre probT prob
    ratioT ratio k hB hcap b hb himage hpre hprob hratio j
  have hL_le : RegisteredScanCleanupLayout.Width g b hb pre.nodes
      (GrandDAGScan.block image pre).nodes ≤
      primitiveCleanupWidthBound imageT preT probT ratioT p k b := hbud.1
  have hW_le : W'.length ≤ primitiveWordGateBound imageT preT probT ratioT p k b :=
    hbud.2.1
  have hBloop_le : RegisteredScanDriverLoopStorage.budgetBits W' ws V j ≤
      primitiveDriverBudgetBitsBound imageT preT probT ratioT p k b j :=
    hbud.2.2.1
  have hBemit_le : RegisteredScanInitialEmit.budget W' ws V j ≤
      primitiveInitialEmitBudgetBound imageT preT probT ratioT p k b j :=
    hbud.2.2.2
  have hV_len : V.length = 3 * m := GrandReturned.swapWord_length e
  have hws_len : ws.length = R := by simp [ws, GrandObserved.seedWires]
  obtain ⟨hrunML₀, htrRuns, hshape, _, hsteps_raw, hexecRep⟩ :=
    hLoop W' ws V j h₀ htr
  have hsteps_le :
      k₀ + totalSteps ≤ maxControllerStepsBound imageT preT probT ratioT p k b j := by
    have hmul : j * (W'.length + V.length + 4 * ws.length + 4) ≤
        j * (primitiveWordGateBound imageT preT probT ratioT p k b + 3 * m + 4 * R + 4) :=
      Nat.mul_le_mul_left j (by omega)
    dsimp only [maxControllerStepsBound]
    omega
  have hk₀_le : k₀ ≤ maxControllerStepsBound imageT preT probT ratioT p k b j := by
    omega
  obtain ⟨k₀', ev₀', st₀', h₀', _, _, _, hrunInit₀⟩ :=
    hInit (W' := W') (W := W') rfl (ws' := ws) (ws := ws) rfl (V' := V) (V := V) rfl j
  obtain ⟨rfl, rfl, rfl⟩ :=
    RegisteredScanActionModeResume.firstEvent_unique h₀ h₀'
  have hinitSteps_le :
      C_init * k₀ * (RegisteredScanInitialEmit.budget W' ws V j) ^ 12 ≤
        env.initialEmitTM0Steps := by
    dsimp only [env, primitiveExecutionEnvelope]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul_left C_init hk₀_le)
      (Nat.pow_le_pow_left hBemit_le 12)
  have htrSteps_le :
      C_loop * (k₀ + totalSteps) *
        (RegisteredScanDriverLoopStorage.budgetBits W' ws V j) ^ 3 ≤
        env.transcriptTM0Steps := by
    dsimp only [env, primitiveExecutionEnvelope]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul_left C_loop hsteps_le)
      (Nat.pow_le_pow_left hBloop_le 3)
  have hML_le :
      C_loop * k₀ * (RegisteredScanDriverLoopStorage.budgetBits W' ws V j) ^ 3 ≤
        C_loop * k₀ * env.driverLoopBudgetBits ^ 3 := by
    dsimp only [env, primitiveExecutionEnvelope]
    exact Nat.mul_le_mul_left (C_loop * k₀) (Nat.pow_le_pow_left hBloop_le 3)
  rw [repeatedProgramFromTables_eq] at htrace
  have hq := repeatedProgram_gate_bound_primitive κ imageT image preT pre probT prob
    ratioT ratio k hB hcap b hb himage hpre hprob hratio j ψ tr htrace
  have hLe :
      (actualExecutionLedger κ imageT image preT pre probT prob ratioT ratio
        k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr).Le env := by
    refine ⟨primitiveDescriptorBill_le_bound imageT preT probT ratioT,
      hostScaleU_le_bound imageT preT probT ratioT k b j,
      hL_le, hW_le, hBemit_le, hBloop_le,
      hinitSteps_le, hsteps_le, htrSteps_le,
      by dsimp [actualExecutionLedger, env, primitiveExecutionEnvelope]; omega,
      hq.2.1,
      hq.2.2⟩
  exact ⟨hLe,
    runs_mono hrunInit₀ hinitSteps_le hinitSteps_le,
    runs_mono hrunML₀ hML_le hML_le,
    ExternalTranscriptRuns.toBounded htrRuns hBloop_le,
    hshape,
    hexecRep⟩

/-! ## Part 4: Main Theorem 2 — Concrete End-to-End Instantiation -/

/-- Closed-form total execution complexity envelope specialized to the concrete
general-parameter primitive tables
`(identityImageTable m R, identityPreimageTable m R J, unitPairTable R B, unitPairTable (2 * m) B)`. -/
def concreteExecutionEnvelope (m B R J C_init C_loop p k b j : ℕ) : TotalExecutionLedger :=
  primitiveExecutionEnvelope
    (identityImageTable m R)
    (identityPreimageTable m R J)
    (unitPairTable R B)
    (unitPairTable (2 * m) B)
    C_init C_loop p k b j

/-- Concrete end-to-end total host and quantum execution complexity endpoint:
specializes `total_host_and_quantum_execution_endpoint` to
`(identityImageTable m R, identityPreimageTable m R J, unitPairTable R B, unitPairTable (2 * m) B)`
with zero external `General.Matches` hypotheses. -/
theorem concrete_total_execution_complexity_endpoint :
    ∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop ∧
      ∀ {m B R J p : ℕ} (κ k : ℕ)
        (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b) (j : ℕ)
        {k₀ totalSteps : ℕ} {ev₀ evFinal st₀ stFinal}
        {fbs : List (Option (Fin 2))} {ψ tr},
        let imageT := identityImageTable m R
        let image := identityImageBlock m R
        let preT := identityPreimageTable m R J
        let pre := identityPreimageBlock m R J
        let probT := unitPairTable R B
        let prob := unitPairBlock R B
        let ratioT := unitPairTable (2 * m) B
        let ratio := unitPairBlock (2 * m) B
        let himage := matches_identityImageTable m R
        let hpre := matches_identityPreimageTable m R J
        let hprob := matches_unitPairTable R B
        let hratio := matches_unitPairTable (2 * m) B
        let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes
          (GrandDAGScan.block image pre).nodes
        let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let ws := GrandObserved.seedWires e
        let V := GrandReturned.swapWord e
        let prog := repeatedProgramFromTables κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let env := concreteExecutionEnvelope m B R J C_init C_loop p k b j
        FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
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
        (∃ executedRepeats : ℕ,
          executedRepeats + stateRepeatFuel stFinal = j ∧
          (evFinal = .finish → executedRepeats = j)) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, hMain⟩ := total_host_and_quantum_execution_endpoint
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, ?_⟩
  intro m B R J p κ k hB hcap b hb j
    k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr
  exact hMain κ
    (identityImageTable m R) (identityImageBlock m R)
    (identityPreimageTable m R J) (identityPreimageBlock m R J)
    (unitPairTable R B) (unitPairBlock R B)
    (unitPairTable (2 * m) B) (unitPairBlock (2 * m) B)
    k hB hcap b hb
    (matches_identityImageTable m R)
    (matches_identityPreimageTable m R J)
    (matches_unitPairTable R B)
    (matches_unitPairTable (2 * m) B)
    j

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGTotalHostComplexity

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace RegisteredScanExternalTranscript
namespace ExternalStepRuns
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGTotalHostComplexity.ExternalStepRuns
  (toBounded)
end ExternalStepRuns
namespace ExternalTranscriptRuns
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGTotalHostComplexity.ExternalTranscriptRuns
  (toBounded)
end ExternalTranscriptRuns
end RegisteredScanExternalTranscript

export GrandDAGTotalHostComplexity
  (ExternalStepRunsBounded ExternalTranscriptRunsBounded
   TotalExecutionLedger maxControllerStepsBound
   primitiveExecutionEnvelope actualExecutionLedger concreteExecutionEnvelope
   total_host_and_quantum_execution_endpoint
   concrete_total_execution_complexity_endpoint)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGTotalHostComplexity
  (ExternalStepRunsBounded ExternalTranscriptRunsBounded
   TotalExecutionLedger maxControllerStepsBound
   primitiveExecutionEnvelope actualExecutionLedger concreteExecutionEnvelope
   total_host_and_quantum_execution_endpoint
   concrete_total_execution_complexity_endpoint)
end QuantumAlgorithmResearch.CouplingCPCharacterization
