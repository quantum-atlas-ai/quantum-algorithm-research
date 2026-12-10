import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanFiniteSourcePlan
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Strict regression tests for `RegisteredScanFiniteSourcePlan`:
literal type signatures, concrete finite-data lowering of `chooseData`,
`arithmeticData`, `partialCleanupWordFromData`, and `RegisteredScanInitialEmit.plan`,
raw request/first-gate source bridges, and axiom checks. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace Tests.CouplingCPFiniteSourcePlan
open Turing
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanFiniteSourcePlan
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanMass
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord

example (c p b : ℕ) (hb : 0 < b) (stage : Fin (p + 1)) :
    (chooseData c p b hb stage).out = RegisteredScanLayer.out c p stage ∧
    (chooseData c p b hb stage).embedding = RegisteredScanLayer.chooseEmbedding c p b hb ∧
    (chooseData c p b hb stage).code = RegisteredScanLayer.load c p b hb stage :=
  ⟨chooseData_out c p b hb stage,
    chooseData_embedding c p b hb stage,
    chooseData_code c p b hb stage⟩

example (w b : ℕ) (hb : 0 < b) :
    (arithmeticData w b hb).out =
      (RegisteredArithmetic.arithmetic w b hb).out ∘ RegisteredArithmetic.address b ∧
    (arithmeticData w b hb).embedding = RegisteredFrame.sourceEmbedding w b hb ∧
    (arithmeticData w b hb).code = RegisteredFrame.load w b hb :=
  ⟨arithmeticData_out w b hb,
    arithmeticData_embedding w b hb,
    arithmeticData_code w b hb⟩

example {m w L : ℕ} (left right : Fin w → Fin m)
    (e : Fin (m + RegisteredCompare.nodes w + 1) ↪ Fin L) :
    (compareData left right e).out = (RegisteredCompare.program left right).out ∧
    (compareData left right e).embedding = e ∧
    (compareData left right e).code = RegisteredCompare.code left right e :=
  ⟨compareData_out left right e,
    compareData_embedding left right e,
    compareData_code left right e⟩

example {m w L : ℕ} (label low high : Fin w → Fin m)
    (e : Fin (m + RegisteredCompare.nodes w + 1) ↪ Fin L)
    (target : Fin L) (kind : Fin 4) :
    signedFromData label low high e target kind =
      RegisteredCompare.signed label low high e target kind :=
  signedFromData_eq label low high e target kind

example {m w L : ℕ} (label e0 e1 scale : Fin w → Fin m)
    (e : Fin (m + RegisteredCompare.nodes w + 1) ↪ Fin L)
    (target : Fin L) :
    compareWordFromData label e0 e1 scale e target =
      RegisteredCompare.word label e0 e1 scale e target :=
  compareWordFromData_eq label e0 e1 scale e target

example (w b : ℕ) (hb : 0 < b) :
    selectFromData w b hb = RegisteredFrame.select w b hb ∧
    middleBlockFromData w b hb = RegisteredFrame.middleBlock w b hb ∧
    frameFullFromData w b hb = RegisteredFrame.full w b hb :=
  ⟨selectFromData_eq w b hb,
    middleBlockFromData_eq w b hb,
    frameFullFromData_eq w b hb⟩

example (c p b : ℕ) (hb : 0 < b) (stage : Fin (p + 1)) :
    stageWordFromData c p b hb stage = RegisteredScanLayer.word c p b hb stage :=
  stageWordFromData_eq c p b hb stage

example (c p b : ℕ) (hb : 0 < b) (i : Fin p) :
    blockFromData c p b hb i = RegisteredScanDepth.block c p b hb i :=
  blockFromData_eq c p b hb i

example (c p b : ℕ) (hb : 0 < b) (ws : List FiniteGateCode) (js : List (Fin p)) :
    wordFromData c p b hb ws js = RegisteredScanDepth.wordFrom c p b hb ws js :=
  wordFromData_eq c p b hb ws js

example (c p b : ℕ) (hb : 0 < b) :
    treeWordFromData c p b hb = RegisteredScanDepth.treeWord c p b hb :=
  treeWordFromData_eq c p b hb

example {m B R J k p : ℕ} (κ : ℕ) (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2 * B))) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b) :
    countWordFromData κ pre prob ratio k hB hcap b hb =
      RegisteredScanCountWord.word
        (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb :=
  countWordFromData_eq κ pre prob ratio k hB hcap b hb

example {m R J L : ℕ} (image : GrandDAGBlock (m + R) (Fin m))
    (pre : GrandDAGScan.Preimage m R J)
    (e : GrandDAGWord.Wires m J R pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L) :
    (copyData image pre e).code = GrandDAGWord.copyCode image pre e ∧
    (clearData image pre e).code = GrandDAGWord.clearCode image pre e ∧
    cleanupCodeFromData image pre e = GrandDAGWord.code image pre e :=
  ⟨copyData_code image pre e,
    clearData_code image pre e,
    cleanupCodeFromData_eq image pre e⟩

example {m B R J k p : ℕ} (κ : ℕ) (image : GrandDAGBlock (m + R) (Fin m))
    (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2 * B))) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b) :
    partialCleanupWordFromData κ image pre prob ratio k hB hcap b hb =
      RegisteredScanPartialCleanup.word
        (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
        image pre b hb hcap :=
  partialCleanupWordFromData_eq κ image pre prob ratio k hB hcap b hb

example {N : ℕ} {W' W : List FiniteGateCode}
    {ws' ws : List (Fin N)} {V' V : List FiniteGateCode}
    (hW : W' = W) (hws : ws' = ws) (hV : V' = V) (j : ℕ) :
    RegisteredScanInitialEmit.configPlan W' ws' V' =
      RegisteredScanInitialEmit.configPlan W ws V ∧
    RegisteredScanInitialEmit.plan W' ws' V' j =
      RegisteredScanInitialEmit.plan W ws V j ∧
    RegisteredScanInitialEmit.input W' ws' V' j =
      RegisteredScanInitialEmit.input W ws V j ∧
    RegisteredScanInitialEmit.budget W' ws' V' j =
      RegisteredScanInitialEmit.budget W ws V j ∧
    emit [] 0 [] (RegisteredScanInitialEmit.plan W' ws' V' j) =
      RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j) ∧
    RegisteredScanInitialEmit.budget W' ws' V' j ≤
      26 * (RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j)).length :=
  ⟨configPlan_congr hW hws hV,
    plan_congr hW hws hV j,
    input_congr hW hws hV j,
    budget_congr hW hws hV j,
    emit_plan_from_source hW hws hV j,
    budget_le_envelope_from_source hW hws hV j⟩

example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      ∀ {N : ℕ} {W' W : List FiniteGateCode} {ws' ws : List (Fin N)}
        {V' V : List FiniteGateCode}
        (_hW : W' = W) (_hws : ws' = ws) (_hV : V' = V) (j : ℕ),
        Runs M (RegisteredScanInitialEmit.input W' ws' V' j)
          (RegisteredScanConfiguredGate.request W ws V (RegisteredScanController.initial j))
          (C * (RegisteredScanInitialEmit.budget W' ws' V' j) ^ 12)
          (C * (RegisteredScanInitialEmit.budget W' ws' V' j) ^ 12) :=
  raw_request_from_source

example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      ∀ {N : ℕ} {W' : List FiniteGateCode} (g : FiniteGateCode) (gs : List FiniteGateCode)
        {ws' ws : List (Fin N)} {V' V : List FiniteGateCode}
        (_hW : W' = g :: gs) (_hws : ws' = ws) (_hV : V' = V) (j : ℕ),
      let after : RegisteredScanController.State N :=
        .running [.word gs, .erase ws, .word V, .repeat j]
      let B := RegisteredScanInitialEmit.budget W' ws' V' (j + 1)
      Runs M (RegisteredScanInitialEmit.input W' ws' V' (j + 1))
        (RegisteredScanConfiguredGate.response (g :: gs) ws V g after)
        (C * B ^ 12) (C * B ^ 12) ∧
      RegisteredScanController.advance (g :: gs) ws V (RegisteredScanController.initial (j + 1)) none =
        .ok (.silent, RegisteredScanConfiguredInitialRepeatBits.expanded (g :: gs) ws V j) ∧
      RegisteredScanController.advance (g :: gs) ws V
        (RegisteredScanConfiguredInitialRepeatBits.expanded (g :: gs) ws V j) none =
        .ok (.gate g, after) ∧
      RegisteredScanGateRecord.read
        (RegisteredScanConfiguredGate.response (g :: gs) ws V g after) =
        some (g, RegisteredScanConfiguredGate.envelope (g :: gs) ws V after) :=
  raw_first_gate_from_source

example {m B R J k p : ℕ} (κ : ℕ) (image : GrandDAGBlock (m + R) (Fin m))
    (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2 * B))) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (ws : List (Fin (RegisteredScanCleanupLayout.Width
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
      b hb pre.nodes (GrandDAGScan.block image pre).nodes)))
    (V : List FiniteGateCode) (j : ℕ) :
    partialCleanupPlanFromData κ image pre prob ratio k hB hcap b hb ws V j =
      RegisteredScanInitialEmit.plan
        (RegisteredScanPartialCleanup.word
          (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
          image pre b hb hcap) ws V j ∧
    emit [] 0 [] (partialCleanupPlanFromData κ image pre prob ratio k hB hcap b hb ws V j) =
      RegisteredScanConfiguredGate.envelope
        (RegisteredScanPartialCleanup.word
          (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
          image pre b hb hcap) ws V (RegisteredScanController.initial j) :=
  ⟨partialCleanupPlanFromData_eq κ image pre prob ratio k hB hcap b hb ws V j,
    emit_partialCleanupPlanFromData κ image pre prob ratio k hB hcap b hb ws V j⟩

example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      ∀ {m B R J p : ℕ} (κ : ℕ) (image : GrandDAGBlock (m + R) (Fin m))
        (pre : GrandDAGScan.Preimage m R J)
        (prob : GrandDAGBlock R (Fin (2 * B))) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
        (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
        (ws : List (Fin (RegisteredScanCleanupLayout.Width
          (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
          b hb pre.nodes (GrandDAGScan.block image pre).nodes)))
        (V : List FiniteGateCode) (j : ℕ),
        let W' := partialCleanupWordFromData κ image pre prob ratio k hB hcap b hb
        let W := RegisteredScanPartialCleanup.word
          (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
          image pre b hb hcap
        Runs M (RegisteredScanInitialEmit.input W' ws V j)
          (RegisteredScanConfiguredGate.request W ws V (RegisteredScanController.initial j))
          (C * (RegisteredScanInitialEmit.budget W' ws V j) ^ 12)
          (C * (RegisteredScanInitialEmit.budget W' ws V j) ^ 12) :=
  raw_request_partialCleanupPlanFromData

-- Concrete finite-data table dimensions for `chooseData`, `arithmeticData`, and `compareData`.
example : (chooseData 1 0 1 (by decide) 0).outputs.length = 4 := by
  rw [(chooseData 1 0 1 (by decide) 0).outputs_length]
  decide

example : (arithmeticData 1 1 (by decide)).outputs.length = 8 := by
  rw [(arithmeticData 1 1 (by decide)).outputs_length]
  decide

example {m w L : ℕ} (left right : Fin w → Fin m)
    (e : Fin (m + RegisteredCompare.nodes w + 1) ↪ Fin L) :
    (compareData left right e).outputs.length = 1 :=
  (compareData left right e).outputs_length

-- Concrete finite-data lowering into `RegisteredScanInitialEmit.plan` and controller transitions.
private def smallSourceData : GrandBooleanFiniteData.Data 1 1 1 3 where
  graph := Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.neg ⟨0, by decide⟩)
  outputs := [⟨1, by decide⟩]
  outputs_length := rfl
  physical := [⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]
  physical_length := rfl
  physical_nodup := by decide

private def smallExpectedWord : List FiniteGateCode :=
  [.x 0, .cx 2 0, .cx 0 1, .cx 2 0, .x 0]

private def smallWires : List (Fin 3) := [⟨0, by decide⟩]
private def smallReturnWord : List FiniteGateCode := [.cx 1 2]

private theorem smallSourceData_code : smallSourceData.code = smallExpectedWord := by decide

example :
    emit [] 0 [] (RegisteredScanInitialEmit.plan smallSourceData.code smallWires smallReturnWord 4) =
      RegisteredScanConfiguredGate.envelope smallExpectedWord smallWires smallReturnWord
        (RegisteredScanController.initial 4) :=
  emit_plan_from_source smallSourceData_code rfl rfl 4

example :
    RegisteredScanController.advance smallSourceData.code smallWires smallReturnWord
      (RegisteredScanController.initial 4) none =
      .ok (.silent,
        RegisteredScanConfiguredInitialRepeatBits.expanded
          smallExpectedWord smallWires smallReturnWord 3) := by
  rw [smallSourceData_code]
  rfl

example :
    RegisteredScanController.advance smallSourceData.code smallWires smallReturnWord
      (RegisteredScanConfiguredInitialRepeatBits.expanded
        smallSourceData.code smallWires smallReturnWord 3) none =
      .ok (.gate (.x 0),
        .running [.word [.cx 2 0, .cx 0 1, .cx 2 0, .x 0],
          .erase smallWires, .word smallReturnWord, .repeat 3]) := by
  rw [smallSourceData_code]
  rfl

#print axioms chooseData
#print axioms chooseData_out
#print axioms chooseData_embedding
#print axioms chooseData_code
#print axioms arithmeticData
#print axioms arithmeticData_out
#print axioms arithmeticData_embedding
#print axioms arithmeticData_code
#print axioms compareData
#print axioms compareData_out
#print axioms compareData_embedding
#print axioms compareData_code
#print axioms signedFromData
#print axioms signedFromData_eq
#print axioms compareWordFromData
#print axioms compareWordFromData_eq
#print axioms selectFromData
#print axioms selectFromData_eq
#print axioms middleBlockFromData
#print axioms middleBlockFromData_eq
#print axioms frameFullFromData
#print axioms frameFullFromData_eq
#print axioms stageWordFromData
#print axioms stageWordFromData_eq
#print axioms blockFromData
#print axioms blockFromData_eq
#print axioms wordFromData
#print axioms wordFromData_eq
#print axioms treeWordFromData
#print axioms treeWordFromData_eq
#print axioms countWordFromData
#print axioms countWordFromData_eq
#print axioms copyData
#print axioms copyData_code
#print axioms clearData
#print axioms clearData_code
#print axioms cleanupCodeFromData
#print axioms cleanupCodeFromData_eq
#print axioms partialCleanupWordFromData
#print axioms partialCleanupWordFromData_eq
#print axioms configPlan_congr
#print axioms plan_congr
#print axioms input_congr
#print axioms budget_congr
#print axioms emit_plan_from_source
#print axioms budget_le_envelope_from_source
#print axioms raw_request_from_source
#print axioms raw_first_gate_from_source
#print axioms partialCleanupPlanFromData
#print axioms partialCleanupPlanFromData_eq
#print axioms emit_partialCleanupPlanFromData
#print axioms raw_request_partialCleanupPlanFromData

-- Direct `TableBlock.toData` lowering restatements (`*TableData` and `*FromTables`).
example (c p b : ℕ) (hb : 0 < b) (stage : Fin (p + 1)) :
    (chooseTableData c p b hb stage).code = RegisteredScanLayer.load c p b hb stage :=
  chooseTableData_code c p b hb stage

example (w b : ℕ) (hb : 0 < b) :
    (arithmeticTableData w b hb).code = RegisteredFrame.load w b hb :=
  arithmeticTableData_code w b hb

example {m w L : ℕ} (left right : Fin w → Fin m)
    (e : Fin (m + RegisteredCompare.nodes w + 1) ↪ Fin L) :
    (compareTableData left right e).code = RegisteredCompare.code left right e :=
  compareTableData_code left right e

example (c p b : ℕ) (hb : 0 < b) :
    treeWordFromTables c p b hb = RegisteredScanDepth.treeWord c p b hb :=
  treeWordFromTables_eq c p b hb

example {m B R J k p : ℕ} (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : Matches (WireEnum.fin m) imageT image)
    (hpre : Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : Matches (WireEnum.fin (2 * B)) ratioT ratio)
    (ws : List (Fin (RegisteredScanCleanupLayout.Width
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
      b hb pre.nodes (GrandDAGScan.block image pre).nodes)))
    (V : List FiniteGateCode) (j : ℕ) :
    partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio =
      RegisteredScanPartialCleanup.word
        (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
        image pre b hb hcap ∧
    emit [] 0 []
      (partialCleanupPlanFromTables κ imageT image preT pre probT prob ratioT ratio
        k hB hcap b hb himage hpre hprob hratio ws V j) =
      RegisteredScanConfiguredGate.envelope
        (RegisteredScanPartialCleanup.word
          (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
          image pre b hb hcap) ws V (RegisteredScanController.initial j) :=
  ⟨partialCleanupWordFromTables_eq κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio,
   emit_partialCleanupPlanFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio ws V j⟩

example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      ∀ {m B R J p : ℕ} (κ : ℕ)
        (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
        (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
        (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
        (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
        (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
        (himage : Matches (WireEnum.fin m) imageT image)
        (hpre : Matches (WireEnum.fin (m + 1)) preT pre)
        (hprob : Matches (WireEnum.fin (2 * B)) probT prob)
        (hratio : Matches (WireEnum.fin (2 * B)) ratioT ratio)
        (ws : List (Fin (RegisteredScanCleanupLayout.Width
          (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
          b hb pre.nodes (GrandDAGScan.block image pre).nodes)))
        (V : List FiniteGateCode) (j : ℕ),
        let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let W := RegisteredScanPartialCleanup.word
          (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
          image pre b hb hcap
        Runs M (RegisteredScanInitialEmit.input W' ws V j)
          (RegisteredScanConfiguredGate.request W ws V (RegisteredScanController.initial j))
          (C * (RegisteredScanInitialEmit.budget W' ws V j) ^ 12)
          (C * (RegisteredScanInitialEmit.budget W' ws V j) ^ 12) :=
  raw_request_partialCleanupPlanFromTables

#print axioms chooseTableData
#print axioms chooseTableData_code
#print axioms arithmeticTableData
#print axioms arithmeticTableData_code
#print axioms compareTableData
#print axioms compareTableData_code
#print axioms signedFromTables
#print axioms signedFromTables_eq
#print axioms compareWordFromTables
#print axioms compareWordFromTables_eq
#print axioms selectFromTables
#print axioms selectFromTables_eq
#print axioms middleBlockFromTables
#print axioms middleBlockFromTables_eq
#print axioms frameFullFromTables
#print axioms frameFullFromTables_eq
#print axioms stageWordFromTables
#print axioms stageWordFromTables_eq
#print axioms blockFromTables
#print axioms blockFromTables_eq
#print axioms wordFromTables
#print axioms wordFromTables_eq
#print axioms treeWordFromTables
#print axioms treeWordFromTables_eq
#print axioms leafArrayTableData
#print axioms leafArrayTableData_code
#print axioms countWordFromTables
#print axioms countWordFromTables_eq
#print axioms copyTableData
#print axioms copyTableData_code
#print axioms clearTableData
#print axioms clearTableData_code
#print axioms cleanupCodeFromTables
#print axioms cleanupCodeFromTables_eq
#print axioms partialCleanupWordFromTables
#print axioms partialCleanupWordFromTables_eq
#print axioms partialCleanupPlanFromTables
#print axioms partialCleanupPlanFromTables_eq
#print axioms emit_partialCleanupPlanFromTables
#print axioms raw_request_partialCleanupPlanFromTables

-- Wave 3 Track B2: Unconditional nonemptiness, driver-loop budget bounds, and first-event composition.
example {m c p R J : ℕ}
    (g : GrandDAGBlock m (Fin (slots p * c))) (image : GrandDAGBlock (m + R) (Fin m))
    (pre : GrandDAGScan.Preimage m R J) (hc : 0 < c) (b : ℕ) (hb : 0 < b)
    (hcap : R + J = p + 1) :
    0 < (RegisteredScanCountFrame.countLoad g b hb).length ∧
    0 < (RegisteredScanPartialCleanup.word g image pre b hb hcap).length :=
  ⟨countLoad_length_pos g hc b hb,
   partialCleanupWord_length_pos g image pre hc b hb hcap⟩

example {m B R J k p : ℕ} (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : Matches (WireEnum.fin m) imageT image)
    (hpre : Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : Matches (WireEnum.fin (2 * B)) ratioT ratio)
    (ws : List (Fin (RegisteredScanCleanupLayout.Width
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
      b hb pre.nodes (GrandDAGScan.block image pre).nodes)))
    (V : List FiniteGateCode) (j : ℕ) :
    let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
    let W := RegisteredScanPartialCleanup.word
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
      image pre b hb hcap
    0 < W'.length ∧
    W' ≠ [] ∧
    RegisteredScanInitialEmit.budget W' ws V j ≤
      26 * (RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j)).length :=
  ⟨partialCleanupWordFromTables_length_pos κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio,
   partialCleanupWordFromTables_ne_nil κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio,
   budget_le_envelope_partialCleanupPlanFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio ws V j⟩

example {N : ℕ} {W' W : List FiniteGateCode}
    {ws' ws : List (Fin N)} {V' V : List FiniteGateCode}
    (hW : W' = W) (hws : ws' = ws) (hV : V' = V) (j : ℕ) :
    RegisteredScanDriverLoopStorage.budgetBits W' ws' V' j =
      RegisteredScanDriverLoopStorage.budgetBits W ws V j ∧
    RegisteredScanDriverLoopStorage.budgetBits W ws V j ≤
      RegisteredScanInitialEmit.budget W' ws' V' j :=
  ⟨driverBudgetBits_congr hW hws hV j,
   driverBudgetBits_le_emitBudget_from_source hW hws hV j⟩

example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      ∀ {N : ℕ} {W' W : List FiniteGateCode} {ws' ws : List (Fin N)}
        {V' V : List FiniteGateCode}
        (_hW : W' = W) (_hws : ws' = ws) (_hV : V' = V) (j : ℕ),
        let B := RegisteredScanInitialEmit.budget W' ws' V' j
        ∃ (k : ℕ) (event : RegisteredScanController.Event N)
          (next : RegisteredScanController.State N),
          RegisteredScanDriverLoop.FirstEvent W ws V [.repeat j] k event next ∧
          1 ≤ k ∧
          k ≤ RegisteredScanController.stateBudget W ws V (RegisteredScanController.initial j) ∧
          event ≠ .silent ∧
          Runs M (RegisteredScanInitialEmit.input W' ws' V' j)
            (RegisteredScanDispatcher.reply W ws V event next)
            (C * k * B ^ 12)
            (C * k * B ^ 12) :=
  raw_first_event_from_source

example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      ∀ {m B R J p : ℕ} (κ : ℕ)
        (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
        (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
        (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
        (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
        (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
        (himage : Matches (WireEnum.fin m) imageT image)
        (hpre : Matches (WireEnum.fin (m + 1)) preT pre)
        (hprob : Matches (WireEnum.fin (2 * B)) probT prob)
        (hratio : Matches (WireEnum.fin (2 * B)) ratioT ratio)
        (ws : List (Fin (RegisteredScanCleanupLayout.Width
          (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
          b hb pre.nodes (GrandDAGScan.block image pre).nodes)))
        (V : List FiniteGateCode) (j : ℕ),
        let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let W := RegisteredScanPartialCleanup.word
          (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
          image pre b hb hcap
        let B_emit := RegisteredScanInitialEmit.budget W' ws V j
        ∃ (steps : ℕ)
          (event : RegisteredScanController.Event
            (RegisteredScanCleanupLayout.Width
              (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
              b hb pre.nodes (GrandDAGScan.block image pre).nodes))
          (next : RegisteredScanController.State
            (RegisteredScanCleanupLayout.Width
              (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
              b hb pre.nodes (GrandDAGScan.block image pre).nodes)),
          RegisteredScanDriverLoop.FirstEvent W ws V [.repeat j] steps event next ∧
          1 ≤ steps ∧
          steps ≤ RegisteredScanController.stateBudget W ws V (RegisteredScanController.initial j) ∧
          event ≠ .silent ∧
          Runs M (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W ws V event next)
            (C * steps * B_emit ^ 12)
            (C * steps * B_emit ^ 12) :=
  raw_first_event_partialCleanupPlanFromTables

example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      ∀ {m B R J p : ℕ} (κ : ℕ)
        (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
        (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
        (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
        (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
        (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
        (himage : Matches (WireEnum.fin m) imageT image)
        (hpre : Matches (WireEnum.fin (m + 1)) preT pre)
        (hprob : Matches (WireEnum.fin (2 * B)) probT prob)
        (hratio : Matches (WireEnum.fin (2 * B)) ratioT ratio)
        (ws : List (Fin (RegisteredScanCleanupLayout.Width
          (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
          b hb pre.nodes (GrandDAGScan.block image pre).nodes)))
        (V : List FiniteGateCode) (j : ℕ),
        let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let W := RegisteredScanPartialCleanup.word
          (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
          image pre b hb hcap
        let hne := partialCleanupWordFromTables_ne_nil κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let gGate := W'.head hne
        let gs := W'.tail
        let after : RegisteredScanController.State
            (RegisteredScanCleanupLayout.Width
              (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
              b hb pre.nodes (GrandDAGScan.block image pre).nodes) :=
          .running [.word gs, .erase ws, .word V, .repeat j]
        let B_emit := RegisteredScanInitialEmit.budget W' ws V (j + 1)
        W = gGate :: gs ∧
        Runs M (RegisteredScanInitialEmit.input W' ws V (j + 1))
          (RegisteredScanConfiguredGate.response W ws V gGate after)
          (C * B_emit ^ 12) (C * B_emit ^ 12) ∧
        RegisteredScanController.advance W ws V (RegisteredScanController.initial (j + 1)) none =
          .ok (.silent, RegisteredScanConfiguredInitialRepeatBits.expanded W ws V j) ∧
        RegisteredScanController.advance W ws V
          (RegisteredScanConfiguredInitialRepeatBits.expanded W ws V j) none =
          .ok (.gate gGate, after) ∧
        RegisteredScanGateRecord.read
          (RegisteredScanConfiguredGate.response W ws V gGate after) =
          some (gGate, RegisteredScanConfiguredGate.envelope W ws V after) :=
  raw_first_gate_partialCleanupPlanFromTables

example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      ∀ {m B R J p : ℕ} (κ : ℕ)
        (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
        (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
        (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
        (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
        (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
        (himage : Matches (WireEnum.fin m) imageT image)
        (hpre : Matches (WireEnum.fin (m + 1)) preT pre)
        (hprob : Matches (WireEnum.fin (2 * B)) probT prob)
        (hratio : Matches (WireEnum.fin (2 * B)) ratioT ratio)
        {n steps : ℕ}
        {ts : List (RegisteredScanController.Task
          (RegisteredScanCleanupLayout.Width
            (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
            b hb pre.nodes (GrandDAGScan.block image pre).nodes))},
        let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
        let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
        let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let ws := GrandObserved.seedWires e
        let V := GrandReturned.swapWord e
        RegisteredScanController.Execution W' ws V steps
          (RegisteredScanController.initial n) (.running ts) →
        finiteWordLegal L W' = true ∧
        ∃ (k_ev : ℕ) (event : RegisteredScanController.Event L)
          (next : RegisteredScanController.State L),
          RegisteredScanDriverLoop.FirstEvent W' ws V ts k_ev event next ∧
          1 ≤ k_ev ∧
          k_ev ≤ RegisteredScanController.stateBudget W' ws V (.running ts) ∧
          event ≠ .silent ∧
          Runs M (RegisteredScanConfiguredGate.request W' ws V (.running ts))
            (RegisteredScanDispatcher.reply W' ws V event next)
            (C * k_ev * (RegisteredScanDriverLoopStorage.budgetBits W' ws V n) ^ 3)
            (C * k_ev * (RegisteredScanDriverLoopStorage.budgetBits W' ws V n) ^ 3) :=
  raw_driver_loop_partialCleanupFromTables

#print axioms countLoad_length_pos
#print axioms partialCleanupWord_length_pos
#print axioms partialCleanupWordFromTables_length_pos
#print axioms partialCleanupWordFromTables_ne_nil
#print axioms driverBudgetBits_congr
#print axioms driverBudgetBits_le_emitBudget_from_source
#print axioms budget_le_envelope_partialCleanupPlanFromTables
#print axioms raw_first_event_from_source
#print axioms raw_first_event_partialCleanupPlanFromTables
#print axioms raw_first_gate_partialCleanupPlanFromTables
#print axioms raw_driver_loop_partialCleanupFromTables

-- Wave 4 Track 4B1: Quantitative physical-width, gate-count, and initial-emit budget accounting.
example (w b : ℕ) (hb : 0 < b) :
    RegisteredFrame.width w b hb =
      2 * w + (RegisteredArithmetic.arithmeticTable w b hb).nodes + 16 * b + 19 :=
  frameWidthFromTables_eq w b hb

example (c p b : ℕ) (hb : 0 < b) (stage : Fin (p + 1)) :
    RegisteredScanLayer.width c p b hb =
      RegisteredFrame.width (massWidth c p) b hb +
        (bankWidth c p + (RegisteredScanChooser.chooseTable c p stage).nodes) :=
  layerWidthFromTables_eq c p b hb stage

example {m B R J k p : ℕ} (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : Matches (WireEnum.fin m) imageT image)
    (hpre : Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    RegisteredScanCountFrame.width
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb =
      RegisteredScanLayer.width (k + 1) p b hb +
        (m + (RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap).nodes) ∧
    RegisteredScanCleanupLayout.Width
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb
      pre.nodes (GrandDAGScan.block image pre).nodes =
      RegisteredScanLayer.width (k + 1) p b hb +
        (m + (RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap).nodes) +
        (m + (preT.nodes + (GrandDAGScan.blockTable imageT preT).nodes)) :=
  ⟨countFrameWidthFromTables_eq κ preT pre probT prob ratioT ratio k hB hcap b hb
      hpre hprob hratio,
   cleanupLayoutWidthFromTables_eq κ imageT image preT pre probT prob ratioT ratio k hB hcap b hb
      himage hpre hprob hratio⟩

example (w b : ℕ) (hb : 0 < b) :
    (finiteWordLegal (RegisteredFrame.width w b hb) (selectFromTables w b hb) = true ∧
     QueryCount (finiteCodeCircuit (RegisteredFrame.width w b hb) (selectFromTables w b hb)) = 0 ∧
     GateCount (finiteCodeCircuit (RegisteredFrame.width w b hb) (selectFromTables w b hb)) =
       (selectFromTables w b hb).length ∧
     (selectFromTables w b hb).length ≤ 2400 * (b + 1) + 736) ∧
    (finiteWordLegal (RegisteredFrame.width w b hb) (middleBlockFromTables w b hb) = true ∧
     (middleBlockFromTables w b hb).length = 2 * b + (selectFromTables w b hb).length ∧
     (middleBlockFromTables w b hb).length ≤ 2 * b + 2400 * (b + 1) + 736) ∧
    (finiteWordLegal (RegisteredFrame.width w b hb) (frameFullFromTables w b hb) = true ∧
     QueryCount (finiteCodeCircuit (RegisteredFrame.width w b hb) (frameFullFromTables w b hb)) = 0 ∧
     GateCount (finiteCodeCircuit (RegisteredFrame.width w b hb) (frameFullFromTables w b hb)) =
       (frameFullFromTables w b hb).length ∧
     (frameFullFromTables w b hb).length =
       2 * (arithmeticTableData w b hb).code.length +
         3 * (selectFromTables w b hb).length + 14 * b +
         4 * QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic.mcxCost b + 18 ∧
     (frameFullFromTables w b hb).length ≤
       2 * (30 * (256 * b * (w + b + 3) ^ 2 + 10 * w + 65 * b + 65) + 5 * b + 3) +
         3 * (2400 * (b + 1) + 736) + 134 * b + 78) :=
  ⟨selectFromTables_resources w b hb,
   middleBlockFromTables_legal_and_length w b hb,
   frameFullFromTables_resources w b hb⟩

example (c p b : ℕ) (hb : 0 < b) (stage : Fin (p + 1)) :
    (finiteWordLegal (RegisteredScanLayer.width c p b hb)
       (stageWordFromTables c p b hb stage) = true ∧
     QueryCount (finiteCodeCircuit (RegisteredScanLayer.width c p b hb)
       (stageWordFromTables c p b hb stage)) = 0 ∧
     GateCount (finiteCodeCircuit (RegisteredScanLayer.width c p b hb)
       (stageWordFromTables c p b hb stage)) =
       (stageWordFromTables c p b hb stage).length ∧
     (stageWordFromTables c p b hb stage).length =
       2 * (chooseTableData c p b hb stage).code.length +
         (frameFullFromTables (massWidth c p) b hb).length ∧
     (stageWordFromTables c p b hb stage).length ≤
       2 * (30 * RegisteredScanChooser.nodeCount c p + 2 * massWidth c p) +
         2 * (30 * (256 * b * (massWidth c p + b + 3) ^ 2 +
           10 * massWidth c p + 65 * b + 65) + 5 * b + 3) +
         3 * (2400 * (b + 1) + 736) + 134 * b + 78) ∧
    (finiteWordLegal (RegisteredScanLayer.width c p b hb)
       (treeWordFromTables c p b hb) = true ∧
     QueryCount (finiteCodeCircuit (RegisteredScanLayer.width c p b hb)
       (treeWordFromTables c p b hb)) = 0 ∧
     GateCount (finiteCodeCircuit (RegisteredScanLayer.width c p b hb)
       (treeWordFromTables c p b hb)) =
       (treeWordFromTables c p b hb).length ∧
     (treeWordFromTables c p b hb).length =
       (stageWordFromTables c p b hb 0).length +
         ((List.finRange p).map (fun i => 2 + (stageWordFromTables c p b hb i.succ).length)).sum) ∧
    (treeWordFromTables c p b hb).length ≤
      (p + 1) * RegisteredScanDepth.stageGateBound c p b + 2 * p :=
  ⟨stageWordFromTables_resources c p b hb stage,
   treeWordFromTables_resources c p b hb,
   treeWordFromTables_gate_bound c p b hb⟩

example {m B R J k p L : ℕ} (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (e : GrandDAGWord.Wires m J R pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : Matches (WireEnum.fin m) imageT image)
    (hpre : Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
    let Wc := countWordFromTables κ preT pre probT prob ratioT ratio
      k hB hcap b hb hpre hprob hratio
    let Wclean := cleanupCodeFromTables imageT image preT pre e himage hpre
    (finiteWordLegal (RegisteredScanCountFrame.width g b hb) Wc = true ∧
     QueryCount (finiteCodeCircuit (RegisteredScanCountFrame.width g b hb) Wc) = 0 ∧
     GateCount (finiteCodeCircuit (RegisteredScanCountFrame.width g b hb) Wc) = Wc.length ∧
     Wc.length =
       2 * (leafArrayTableData κ preT pre probT prob ratioT ratio
         k hB hcap b hb hpre hprob hratio).code.length +
         (treeWordFromTables (k + 1) p b hb).length) ∧
    Wc.length ≤
      2 * (30 * (RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap).nodes +
        slots p * (k + 1)) +
      (p + 1) * RegisteredScanDepth.stageGateBound (k + 1) p b + 2 * p ∧
    (finiteWordLegal L Wclean = true ∧
     QueryCount (finiteCodeCircuit L Wclean) = 0 ∧
     GateCount (finiteCodeCircuit L Wclean) = Wclean.length ∧
     Wclean.length =
       (copyTableData image preT pre e hpre).code.length +
         (clearTableData imageT image preT pre e himage hpre).code.length ∧
     Wclean.length ≤
       30 * (preT.nodes + (GrandDAGScan.blockTable imageT preT).nodes) + 2 * m + J) :=
  ⟨countWordFromTables_resources κ preT pre probT prob ratioT ratio k hB hcap b hb
      hpre hprob hratio,
   countWordFromTables_gate_bound κ preT pre probT prob ratioT ratio k hB hcap b hb
      hpre hprob hratio,
   cleanupCodeFromTables_resources imageT image preT pre e himage hpre⟩

example {m B R J k p : ℕ} (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : Matches (WireEnum.fin m) imageT image)
    (hpre : Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : Matches (WireEnum.fin (2 * B)) ratioT ratio)
    (ws : List (Fin (RegisteredScanCleanupLayout.Width
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
      b hb pre.nodes (GrandDAGScan.block image pre).nodes)))
    (V : List FiniteGateCode) (j : ℕ) :
    let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
    let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
    let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
    let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
    let W := RegisteredScanPartialCleanup.word g image pre b hb hcap
    let Wclean := cleanupCodeFromTables imageT image preT pre e himage hpre
    let G_bound :=
      2 * (30 * (RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap).nodes +
        slots p * (k + 1)) +
      (p + 1) * RegisteredScanDepth.stageGateBound (k + 1) p b + 2 * p +
      (30 * (preT.nodes + (GrandDAGScan.blockTable imageT preT).nodes) + 2 * m + J)
    (finiteWordLegal L W' = true ∧
     QueryCount (finiteCodeCircuit L W') = 0 ∧
     GateCount (finiteCodeCircuit L W') = W'.length ∧
     W'.length =
       2 * (leafArrayTableData κ preT pre probT prob ratioT ratio
         k hB hcap b hb hpre hprob hratio).code.length +
       (treeWordFromTables (k + 1) p b hb).length +
       Wclean.length ∧
     Wclean.length ≤
       30 * (preT.nodes + (GrandDAGScan.blockTable imageT preT).nodes) + 2 * m + J) ∧
    W'.length ≤ G_bound ∧
    work [] 0 []
      (partialCleanupPlanFromTables κ imageT image preT pre probT prob ratioT ratio
        k hB hcap b hb himage hpre hprob hratio ws V j) =
      (RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j)).length +
        6 * (W'.length + V.length) + 4 * ws.length + 13 ∧
    ((RegisteredScanInitialEmit.input W' ws V j).length ≤
       (RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j)).length +
         39 * (W'.length + V.length) + 24 * ws.length + 84 ∧
     RegisteredScanInitialEmit.budget W' ws V j ≤
       3 * (RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j)).length +
         45 * (G_bound + V.length) + 28 * ws.length + 98) :=
  ⟨partialCleanupWordFromTables_resources κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio,
   partialCleanupWordFromTables_gate_bound κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio,
   work_partialCleanupPlanFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio ws V j,
   budget_partialCleanupPlanFromTables_le κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio ws V j⟩

-- Concrete `m = 1, R = 1, J = 1` fixture instantiations for Wave 4 Track 4B1 theorems.
private def sampleImage : GrandDAGBlock (1 + 1) (Fin 1) :=
  (GrandDAGBlock.input 2).select (fun _ => 0)

private def sampleImageT : TableBlock (1 + 1) 1 :=
  (TableBlock.input 2).select (fun _ => 0)

private theorem sampleImage_matches :
    Matches (WireEnum.fin 1) sampleImageT sampleImage :=
  TableBlock.matches_select (WireEnum.fin 2) (WireEnum.fin 1)
    (TableBlock.input 2) (GrandDAGBlock.input 2) (fun _ => 0)
    (TableBlock.matches_input 2)

private def samplePre : GrandDAGScan.Preimage 1 1 1 :=
  (GrandDAGBlock.input 3).select (fun i => ⟨i.val, by omega⟩)

private def samplePreT : TableBlock (1 + 1 + 1) (1 + 1) :=
  (TableBlock.input 3).select (fun i => ⟨i.val, by omega⟩)

private theorem samplePre_matches :
    Matches (WireEnum.fin (1 + 1)) samplePreT samplePre :=
  TableBlock.matches_select (WireEnum.fin 3) (WireEnum.fin (1 + 1))
    (TableBlock.input 3) (GrandDAGBlock.input 3) (fun i => ⟨i.val, by omega⟩)
    (TableBlock.matches_input 3)

private def sampleProb : GrandDAGBlock 1 (Fin (2 * 1)) :=
  (GrandDAGBlock.input 1).select (fun _ => 0)

private def sampleProbT : TableBlock 1 (2 * 1) :=
  (TableBlock.input 1).select (fun _ => 0)

private theorem sampleProb_matches :
    Matches (WireEnum.fin (2 * 1)) sampleProbT sampleProb :=
  TableBlock.matches_select (WireEnum.fin 1) (WireEnum.fin (2 * 1))
    (TableBlock.input 1) (GrandDAGBlock.input 1) (fun _ => 0)
    (TableBlock.matches_input 1)

private def sampleRatio : GrandDAGBlock (2 * 1) (Fin (2 * 1)) :=
  (GrandDAGBlock.input 2).select (fun i => i)

private def sampleRatioT : TableBlock (2 * 1) (2 * 1) :=
  (TableBlock.input 2).select (fun i => i)

private theorem sampleRatio_matches :
    Matches (WireEnum.fin (2 * 1)) sampleRatioT sampleRatio :=
  TableBlock.matches_select (WireEnum.fin 2) (WireEnum.fin (2 * 1))
    (TableBlock.input 2) (GrandDAGBlock.input 2) (fun i => i)
    (TableBlock.matches_input 2)

example :
    sampleImageT.nodes = 0 ∧
    samplePreT.nodes = 0 ∧
    sampleProbT.nodes = 0 ∧
    sampleRatioT.nodes = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

example :
    RegisteredFrame.width 1 1 (by decide) =
      2 * 1 + (RegisteredArithmetic.arithmeticTable 1 1 (by decide)).nodes + 16 * 1 + 19 ∧
    RegisteredScanLayer.width 2 1 1 (by decide) =
      RegisteredFrame.width (massWidth 2 1) 1 (by decide) +
        (bankWidth 2 1 + (RegisteredScanChooser.chooseTable 2 1 0).nodes) ∧
    RegisteredScanCleanupLayout.Width
      (RegisteredScanSourceBank.leafArray 1 samplePre sampleProb sampleRatio 1 (by decide) (p := 1) rfl)
      1 (by decide) samplePre.nodes (GrandDAGScan.block sampleImage samplePre).nodes =
      RegisteredScanLayer.width (1 + 1) 1 1 (by decide) +
        (1 + (RegisteredScanSourceBank.leafArrayTable 1 samplePreT sampleProbT sampleRatioT
          1 (by decide) (p := 1) rfl).nodes) +
        (1 + (samplePreT.nodes + (GrandDAGScan.blockTable sampleImageT samplePreT).nodes)) ∧
    0 < (partialCleanupWordFromTables 1 sampleImageT sampleImage samplePreT samplePre
      sampleProbT sampleProb sampleRatioT sampleRatio 1 (by decide) (p := 1) rfl 1 (by decide)
      sampleImage_matches samplePre_matches sampleProb_matches sampleRatio_matches).length :=
  ⟨frameWidthFromTables_eq 1 1 (by decide),
   layerWidthFromTables_eq 2 1 1 (by decide) 0,
   cleanupLayoutWidthFromTables_eq 1 sampleImageT sampleImage samplePreT samplePre
      sampleProbT sampleProb sampleRatioT sampleRatio 1 (by decide) (p := 1) rfl 1 (by decide)
      sampleImage_matches samplePre_matches sampleProb_matches sampleRatio_matches,
   partialCleanupWordFromTables_length_pos 1 sampleImageT sampleImage samplePreT samplePre
      sampleProbT sampleProb sampleRatioT sampleRatio 1 (by decide) (p := 1) rfl 1 (by decide)
      sampleImage_matches samplePre_matches sampleProb_matches sampleRatio_matches⟩

#print axioms frameWidthFromTables_eq
#print axioms layerWidthFromTables_eq
#print axioms countFrameWidthFromTables_eq
#print axioms cleanupLayoutWidthFromTables_eq
#print axioms selectFromTables_resources
#print axioms middleBlockFromTables_legal_and_length
#print axioms frameFullFromTables_resources
#print axioms stageWordFromTables_resources
#print axioms treeWordFromTables_resources
#print axioms treeWordFromTables_gate_bound
#print axioms countWordFromTables_resources
#print axioms countWordFromTables_gate_bound
#print axioms cleanupCodeFromTables_resources
#print axioms partialCleanupWordFromTables_resources
#print axioms partialCleanupWordFromTables_gate_bound
#print axioms work_partialCleanupPlanFromTables
#print axioms budget_partialCleanupPlanFromTables_le

end Tests.CouplingCPFiniteSourcePlan
