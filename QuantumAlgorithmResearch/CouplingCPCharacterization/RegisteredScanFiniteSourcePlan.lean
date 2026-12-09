import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanBlockTables
import QuantumAlgorithmResearch.CouplingCPCharacterization.CountArrayOutputAddresses
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPartialCleanup
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanInitialEmitMachine
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanDriverLoop
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Finite-data lowering of the registered scan/arithmetic/cleanup gate words
and their connection to the initial runtime `Plan` emitter and raw request/gate
machines. Every DAG-to-gate step in the lowered partial-cleanup word goes
through `GrandBooleanFiniteData.Data.code`. Host construction of the finite
tables, address embeddings, and `Plan` syntax remains separately paid, and
executing the quantum gate returned by the controller remains external. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanFiniteSourcePlan
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open RegisteredScanMass

/-- Finite-data payload for the stage chooser DAG on `RegisteredScanLayer.chooseEmbedding`. -/
def chooseData (c p b : ℕ) (hb : 0 < b) (stage : Fin (p + 1)) :
    GrandBooleanFiniteData.Data (bankWidth c p) (RegisteredScanChooser.nodeCount c p)
      (2 * massWidth c p) (RegisteredScanLayer.width c p b hb) :=
  GrandBooleanFiniteData.reify
    (RegisteredScanLayer.graph c p stage)
    (RegisteredScanLayer.out c p stage)
    (RegisteredScanLayer.chooseEmbedding c p b hb)

theorem chooseData_out (c p b : ℕ) (hb : 0 < b) (stage : Fin (p + 1)) :
    (chooseData c p b hb stage).out = RegisteredScanLayer.out c p stage :=
  GrandBooleanFiniteData.out_reify
    (RegisteredScanLayer.graph c p stage)
    (RegisteredScanLayer.out c p stage)
    (RegisteredScanLayer.chooseEmbedding c p b hb)

theorem chooseData_embedding (c p b : ℕ) (hb : 0 < b) (stage : Fin (p + 1)) :
    (chooseData c p b hb stage).embedding = RegisteredScanLayer.chooseEmbedding c p b hb :=
  GrandBooleanFiniteData.embedding_reify
    (RegisteredScanLayer.graph c p stage)
    (RegisteredScanLayer.out c p stage)
    (RegisteredScanLayer.chooseEmbedding c p b hb)

theorem chooseData_code (c p b : ℕ) (hb : 0 < b) (stage : Fin (p + 1)) :
    (chooseData c p b hb stage).code = RegisteredScanLayer.load c p b hb stage :=
  GrandBooleanFiniteData.code_reify
    (RegisteredScanLayer.graph c p stage)
    (RegisteredScanLayer.out c p stage)
    (RegisteredScanLayer.chooseEmbedding c p b hb)

/-- Finite-data payload for the RR arithmetic DAG on `RegisteredFrame.sourceEmbedding`. -/
def arithmeticData (w b : ℕ) (hb : 0 < b) :
    GrandBooleanFiniteData.Data (2 * w) (RegisteredFrame.scratch w b hb)
      (RegisteredArithmetic.outputWidth b) (RegisteredFrame.width w b hb) :=
  GrandBooleanFiniteData.reify
    (RegisteredArithmetic.arithmetic w b hb).graph
    ((RegisteredArithmetic.arithmetic w b hb).out ∘ RegisteredArithmetic.address b)
    (RegisteredFrame.sourceEmbedding w b hb)

theorem arithmeticData_out (w b : ℕ) (hb : 0 < b) :
    (arithmeticData w b hb).out =
      (RegisteredArithmetic.arithmetic w b hb).out ∘ RegisteredArithmetic.address b :=
  GrandBooleanFiniteData.out_reify
    (RegisteredArithmetic.arithmetic w b hb).graph
    ((RegisteredArithmetic.arithmetic w b hb).out ∘ RegisteredArithmetic.address b)
    (RegisteredFrame.sourceEmbedding w b hb)

theorem arithmeticData_embedding (w b : ℕ) (hb : 0 < b) :
    (arithmeticData w b hb).embedding = RegisteredFrame.sourceEmbedding w b hb :=
  GrandBooleanFiniteData.embedding_reify
    (RegisteredArithmetic.arithmetic w b hb).graph
    ((RegisteredArithmetic.arithmetic w b hb).out ∘ RegisteredArithmetic.address b)
    (RegisteredFrame.sourceEmbedding w b hb)

theorem arithmeticData_code (w b : ℕ) (hb : 0 < b) :
    (arithmeticData w b hb).code = RegisteredFrame.load w b hb :=
  GrandBooleanFiniteData.code_reify
    (RegisteredArithmetic.arithmetic w b hb).graph
    ((RegisteredArithmetic.arithmetic w b hb).out ∘ RegisteredArithmetic.address b)
    (RegisteredFrame.sourceEmbedding w b hb)

/-- Finite-data payload for the comparator DAG `RegisteredCompare.program left right`. -/
def compareData {m w L : ℕ} (left right : Fin w → Fin m)
    (e : Fin (m + RegisteredCompare.nodes w + 1) ↪ Fin L) :
    GrandBooleanFiniteData.Data m (RegisteredCompare.nodes w) 1 L :=
  GrandBooleanFiniteData.reify
    (RegisteredCompare.program left right).graph
    (RegisteredCompare.program left right).out
    e

theorem compareData_out {m w L : ℕ} (left right : Fin w → Fin m)
    (e : Fin (m + RegisteredCompare.nodes w + 1) ↪ Fin L) :
    (compareData left right e).out = (RegisteredCompare.program left right).out :=
  GrandBooleanFiniteData.out_reify _ _ _

theorem compareData_embedding {m w L : ℕ} (left right : Fin w → Fin m)
    (e : Fin (m + RegisteredCompare.nodes w + 1) ↪ Fin L) :
    (compareData left right e).embedding = e :=
  GrandBooleanFiniteData.embedding_reify _ _ _

theorem compareData_code {m w L : ℕ} (left right : Fin w → Fin m)
    (e : Fin (m + RegisteredCompare.nodes w + 1) ↪ Fin L) :
    (compareData left right e).code = RegisteredCompare.code left right e :=
  GrandBooleanFiniteData.code_reify _ _ _

def signedFromData {m w L : ℕ} (label low high : Fin w → Fin m)
    (e : Fin (m + RegisteredCompare.nodes w + 1) ↪ Fin L)
    (target : Fin L) (kind : Fin 4) : List FiniteGateCode :=
  let cHigh := (compareData label high e).code
  let cLow := (compareData label low e).code
  (cHigh ++ cLow) ++
    QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic.phaseCode
      (RegisteredCompare.flag (m := m) (w := w) e) target kind ++
    (cLow ++ cHigh)

theorem signedFromData_eq {m w L : ℕ} (label low high : Fin w → Fin m)
    (e : Fin (m + RegisteredCompare.nodes w + 1) ↪ Fin L)
    (target : Fin L) (kind : Fin 4) :
    signedFromData label low high e target kind =
      RegisteredCompare.signed label low high e target kind := by
  simp only [signedFromData, compareData_code,
    RegisteredCompare.signed, RegisteredCompare.test, RegisteredCompare.untest]

def compareWordFromData {m w L : ℕ} (label e0 e1 scale : Fin w → Fin m)
    (e : Fin (m + RegisteredCompare.nodes w + 1) ↪ Fin L)
    (target : Fin L) : List FiniteGateCode :=
  signedFromData label e0 e1 e target 1 ++ signedFromData label e1 scale e target 2

theorem compareWordFromData_eq {m w L : ℕ} (label e0 e1 scale : Fin w → Fin m)
    (e : Fin (m + RegisteredCompare.nodes w + 1) ↪ Fin L)
    (target : Fin L) :
    compareWordFromData label e0 e1 scale e target =
      RegisteredCompare.word label e0 e1 scale e target := by
  simp only [compareWordFromData, signedFromData_eq, RegisteredCompare.word]

def selectFromData (w b : ℕ) (hb : 0 < b) : List FiniteGateCode :=
  compareWordFromData
    (RegisteredFrame.label b)
    (fun j => RegisteredFrame.field b (.boundary0 j))
    (fun j => RegisteredFrame.field b (.boundary1 j))
    (fun j => RegisteredFrame.field b (.scale j))
    (RegisteredFrame.compareEmbedding w b hb)
    (RegisteredFrame.target w b hb)

theorem selectFromData_eq (w b : ℕ) (hb : 0 < b) :
    selectFromData w b hb = RegisteredFrame.select w b hb := by
  simp only [selectFromData, compareWordFromData_eq, RegisteredFrame.select]

def middleBlockFromData (w b : ℕ) (hb : 0 < b) : List FiniteGateCode :=
  QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle.labelFairWord
      (RegisteredFrame.selector w b hb) ++
    selectFromData w b hb ++
    QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle.labelFairWord
      (RegisteredFrame.selector w b hb)

theorem middleBlockFromData_eq (w b : ℕ) (hb : 0 < b) :
    middleBlockFromData w b hb = RegisteredFrame.middleBlock w b hb := by
  simp only [middleBlockFromData, selectFromData_eq, RegisteredFrame.middleBlock]

/-- Complete three-call RR OAA core word lowered through `arithmeticData` and `compareData`. -/
def frameFullFromData (w b : ℕ) (hb : 0 < b) : List FiniteGateCode :=
  let loadCode := (arithmeticData w b hb).code
  loadCode ++ RegisteredFrame.amplify w b hb (middleBlockFromData w b hb) ++
    finiteWordAdjoint loadCode

theorem frameFullFromData_eq (w b : ℕ) (hb : 0 < b) :
    frameFullFromData w b hb = RegisteredFrame.full w b hb := by
  simp only [frameFullFromData, arithmeticData_code,
    middleBlockFromData_eq, RegisteredFrame.full]

/-- Single scan-stage word lowered through `chooseData` and `frameFullFromData`. -/
def stageWordFromData (c p b : ℕ) (hb : 0 < b) (stage : Fin (p + 1)) : List FiniteGateCode :=
  let loadCode := (chooseData c p b hb stage).code
  loadCode ++ frameFullFromData (massWidth c p) b hb ++ finiteWordAdjoint loadCode

theorem stageWordFromData_eq (c p b : ℕ) (hb : 0 < b) (stage : Fin (p + 1)) :
    stageWordFromData c p b hb stage = RegisteredScanLayer.word c p b hb stage := by
  simp only [stageWordFromData, chooseData_code, frameFullFromData_eq, RegisteredScanLayer.word]

def blockFromData (c p b : ℕ) (hb : 0 < b) (i : Fin p) : List FiniteGateCode :=
  RegisteredScanTransfer.transferWord c p b hb i ++ stageWordFromData c p b hb i.succ

theorem blockFromData_eq (c p b : ℕ) (hb : 0 < b) (i : Fin p) :
    blockFromData c p b hb i = RegisteredScanDepth.block c p b hb i := by
  simp only [blockFromData, stageWordFromData_eq, RegisteredScanDepth.block]

def wordFromData (c p b : ℕ) (hb : 0 < b) (ws : List FiniteGateCode) :
    List (Fin p) → List FiniteGateCode
  | [] => ws
  | i :: js => wordFromData c p b hb (ws ++ blockFromData c p b hb i) js

theorem wordFromData_eq (c p b : ℕ) (hb : 0 < b) (ws : List FiniteGateCode)
    (js : List (Fin p)) :
    wordFromData c p b hb ws js = RegisteredScanDepth.wordFrom c p b hb ws js := by
  induction js generalizing ws with
  | nil => rfl
  | cons i js ih =>
    simp only [wordFromData, RegisteredScanDepth.wordFrom, blockFromData_eq, ih]

/-- Ordered positive-depth tree word lowered through `chooseData` and `arithmeticData`. -/
def treeWordFromData (c p b : ℕ) (hb : 0 < b) : List FiniteGateCode :=
  wordFromData c p b hb (stageWordFromData c p b hb 0) (List.finRange p)

theorem treeWordFromData_eq (c p b : ℕ) (hb : 0 < b) :
    treeWordFromData c p b hb = RegisteredScanDepth.treeWord c p b hb := by
  simp only [treeWordFromData, wordFromData_eq, stageWordFromData_eq, RegisteredScanDepth.treeWord]

variable {m B R J p L : ℕ}

/-- Paid count-load / scan-tree / count-adjoint word lowered through
`GrandDAGCountOutputData.scanData` and `treeWordFromData`. -/
def countWordFromData (κ : ℕ) (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2 * B))) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b) :
    List FiniteGateCode :=
  let loadCode := (GrandDAGCountOutputData.scanData κ pre prob ratio k hB hcap b hb).code
  loadCode ++ treeWordFromData (k + 1) p b hb ++ finiteWordAdjoint loadCode

theorem countWordFromData_eq (κ : ℕ) (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2 * B))) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b) :
    countWordFromData κ pre prob ratio k hB hcap b hb =
      RegisteredScanCountWord.word
        (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb := by
  simp only [countWordFromData, GrandDAGCountOutputData.code_scanData,
    treeWordFromData_eq, RegisteredScanCountWord.word]

/-- Finite-data payload for the copy-x stage of `GrandDAGWord.code`. -/
def copyData (image : GrandDAGBlock (m + R) (Fin m)) (pre : GrandDAGScan.Preimage m R J)
    (e : GrandDAGWord.Wires m J R pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L) :
    GrandBooleanFiniteData.Data (m + R + J) pre.nodes m L :=
  GrandBooleanFiniteData.reify pre.graph (fun i => pre.out i.succ)
    ((GrandDAGWord.copyWire m J R pre.nodes (GrandDAGScan.block image pre).nodes).trans e)

theorem copyData_code (image : GrandDAGBlock (m + R) (Fin m)) (pre : GrandDAGScan.Preimage m R J)
    (e : GrandDAGWord.Wires m J R pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L) :
    (copyData image pre e).code = GrandDAGWord.copyCode image pre e :=
  GrandBooleanFiniteData.code_reify _ _ _

/-- Finite-data payload for the scanner/clear stage of `GrandDAGWord.code`. -/
def clearData (image : GrandDAGBlock (m + R) (Fin m)) (pre : GrandDAGScan.Preimage m R J)
    (e : GrandDAGWord.Wires m J R pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L) :
    GrandBooleanFiniteData.Data (m + R) (GrandDAGScan.block image pre).nodes (m + J) L :=
  GrandBooleanFiniteData.reify (GrandDAGScan.block image pre).graph
    (GrandDAGScan.block image pre).out
    ((GrandDAGWord.clearWire m J R pre.nodes (GrandDAGScan.block image pre).nodes).trans e)

theorem clearData_code (image : GrandDAGBlock (m + R) (Fin m)) (pre : GrandDAGScan.Preimage m R J)
    (e : GrandDAGWord.Wires m J R pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L) :
    (clearData image pre e).code = GrandDAGWord.clearCode image pre e :=
  GrandBooleanFiniteData.code_reify _ _ _

def cleanupCodeFromData (image : GrandDAGBlock (m + R) (Fin m))
    (pre : GrandDAGScan.Preimage m R J)
    (e : GrandDAGWord.Wires m J R pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L) :
    List FiniteGateCode :=
  (copyData image pre e).code ++ (clearData image pre e).code

theorem cleanupCodeFromData_eq (image : GrandDAGBlock (m + R) (Fin m))
    (pre : GrandDAGScan.Preimage m R J)
    (e : GrandDAGWord.Wires m J R pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L) :
    cleanupCodeFromData image pre e = GrandDAGWord.code image pre e := by
  simp only [cleanupCodeFromData, copyData_code, clearData_code, GrandDAGWord.code]

/-- Complete partial-cleanup word constructed from finite-data payloads
(`GrandDAGCountOutputData.scanData`, `chooseData`, `arithmeticData`, `copyData`,
and `clearData`). -/
def partialCleanupWordFromData (κ : ℕ) (image : GrandDAGBlock (m + R) (Fin m))
    (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2 * B))) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b) :
    List FiniteGateCode :=
  let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
  countWordFromData κ pre prob ratio k hB hcap b hb ++
    cleanupCodeFromData image pre
      (RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes)

theorem partialCleanupWordFromData_eq (κ : ℕ) (image : GrandDAGBlock (m + R) (Fin m))
    (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2 * B))) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b) :
    partialCleanupWordFromData κ image pre prob ratio k hB hcap b hb =
      RegisteredScanPartialCleanup.word
        (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
        image pre b hb hcap := by
  simp only [partialCleanupWordFromData, countWordFromData_eq,
    cleanupCodeFromData_eq, RegisteredScanPartialCleanup.word]

theorem configPlan_congr {N : ℕ} {W' W : List FiniteGateCode}
    {ws' ws : List (Fin N)} {V' V : List FiniteGateCode}
    (hW : W' = W) (hws : ws' = ws) (hV : V' = V) :
    RegisteredScanInitialEmit.configPlan W' ws' V' =
      RegisteredScanInitialEmit.configPlan W ws V := by
  subst hW; subst hws; subst hV; rfl

theorem plan_congr {N : ℕ} {W' W : List FiniteGateCode}
    {ws' ws : List (Fin N)} {V' V : List FiniteGateCode}
    (hW : W' = W) (hws : ws' = ws) (hV : V' = V) (j : ℕ) :
    RegisteredScanInitialEmit.plan W' ws' V' j =
      RegisteredScanInitialEmit.plan W ws V j := by
  subst hW; subst hws; subst hV; rfl

theorem input_congr {N : ℕ} {W' W : List FiniteGateCode}
    {ws' ws : List (Fin N)} {V' V : List FiniteGateCode}
    (hW : W' = W) (hws : ws' = ws) (hV : V' = V) (j : ℕ) :
    RegisteredScanInitialEmit.input W' ws' V' j =
      RegisteredScanInitialEmit.input W ws V j := by
  subst hW; subst hws; subst hV; rfl

theorem budget_congr {N : ℕ} {W' W : List FiniteGateCode}
    {ws' ws : List (Fin N)} {V' V : List FiniteGateCode}
    (hW : W' = W) (hws : ws' = ws) (hV : V' = V) (j : ℕ) :
    RegisteredScanInitialEmit.budget W' ws' V' j =
      RegisteredScanInitialEmit.budget W ws V j := by
  subst hW; subst hws; subst hV; rfl

/-- Emitting the runtime `Plan` constructed from finite-data words `W'`, `ws'`, `V'`
produces the exact original controller envelope for `W`, `ws`, `V`. -/
theorem emit_plan_from_source {N : ℕ} {W' W : List FiniteGateCode}
    {ws' ws : List (Fin N)} {V' V : List FiniteGateCode}
    (hW : W' = W) (hws : ws' = ws) (hV : V' = V) (j : ℕ) :
    emit [] 0 [] (RegisteredScanInitialEmit.plan W' ws' V' j) =
      RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j) := by
  rw [plan_congr hW hws hV, RegisteredScanInitialEmit.emit_plan]

theorem budget_le_envelope_from_source {N : ℕ} {W' W : List FiniteGateCode}
    {ws' ws : List (Fin N)} {V' V : List FiniteGateCode}
    (hW : W' = W) (hws : ws' = ws) (hV : V' = V) (j : ℕ) :
    RegisteredScanInitialEmit.budget W' ws' V' j ≤
      26 * (RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j)).length := by
  rw [budget_congr hW hws hV]
  exact RegisteredScanInitialEmit.budget_le_envelope W ws V j

/-- The fixed raw emitter+reversal machine consumes `RegisteredScanInitialEmit.input W' ws' V' j`
for any finite-data-lowered `W'`, `ws'`, `V'` and outputs the exact reversed initial request
for `W`, `ws`, `V`. -/
theorem raw_request_from_source :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      ∀ {N : ℕ} {W' W : List FiniteGateCode} {ws' ws : List (Fin N)}
        {V' V : List FiniteGateCode}
        (_hW : W' = W) (_hws : ws' = ws) (_hV : V' = V) (j : ℕ),
        Runs M (RegisteredScanInitialEmit.input W' ws' V' j)
          (RegisteredScanConfiguredGate.request W ws V (RegisteredScanController.initial j))
          (C * (RegisteredScanInitialEmit.budget W' ws' V' j) ^ 12)
          (C * (RegisteredScanInitialEmit.budget W' ws' V' j) ^ 12) := by
  obtain ⟨q, M, C, hC, hRun⟩ := RegisteredScanInitialEmit.raw_request
  refine ⟨q, M, C, hC, ?_⟩
  intro N W' W ws' ws V' V hW hws hV j
  subst hW; subst hws; subst hV
  exact hRun W' ws' V' j

/-- The fixed raw first-gate machine consumes `RegisteredScanInitialEmit.input W' ws' V' (j + 1)`
when the finite-data-lowered word satisfies `W' = g :: gs`, and produces the first gate response
together with the two controller transitions and decoded gate record. -/
theorem raw_first_gate_from_source :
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
        some (g, RegisteredScanConfiguredGate.envelope (g :: gs) ws V after) := by
  obtain ⟨q, M, C, hC, hFirst⟩ := RegisteredScanInitialEmit.raw_first_gate
  refine ⟨q, M, C, hC, ?_⟩
  intro N W' g gs ws' ws V' V hW hws hV j
  subst hW; subst hws; subst hV
  exact hFirst g gs ws' V' j

/-- Direct runtime `Plan` for the finite-data-lowered partial-cleanup word. -/
def partialCleanupPlanFromData (κ : ℕ) (image : GrandDAGBlock (m + R) (Fin m))
    (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2 * B))) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (ws : List (Fin (RegisteredScanCleanupLayout.Width
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
      b hb pre.nodes (GrandDAGScan.block image pre).nodes)))
    (V : List FiniteGateCode) (j : ℕ) : Plan :=
  RegisteredScanInitialEmit.plan
    (partialCleanupWordFromData κ image pre prob ratio k hB hcap b hb) ws V j

theorem partialCleanupPlanFromData_eq (κ : ℕ) (image : GrandDAGBlock (m + R) (Fin m))
    (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2 * B))) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (ws : List (Fin (RegisteredScanCleanupLayout.Width
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
      b hb pre.nodes (GrandDAGScan.block image pre).nodes)))
    (V : List FiniteGateCode) (j : ℕ) :
    partialCleanupPlanFromData κ image pre prob ratio k hB hcap b hb ws V j =
      RegisteredScanInitialEmit.plan
        (RegisteredScanPartialCleanup.word
          (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
          image pre b hb hcap) ws V j :=
  plan_congr (partialCleanupWordFromData_eq κ image pre prob ratio k hB hcap b hb) rfl rfl j

theorem emit_partialCleanupPlanFromData (κ : ℕ) (image : GrandDAGBlock (m + R) (Fin m))
    (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2 * B))) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (ws : List (Fin (RegisteredScanCleanupLayout.Width
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
      b hb pre.nodes (GrandDAGScan.block image pre).nodes)))
    (V : List FiniteGateCode) (j : ℕ) :
    emit [] 0 [] (partialCleanupPlanFromData κ image pre prob ratio k hB hcap b hb ws V j) =
      RegisteredScanConfiguredGate.envelope
        (RegisteredScanPartialCleanup.word
          (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
          image pre b hb hcap) ws V (RegisteredScanController.initial j) :=
  emit_plan_from_source (partialCleanupWordFromData_eq κ image pre prob ratio k hB hcap b hb) rfl rfl j

/-- Direct specialization of `raw_request_from_source` to `partialCleanupWordFromData`. -/
theorem raw_request_partialCleanupPlanFromData :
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
          (C * (RegisteredScanInitialEmit.budget W' ws V j) ^ 12) := by
  obtain ⟨q, M, C, hC, hRun⟩ := raw_request_from_source
  refine ⟨q, M, C, hC, ?_⟩
  intro m B R J p κ image pre prob ratio k hB hcap b hb ws V j
  exact hRun (partialCleanupWordFromData_eq κ image pre prob ratio k hB hcap b hb) rfl rfl j

/-! ## Direct `TableBlock.toData` Lowering (without `TableBlock.ofBlock` or `Data.reify`) -/

/-- Finite-data payload for `RegisteredScanChooser.chooseTable` constructed via
`TableBlock.toData` (`GrandBooleanFiniteData.fromValues`). -/
def chooseTableData (c p b : ℕ) (hb : 0 < b) (stage : Fin (p + 1)) :
    GrandBooleanFiniteData.Data (bankWidth c p)
      (RegisteredScanChooser.chooseTable c p stage).nodes
      (2 * massWidth c p) (RegisteredScanLayer.width c p b hb) :=
  (RegisteredScanChooser.chooseTable c p stage).toData
    (TableBlock.castEmbedding (RegisteredScanChooser.chooseTable_nodes c p stage)
      (RegisteredScanLayer.chooseEmbedding c p b hb))

theorem chooseTableData_code (c p b : ℕ) (hb : 0 < b) (stage : Fin (p + 1)) :
    (chooseTableData c p b hb stage).code = RegisteredScanLayer.load c p b hb stage :=
  (RegisteredScanChooser.chooseTable c p stage).toData_code_eq_of_matches_fin
    ⟨RegisteredScanChooser.nodeCount c p,
      RegisteredScanLayer.graph c p stage,
      RegisteredScanLayer.out c p stage⟩
    ((RegisteredScanChooser.matches_chooseTable c p stage).cast_nodes
      (RegisteredScanChooser.choose_nodes c p stage))
    (RegisteredScanLayer.chooseEmbedding c p b hb)

/-- Finite-data payload for `RegisteredArithmetic.arithmeticTable` constructed via
`TableBlock.toData` (`GrandBooleanFiniteData.fromValues`). -/
def arithmeticTableData (w b : ℕ) (hb : 0 < b) :
    GrandBooleanFiniteData.Data (2 * w)
      (RegisteredArithmetic.arithmeticTable w b hb).nodes
      (RegisteredArithmetic.outputWidth b) (RegisteredFrame.width w b hb) :=
  (RegisteredArithmetic.arithmeticTable w b hb).toData
    (TableBlock.castEmbedding (RegisteredArithmetic.arithmeticTable_nodes w b hb)
      (RegisteredFrame.sourceEmbedding w b hb))

theorem arithmeticTableData_code (w b : ℕ) (hb : 0 < b) :
    (arithmeticTableData w b hb).code = RegisteredFrame.load w b hb :=
  (RegisteredArithmetic.arithmeticTable w b hb).toData_code_eq_of_matches_fin
    ((RegisteredArithmetic.arithmetic w b hb).select (RegisteredArithmetic.address b))
    (RegisteredArithmetic.matches_arithmeticTable w b hb)
    (RegisteredFrame.sourceEmbedding w b hb)

/-- Finite-data payload for `RegisteredCompare.compareTable` constructed via
`TableBlock.toData` (`GrandBooleanFiniteData.fromValues`). -/
def compareTableData {m w L : ℕ} (left right : Fin w → Fin m)
    (e : Fin (m + RegisteredCompare.nodes w + 1) ↪ Fin L) :
    GrandBooleanFiniteData.Data m
      (RegisteredCompare.compareTable left right).nodes 1 L :=
  (RegisteredCompare.compareTable left right).toData
    (TableBlock.castEmbedding (RegisteredCompare.compareTable_nodes left right) e)

theorem compareTableData_code {m w L : ℕ} (left right : Fin w → Fin m)
    (e : Fin (m + RegisteredCompare.nodes w + 1) ↪ Fin L) :
    (compareTableData left right e).code = RegisteredCompare.code left right e :=
  (RegisteredCompare.compareTable left right).toData_code_eq_of_matches_fin
    (RegisteredCompare.program left right)
    (RegisteredCompare.matches_compareTable left right) e

def signedFromTables {m w L : ℕ} (label low high : Fin w → Fin m)
    (e : Fin (m + RegisteredCompare.nodes w + 1) ↪ Fin L)
    (target : Fin L) (kind : Fin 4) : List FiniteGateCode :=
  let cHigh := (compareTableData label high e).code
  let cLow := (compareTableData label low e).code
  (cHigh ++ cLow) ++
    QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic.phaseCode
      (RegisteredCompare.flag (m := m) (w := w) e) target kind ++
    (cLow ++ cHigh)

theorem signedFromTables_eq {m w L : ℕ} (label low high : Fin w → Fin m)
    (e : Fin (m + RegisteredCompare.nodes w + 1) ↪ Fin L)
    (target : Fin L) (kind : Fin 4) :
    signedFromTables label low high e target kind =
      RegisteredCompare.signed label low high e target kind := by
  simp only [signedFromTables, compareTableData_code,
    RegisteredCompare.signed, RegisteredCompare.test, RegisteredCompare.untest]

def compareWordFromTables {m w L : ℕ} (label e0 e1 scale : Fin w → Fin m)
    (e : Fin (m + RegisteredCompare.nodes w + 1) ↪ Fin L)
    (target : Fin L) : List FiniteGateCode :=
  signedFromTables label e0 e1 e target 1 ++ signedFromTables label e1 scale e target 2

theorem compareWordFromTables_eq {m w L : ℕ} (label e0 e1 scale : Fin w → Fin m)
    (e : Fin (m + RegisteredCompare.nodes w + 1) ↪ Fin L)
    (target : Fin L) :
    compareWordFromTables label e0 e1 scale e target =
      RegisteredCompare.word label e0 e1 scale e target := by
  simp only [compareWordFromTables, signedFromTables_eq, RegisteredCompare.word]

def selectFromTables (w b : ℕ) (hb : 0 < b) : List FiniteGateCode :=
  compareWordFromTables
    (RegisteredFrame.label b)
    (fun j => RegisteredFrame.field b (.boundary0 j))
    (fun j => RegisteredFrame.field b (.boundary1 j))
    (fun j => RegisteredFrame.field b (.scale j))
    (RegisteredFrame.compareEmbedding w b hb)
    (RegisteredFrame.target w b hb)

theorem selectFromTables_eq (w b : ℕ) (hb : 0 < b) :
    selectFromTables w b hb = RegisteredFrame.select w b hb := by
  simp only [selectFromTables, compareWordFromTables_eq, RegisteredFrame.select]

def middleBlockFromTables (w b : ℕ) (hb : 0 < b) : List FiniteGateCode :=
  QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle.labelFairWord
      (RegisteredFrame.selector w b hb) ++
    selectFromTables w b hb ++
    QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle.labelFairWord
      (RegisteredFrame.selector w b hb)

theorem middleBlockFromTables_eq (w b : ℕ) (hb : 0 < b) :
    middleBlockFromTables w b hb = RegisteredFrame.middleBlock w b hb := by
  simp only [middleBlockFromTables, selectFromTables_eq, RegisteredFrame.middleBlock]

def frameFullFromTables (w b : ℕ) (hb : 0 < b) : List FiniteGateCode :=
  let loadCode := (arithmeticTableData w b hb).code
  loadCode ++ RegisteredFrame.amplify w b hb (middleBlockFromTables w b hb) ++
    finiteWordAdjoint loadCode

theorem frameFullFromTables_eq (w b : ℕ) (hb : 0 < b) :
    frameFullFromTables w b hb = RegisteredFrame.full w b hb := by
  simp only [frameFullFromTables, arithmeticTableData_code,
    middleBlockFromTables_eq, RegisteredFrame.full]

def stageWordFromTables (c p b : ℕ) (hb : 0 < b) (stage : Fin (p + 1)) : List FiniteGateCode :=
  let loadCode := (chooseTableData c p b hb stage).code
  loadCode ++ frameFullFromTables (massWidth c p) b hb ++ finiteWordAdjoint loadCode

theorem stageWordFromTables_eq (c p b : ℕ) (hb : 0 < b) (stage : Fin (p + 1)) :
    stageWordFromTables c p b hb stage = RegisteredScanLayer.word c p b hb stage := by
  simp only [stageWordFromTables, chooseTableData_code,
    frameFullFromTables_eq, RegisteredScanLayer.word]

def blockFromTables (c p b : ℕ) (hb : 0 < b) (i : Fin p) : List FiniteGateCode :=
  RegisteredScanTransfer.transferWord c p b hb i ++ stageWordFromTables c p b hb i.succ

theorem blockFromTables_eq (c p b : ℕ) (hb : 0 < b) (i : Fin p) :
    blockFromTables c p b hb i = RegisteredScanDepth.block c p b hb i := by
  simp only [blockFromTables, stageWordFromTables_eq, RegisteredScanDepth.block]

def wordFromTables (c p b : ℕ) (hb : 0 < b) (ws : List FiniteGateCode) :
    List (Fin p) → List FiniteGateCode
  | [] => ws
  | i :: js => wordFromTables c p b hb (ws ++ blockFromTables c p b hb i) js

theorem wordFromTables_eq (c p b : ℕ) (hb : 0 < b) (ws : List FiniteGateCode)
    (js : List (Fin p)) :
    wordFromTables c p b hb ws js = RegisteredScanDepth.wordFrom c p b hb ws js := by
  induction js generalizing ws with
  | nil => rfl
  | cons i js ih =>
    simp only [wordFromTables, RegisteredScanDepth.wordFrom, blockFromTables_eq, ih]

def treeWordFromTables (c p b : ℕ) (hb : 0 < b) : List FiniteGateCode :=
  wordFromTables c p b hb (stageWordFromTables c p b hb 0) (List.finRange p)

theorem treeWordFromTables_eq (c p b : ℕ) (hb : 0 < b) :
    treeWordFromTables c p b hb = RegisteredScanDepth.treeWord c p b hb := by
  simp only [treeWordFromTables, wordFromTables_eq, stageWordFromTables_eq,
    RegisteredScanDepth.treeWord]

/-- Finite-data payload for `RegisteredScanSourceBank.leafArrayTable` constructed
via `TableBlock.toData`. -/
def leafArrayTableData (κ : ℕ)
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    GrandBooleanFiniteData.Data m
      (RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap).nodes
      (slots p * (k + 1))
      (RegisteredScanCountFrame.width
        (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb) :=
  let hm := RegisteredScanSourceBank.matches_leafArrayTable κ preT pre probT prob
    ratioT ratio k hB hcap hpre hprob hratio
  (RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap).toData
    (TableBlock.castEmbedding hm.nodes_eq
      (RegisteredScanCountFrame.countEmbedding
        (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb))

theorem leafArrayTableData_code (κ : ℕ)
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    (leafArrayTableData κ preT pre probT prob ratioT ratio k hB hcap b hb
      hpre hprob hratio).code =
      RegisteredScanCountFrame.countLoad
        (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb :=
  (RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap).toData_code_eq_of_matches_fin
    (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
    (RegisteredScanSourceBank.matches_leafArrayTable κ preT pre probT prob
      ratioT ratio k hB hcap hpre hprob hratio)
    (RegisteredScanCountFrame.countEmbedding
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb)

def countWordFromTables (κ : ℕ)
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    List FiniteGateCode :=
  let loadCode := (leafArrayTableData κ preT pre probT prob ratioT ratio
    k hB hcap b hb hpre hprob hratio).code
  loadCode ++ treeWordFromTables (k + 1) p b hb ++ finiteWordAdjoint loadCode

theorem countWordFromTables_eq (κ : ℕ)
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    countWordFromTables κ preT pre probT prob ratioT ratio k hB hcap b hb
      hpre hprob hratio =
      RegisteredScanCountWord.word
        (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb := by
  simp only [countWordFromTables, leafArrayTableData_code,
    treeWordFromTables_eq, RegisteredScanCountWord.word]

/-- Finite-data payload for `GrandDAGScan.copyTable` constructed via `TableBlock.toData`. -/
def copyTableData (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (e : GrandDAGWord.Wires m J R pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre) :
    GrandBooleanFiniteData.Data (m + R + J) (GrandDAGScan.copyTable preT).nodes m L :=
  let hm := GrandDAGScan.matches_copyTable preT pre hpre
  (GrandDAGScan.copyTable preT).toData
    (TableBlock.castEmbedding hm.nodes_eq
      ((GrandDAGWord.copyWire m J R pre.nodes (GrandDAGScan.block image pre).nodes).trans e))

theorem copyTableData_code (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (e : GrandDAGWord.Wires m J R pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre) :
    (copyTableData image preT pre e hpre).code = GrandDAGWord.copyCode image pre e :=
  (GrandDAGScan.copyTable preT).toData_code_eq_of_matches_fin
    (pre.select Fin.succ)
    (GrandDAGScan.matches_copyTable preT pre hpre)
    ((GrandDAGWord.copyWire m J R pre.nodes (GrandDAGScan.block image pre).nodes).trans e)

/-- Finite-data payload for `GrandDAGScan.blockTable` constructed via `TableBlock.toData`. -/
def clearTableData
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (e : GrandDAGWord.Wires m J R pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre) :
    GrandBooleanFiniteData.Data (m + R) (GrandDAGScan.blockTable imageT preT).nodes (m + J) L :=
  let hm := GrandDAGScan.matches_blockTable imageT image preT pre himage hpre
  (GrandDAGScan.blockTable imageT preT).toData
    (TableBlock.castEmbedding hm.nodes_eq
      ((GrandDAGWord.clearWire m J R pre.nodes (GrandDAGScan.block image pre).nodes).trans e))

theorem clearTableData_code
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (e : GrandDAGWord.Wires m J R pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre) :
    (clearTableData imageT image preT pre e himage hpre).code =
      GrandDAGWord.clearCode image pre e :=
  (GrandDAGScan.blockTable imageT preT).toData_code_eq_of_matches_fin
    (GrandDAGScan.block image pre)
    (GrandDAGScan.matches_blockTable imageT image preT pre himage hpre)
    ((GrandDAGWord.clearWire m J R pre.nodes (GrandDAGScan.block image pre).nodes).trans e)

def cleanupCodeFromTables
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (e : GrandDAGWord.Wires m J R pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre) :
    List FiniteGateCode :=
  (copyTableData image preT pre e hpre).code ++
    (clearTableData imageT image preT pre e himage hpre).code

theorem cleanupCodeFromTables_eq
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (e : GrandDAGWord.Wires m J R pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre) :
    cleanupCodeFromTables imageT image preT pre e himage hpre =
      GrandDAGWord.code image pre e := by
  simp only [cleanupCodeFromTables, copyTableData_code, clearTableData_code, GrandDAGWord.code]

/-- Complete partial-cleanup word constructed from explicit `TableBlock`s
(`leafArrayTable`, `chooseTable`, `arithmeticTable`, `compareTable`, `copyTable`,
and `blockTable`) via `TableBlock.toData`, without `TableBlock.ofBlock` or `Data.reify`. -/
def partialCleanupWordFromTables (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    List FiniteGateCode :=
  let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
  countWordFromTables κ preT pre probT prob ratioT ratio k hB hcap b hb hpre hprob hratio ++
    cleanupCodeFromTables imageT image preT pre
      (RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes)
      himage hpre

theorem partialCleanupWordFromTables_eq (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio =
      RegisteredScanPartialCleanup.word
        (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
        image pre b hb hcap := by
  simp only [partialCleanupWordFromTables, countWordFromTables_eq,
    cleanupCodeFromTables_eq, RegisteredScanPartialCleanup.word]

/-- Direct runtime `Plan` for `partialCleanupWordFromTables`. -/
def partialCleanupPlanFromTables (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio)
    (ws : List (Fin (RegisteredScanCleanupLayout.Width
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
      b hb pre.nodes (GrandDAGScan.block image pre).nodes)))
    (V : List FiniteGateCode) (j : ℕ) : Plan :=
  RegisteredScanInitialEmit.plan
    (partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio) ws V j

theorem partialCleanupPlanFromTables_eq (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio)
    (ws : List (Fin (RegisteredScanCleanupLayout.Width
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
      b hb pre.nodes (GrandDAGScan.block image pre).nodes)))
    (V : List FiniteGateCode) (j : ℕ) :
    partialCleanupPlanFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio ws V j =
      RegisteredScanInitialEmit.plan
        (RegisteredScanPartialCleanup.word
          (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
          image pre b hb hcap) ws V j :=
  plan_congr
    (partialCleanupWordFromTables_eq κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio) rfl rfl j

theorem emit_partialCleanupPlanFromTables (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio)
    (ws : List (Fin (RegisteredScanCleanupLayout.Width
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
      b hb pre.nodes (GrandDAGScan.block image pre).nodes)))
    (V : List FiniteGateCode) (j : ℕ) :
    emit [] 0 []
      (partialCleanupPlanFromTables κ imageT image preT pre probT prob ratioT ratio
        k hB hcap b hb himage hpre hprob hratio ws V j) =
      RegisteredScanConfiguredGate.envelope
        (RegisteredScanPartialCleanup.word
          (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
          image pre b hb hcap) ws V (RegisteredScanController.initial j) :=
  emit_plan_from_source
    (partialCleanupWordFromTables_eq κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio) rfl rfl j

/-- Direct specialization of `raw_request_from_source` to `partialCleanupWordFromTables`. -/
theorem raw_request_partialCleanupPlanFromTables :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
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
          (C * (RegisteredScanInitialEmit.budget W' ws V j) ^ 12) := by
  obtain ⟨q, M, C, hC, hRun⟩ := raw_request_from_source
  refine ⟨q, M, C, hC, ?_⟩
  intro m B R J p κ imageT image preT pre probT prob ratioT ratio k hB hcap b hb
    himage hpre hprob hratio ws V j
  exact hRun
    (partialCleanupWordFromTables_eq κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio) rfl rfl j

/-! ## Unconditional Nonemptiness, Driver-Loop Budget Bounds, and First-Event Composition -/

/-- Every count-load word for positive count bit-width `0 < c` has positive length,
since `grandBooleanCode` emits at least `slots p * c > 0` output copy gates. -/
theorem countLoad_length_pos {m c p : ℕ} (g : GrandDAGBlock m (Fin (slots p * c)))
    (hc : 0 < c) (b : ℕ) (hb : 0 < b) :
    0 < (RegisteredScanCountFrame.countLoad g b hb).length := by
  have hlen := grandBooleanCode_exact_length g.graph g.out
    (RegisteredScanCountFrame.countEmbedding g b hb)
  have hout : 0 < slots p * c := Nat.mul_pos (slots_pos p) hc
  dsimp only [RegisteredScanCountFrame.countLoad]
  omega

/-- Every partial-cleanup word for positive count bit-width `0 < c` has positive length. -/
theorem partialCleanupWord_length_pos {m c p R J : ℕ}
    (g : GrandDAGBlock m (Fin (slots p * c))) (image : GrandDAGBlock (m + R) (Fin m))
    (pre : GrandDAGScan.Preimage m R J) (hc : 0 < c) (b : ℕ) (hb : 0 < b)
    (hcap : R + J = p + 1) :
    0 < (RegisteredScanPartialCleanup.word g image pre b hb hcap).length := by
  have hlen := (RegisteredScanPartialCleanup.resources g image pre b hb hcap).2.2.2.1
  have hpos := countLoad_length_pos g hc b hb
  omega

/-- The table-lowered partial-cleanup word has positive length for all parameters. -/
theorem partialCleanupWordFromTables_length_pos (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    0 < (partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio).length := by
  rw [partialCleanupWordFromTables_eq]
  exact partialCleanupWord_length_pos
    (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
    image pre (Nat.succ_pos k) b hb hcap

/-- The table-lowered partial-cleanup word is unconditionally non-empty. -/
theorem partialCleanupWordFromTables_ne_nil (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio ≠ [] :=
  List.ne_nil_of_length_pos
    (partialCleanupWordFromTables_length_pos κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio)

theorem driverBudgetBits_congr {N : ℕ} {W' W : List FiniteGateCode}
    {ws' ws : List (Fin N)} {V' V : List FiniteGateCode}
    (hW : W' = W) (hws : ws' = ws) (hV : V' = V) (j : ℕ) :
    RegisteredScanDriverLoopStorage.budgetBits W' ws' V' j =
      RegisteredScanDriverLoopStorage.budgetBits W ws V j := by
  subst hW; subst hws; subst hV; rfl

/-- The driver-loop storage base `budgetBits` is bounded by the initial-emitter
budget `RegisteredScanInitialEmit.budget` for any equal lowered configuration. -/
theorem driverBudgetBits_le_emitBudget_from_source {N : ℕ} {W' W : List FiniteGateCode}
    {ws' ws : List (Fin N)} {V' V : List FiniteGateCode}
    (hW : W' = W) (hws : ws' = ws) (hV : V' = V) (j : ℕ) :
    RegisteredScanDriverLoopStorage.budgetBits W ws V j ≤
      RegisteredScanInitialEmit.budget W' ws' V' j := by
  rw [budget_congr hW hws hV]
  exact RegisteredScanInitialEmit.counter_config_le_budget W ws V j

/-- Specialization of `budget_le_envelope_from_source` to `partialCleanupWordFromTables`. -/
theorem budget_le_envelope_partialCleanupPlanFromTables (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio)
    (ws : List (Fin (RegisteredScanCleanupLayout.Width
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
      b hb pre.nodes (GrandDAGScan.block image pre).nodes)))
    (V : List FiniteGateCode) (j : ℕ) :
    let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
    let W := RegisteredScanPartialCleanup.word
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
      image pre b hb hcap
    RegisteredScanInitialEmit.budget W' ws V j ≤
      26 * (RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j)).length :=
  budget_le_envelope_from_source
    (partialCleanupWordFromTables_eq κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio) rfl rfl j

/-- Composing the raw initial-plan emitter+reversal machine (`ME`) with the raw
driver-loop machine (`ML`) yields a single fixed raw TM0 machine that consumes
`RegisteredScanInitialEmit.input W' ws' V' j` and outputs
`RegisteredScanDispatcher.reply W ws V event next` at the first external event
`(k, event, next)` in time and space `C * k * (RegisteredScanInitialEmit.budget W' ws' V' j) ^ 12`. -/
theorem raw_first_event_from_source :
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
            (C * k * B ^ 12) := by
  obtain ⟨qE, ME, CE, hCE, hEmit⟩ := RegisteredScanInitialEmit.raw_request
  obtain ⟨qL, ML, CL, hCL, hLoop⟩ := RegisteredScanDriverLoop.raw_loop
  refine ⟨(qE + 1) + qL, composeMachine ME ML, CE + CL + 1, by omega, ?_⟩
  intro N W' W ws' ws V' V hW hws hV j
  subst hW; subst hws; subst hV
  dsimp only
  let B := RegisteredScanInitialEmit.budget W' ws' V' j
  let D := RegisteredScanDriverLoopStorage.budgetBits W' ws' V' j
  have hinit : RegisteredScanController.Execution W' ws' V' 0
      (RegisteredScanController.initial j) (.running [.repeat j]) :=
    RegisteredScanController.Execution.nil (RegisteredScanController.initial j)
  obtain ⟨k, event, next, hfirst, hk, hbudget, hne, hRunL⟩ := hLoop W' ws' V' hinit
  refine ⟨k, event, next, hfirst, hk, hbudget, hne, ?_⟩
  have hB : 1 ≤ B := RegisteredScanInitialEmit.budget_pos W' ws' V' j
  have hD : D ≤ B := RegisteredScanInitialEmit.counter_config_le_budget W' ws' V' j
  have hpow : B ^ 3 ≤ B ^ 12 := Nat.pow_le_pow_right hB (by decide)
  have hD12 : D ^ 3 ≤ B ^ 12 := (Nat.pow_le_pow_left hD 3).trans hpow
  have hLoopFee : CL * k * D ^ 3 ≤ CL * k * B ^ 12 := Nat.mul_le_mul_left (CL * k) hD12
  have hB12k : B ^ 12 ≤ k * B ^ 12 := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (B ^ 12) hk
  have hEmitFee : CE * B ^ 12 ≤ CE * (k * B ^ 12) := Nat.mul_le_mul_left CE hB12k
  have hone : 1 ≤ k * B ^ 12 := (Nat.one_le_pow 12 B hB).trans hB12k
  have hclock : CE * B ^ 12 + CL * k * D ^ 3 + 1 ≤ (CE + CL + 1) * k * B ^ 12 := by
    calc
      CE * B ^ 12 + CL * k * D ^ 3 + 1
        ≤ CE * (k * B ^ 12) + CL * k * B ^ 12 + k * B ^ 12 :=
          Nat.add_le_add (Nat.add_le_add hEmitFee hLoopFee) hone
      _ = (CE + CL + 1) * k * B ^ 12 := by ring
  have hsE : CE * B ^ 12 ≤ (CE + CL + 1) * k * B ^ 12 := by
    calc
      CE * B ^ 12 ≤ CE * (k * B ^ 12) := hEmitFee
      _ = CE * k * B ^ 12 := by ring
      _ ≤ (CE + CL + 1) * k * B ^ 12 :=
          Nat.mul_le_mul_right (B ^ 12) (Nat.mul_le_mul_right k (by omega))
  have hsL : CL * k * D ^ 3 ≤ (CE + CL + 1) * k * B ^ 12 :=
    hLoopFee.trans (Nat.mul_le_mul_right (B ^ 12) (Nat.mul_le_mul_right k (by omega)))
  exact compose_runs ME ML _ _ _ (CE * B ^ 12) (CE * B ^ 12) (CL * k * D ^ 3) (CL * k * D ^ 3)
    ((CE + CL + 1) * k * B ^ 12) ((CE + CL + 1) * k * B ^ 12)
    (hEmit W' ws' V' j) hRunL hclock hsE hsL

/-- Direct specialization of `raw_first_event_from_source` to `partialCleanupWordFromTables`. -/
theorem raw_first_event_partialCleanupPlanFromTables :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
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
            (C * steps * B_emit ^ 12) := by
  obtain ⟨q, M, C, hC, hRun⟩ := raw_first_event_from_source
  refine ⟨q, M, C, hC, ?_⟩
  intro m B R J p κ imageT image preT pre probT prob ratioT ratio k hB hcap b hb
    himage hpre hprob hratio ws V j
  exact hRun
    (partialCleanupWordFromTables_eq κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio) rfl rfl j

/-- Direct specialization of `raw_first_gate_from_source` to `partialCleanupWordFromTables`
on repetition count `j + 1`, using `partialCleanupWordFromTables_ne_nil` so the first gate
`gGate` and tail `gs` are extracted unconditionally without an external `W' = g :: gs` premise. -/
theorem raw_first_gate_partialCleanupPlanFromTables :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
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
          some (gGate, RegisteredScanConfiguredGate.envelope W ws V after) := by
  obtain ⟨q, M, C, hC, hFirst⟩ := raw_first_gate_from_source
  refine ⟨q, M, C, hC, ?_⟩
  intro m B R J p κ imageT image preT pre probT prob ratioT ratio k hB hcap b hb
    himage hpre hprob hratio ws V j
  dsimp only
  let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio
  let W := RegisteredScanPartialCleanup.word
    (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
    image pre b hb hcap
  let hne := partialCleanupWordFromTables_ne_nil κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio
  have hW'_cons : W' = W'.head hne :: W'.tail := (List.cons_head_tail hne).symm
  have hW_eq : W = W'.head hne :: W'.tail :=
    (partialCleanupWordFromTables_eq κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio).symm.trans hW'_cons
  rcases hFirst (W'.head hne) W'.tail hW'_cons (ws := ws) rfl (V := V) rfl j with
    ⟨hRun, hSilent, hGate, hRead⟩
  rw [← hW_eq] at hRun hSilent hGate hRead
  exact ⟨hW_eq, hRun, hSilent, hGate, hRead⟩

/-- Specialization of `RegisteredScanDriverLoop.raw_loop` to the table-lowered source word
`W' := partialCleanupWordFromTables ...`, `ws := GrandObserved.seedWires e`, and
`V := GrandReturned.swapWord e`, bundling `finiteWordLegal L W' = true`, `FirstEvent`, and `Runs M`. -/
theorem raw_driver_loop_partialCleanupFromTables :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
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
            (C * k_ev * (RegisteredScanDriverLoopStorage.budgetBits W' ws V n) ^ 3) := by
  obtain ⟨q, M, C, hC, hLoop⟩ := RegisteredScanDriverLoop.raw_loop
  refine ⟨q, M, C, hC, ?_⟩
  intro m B R J p κ imageT image preT pre probT prob ratioT ratio k hB hcap b hb
    himage hpre hprob hratio n steps ts
  dsimp only
  intro hex
  refine ⟨?_, hLoop _ _ _ hex⟩
  rw [partialCleanupWordFromTables_eq]
  exact (RegisteredScanPartialCleanup.resources
    (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
    image pre b hb hcap).1

/-! ## Quantitative Physical-Width, Gate-Count, and Initial-Emit Budget Accounting for `*FromTables` -/

/-- The registered-frame physical wire width expressed via
`(RegisteredArithmetic.arithmeticTable w b hb).nodes`. -/
theorem frameWidthFromTables_eq (w b : ℕ) (hb : 0 < b) :
    RegisteredFrame.width w b hb =
      2 * w + (RegisteredArithmetic.arithmeticTable w b hb).nodes + 16 * b + 19 := by
  rw [RegisteredFrame.width_exact]
  dsimp only [RegisteredFrame.scratch]
  rw [← RegisteredArithmetic.arithmeticTable_nodes]

/-- The scan-layer physical wire width expressed via
`(RegisteredScanChooser.chooseTable c p stage).nodes`. -/
theorem layerWidthFromTables_eq (c p b : ℕ) (hb : 0 < b) (stage : Fin (p + 1)) :
    RegisteredScanLayer.width c p b hb =
      RegisteredFrame.width (massWidth c p) b hb +
        (bankWidth c p + (RegisteredScanChooser.chooseTable c p stage).nodes) := by
  rw [RegisteredScanChooser.chooseTable_nodes]
  rfl

/-- The count-frame physical wire width expressed via
`(RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap).nodes`. -/
theorem countFrameWidthFromTables_eq (κ : ℕ)
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    RegisteredScanCountFrame.width
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb =
      RegisteredScanLayer.width (k + 1) p b hb +
        (m + (RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap).nodes) := by
  rw [RegisteredScanSourceBank.leafArrayTable_nodes_eq κ preT pre probT prob
    ratioT ratio k hB hcap hpre hprob hratio]

/-- The full partial-cleanup physical wire width expressed via explicit table node counts
`(leafArrayTable ...).nodes`, `preT.nodes`, and `(GrandDAGScan.blockTable imageT preT).nodes`. -/
theorem cleanupLayoutWidthFromTables_eq (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    RegisteredScanCleanupLayout.Width
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb
      pre.nodes (GrandDAGScan.block image pre).nodes =
      RegisteredScanLayer.width (k + 1) p b hb +
        (m + (RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap).nodes) +
        (m + (preT.nodes + (GrandDAGScan.blockTable imageT preT).nodes)) := by
  dsimp only [RegisteredScanCleanupLayout.Width, RegisteredScanCleanupLayout.Fresh]
  rw [countFrameWidthFromTables_eq κ preT pre probT prob ratioT ratio k hB hcap b hb
    hpre hprob hratio, hpre.nodes_eq,
    GrandDAGScan.blockTable_nodes_eq imageT image preT pre himage hpre]

/-- Legality, zero query count, gate count, and explicit upper bound for `selectFromTables`. -/
theorem selectFromTables_resources (w b : ℕ) (hb : 0 < b) :
    finiteWordLegal (RegisteredFrame.width w b hb) (selectFromTables w b hb) = true ∧
    QueryCount (finiteCodeCircuit (RegisteredFrame.width w b hb) (selectFromTables w b hb)) = 0 ∧
    GateCount (finiteCodeCircuit (RegisteredFrame.width w b hb) (selectFromTables w b hb)) =
      (selectFromTables w b hb).length ∧
    (selectFromTables w b hb).length ≤ 2400 * (b + 1) + 736 := by
  rw [selectFromTables_eq]
  have h := RegisteredCompare.word_resources
    (RegisteredFrame.label b)
    (fun j => RegisteredFrame.field b (.boundary0 j))
    (fun j => RegisteredFrame.field b (.boundary1 j))
    (fun j => RegisteredFrame.field b (.scale j))
    (RegisteredFrame.compareEmbedding w b hb)
    (RegisteredFrame.target w b hb)
    (RegisteredFrame.target_compare_outside w b hb)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- Legality, exact length decomposition, and upper bound for `middleBlockFromTables`. -/
theorem middleBlockFromTables_legal_and_length (w b : ℕ) (hb : 0 < b) :
    finiteWordLegal (RegisteredFrame.width w b hb) (middleBlockFromTables w b hb) = true ∧
    (middleBlockFromTables w b hb).length = 2 * b + (selectFromTables w b hb).length ∧
    (middleBlockFromTables w b hb).length ≤ 2 * b + 2400 * (b + 1) + 736 := by
  have hl : finiteWordLegal (RegisteredFrame.width w b hb) (middleBlockFromTables w b hb) = true := by
    rw [middleBlockFromTables_eq]
    exact RegisteredFrame.block_legal w b hb
  have hlen : (middleBlockFromTables w b hb).length = 2 * b + (selectFromTables w b hb).length := by
    simp only [middleBlockFromTables, List.length_append,
      QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle.labelFairWord_length]
    omega
  have hs := (selectFromTables_resources w b hb).2.2.2
  exact ⟨hl, hlen, by omega⟩

/-- Legality, zero query count, gate count, exact length decomposition, and upper bound
for `frameFullFromTables`. -/
theorem frameFullFromTables_resources (w b : ℕ) (hb : 0 < b) :
    finiteWordLegal (RegisteredFrame.width w b hb) (frameFullFromTables w b hb) = true ∧
    QueryCount (finiteCodeCircuit (RegisteredFrame.width w b hb) (frameFullFromTables w b hb)) = 0 ∧
    GateCount (finiteCodeCircuit (RegisteredFrame.width w b hb) (frameFullFromTables w b hb)) =
      (frameFullFromTables w b hb).length ∧
    (frameFullFromTables w b hb).length =
      2 * (arithmeticTableData w b hb).code.length +
        3 * (selectFromTables w b hb).length + 14 * b +
        4 * QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic.mcxCost b + 18 ∧
    (frameFullFromTables w b hb).length ≤
      2 * (30 * (256 * b * (w + b + 3) ^ 2 + 10 * w + 65 * b + 65) + 5 * b + 3) +
        3 * (2400 * (b + 1) + 736) + 134 * b + 78 := by
  rw [frameFullFromTables_eq, arithmeticTableData_code, selectFromTables_eq]
  exact RegisteredFrame.full_resources w b hb

/-- Legality, zero query count, gate count, exact length decomposition, and upper bound
for `stageWordFromTables`. -/
theorem stageWordFromTables_resources (c p b : ℕ) (hb : 0 < b) (stage : Fin (p + 1)) :
    finiteWordLegal (RegisteredScanLayer.width c p b hb)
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
        3 * (2400 * (b + 1) + 736) + 134 * b + 78 := by
  rw [stageWordFromTables_eq, chooseTableData_code, frameFullFromTables_eq]
  exact RegisteredScanLayer.word_resources c p b hb stage

/-- Legality, zero query count, gate count, and stage-wise length decomposition
for `treeWordFromTables`. -/
theorem treeWordFromTables_resources (c p b : ℕ) (hb : 0 < b) :
    finiteWordLegal (RegisteredScanLayer.width c p b hb)
      (treeWordFromTables c p b hb) = true ∧
    QueryCount (finiteCodeCircuit (RegisteredScanLayer.width c p b hb)
      (treeWordFromTables c p b hb)) = 0 ∧
    GateCount (finiteCodeCircuit (RegisteredScanLayer.width c p b hb)
      (treeWordFromTables c p b hb)) =
      (treeWordFromTables c p b hb).length ∧
    (treeWordFromTables c p b hb).length =
      (stageWordFromTables c p b hb 0).length +
        ((List.finRange p).map (fun i => 2 + (stageWordFromTables c p b hb i.succ).length)).sum := by
  have h := RegisteredScanDepth.tree_resources c p b hb
  have hmap :
      (List.finRange p).map (fun i => 2 + (stageWordFromTables c p b hb i.succ).length) =
        (List.finRange p).map (fun i => 2 + (RegisteredScanLayer.word c p b hb i.succ).length) := by
    apply List.map_congr_left
    intro i _
    rw [stageWordFromTables_eq]
  rw [treeWordFromTables_eq, stageWordFromTables_eq, hmap]
  exact h

/-- Explicit polynomial upper bound on `(treeWordFromTables c p b hb).length`. -/
theorem treeWordFromTables_gate_bound (c p b : ℕ) (hb : 0 < b) :
    (treeWordFromTables c p b hb).length ≤
      (p + 1) * RegisteredScanDepth.stageGateBound c p b + 2 * p := by
  rw [treeWordFromTables_eq,
    ← (finiteCodeCircuit_counts (RegisteredScanLayer.width c p b hb)
      (RegisteredScanDepth.treeWord c p b hb)).2]
  exact RegisteredScanDepth.tree_gate_bound c p b hb

/-- Legality, zero query count, gate count, and exact length decomposition
for `countWordFromTables`. -/
theorem countWordFromTables_resources (κ : ℕ)
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
    let Wc := countWordFromTables κ preT pre probT prob ratioT ratio
      k hB hcap b hb hpre hprob hratio
    finiteWordLegal (RegisteredScanCountFrame.width g b hb) Wc = true ∧
    QueryCount (finiteCodeCircuit (RegisteredScanCountFrame.width g b hb) Wc) = 0 ∧
    GateCount (finiteCodeCircuit (RegisteredScanCountFrame.width g b hb) Wc) = Wc.length ∧
    Wc.length =
      2 * (leafArrayTableData κ preT pre probT prob ratioT ratio
        k hB hcap b hb hpre hprob hratio).code.length +
        (treeWordFromTables (k + 1) p b hb).length := by
  dsimp only
  rw [countWordFromTables_eq, leafArrayTableData_code, treeWordFromTables_eq]
  exact RegisteredScanCountWord.word_resources
    (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb

/-- Explicit gate-count bound for `countWordFromTables` in terms of
`(RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap).nodes`. -/
theorem countWordFromTables_gate_bound (κ : ℕ)
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    (countWordFromTables κ preT pre probT prob ratioT ratio
      k hB hcap b hb hpre hprob hratio).length ≤
      2 * (30 * (RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap).nodes +
        slots p * (k + 1)) +
      (p + 1) * RegisteredScanDepth.stageGateBound (k + 1) p b + 2 * p := by
  let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
  rw [countWordFromTables_eq,
    RegisteredScanSourceBank.leafArrayTable_nodes_eq κ preT pre probT prob
      ratioT ratio k hB hcap hpre hprob hratio,
    ← (finiteCodeCircuit_counts (RegisteredScanCountFrame.width g b hb)
      (RegisteredScanCountWord.word g b hb)).2]
  exact RegisteredScanCountWord.word_gate_bound g b hb

/-- Legality, zero query count, gate count, exact length decomposition, and explicit
table-node bound for `cleanupCodeFromTables`. -/
theorem cleanupCodeFromTables_resources
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (e : GrandDAGWord.Wires m J R pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre) :
    let Wclean := cleanupCodeFromTables imageT image preT pre e himage hpre
    finiteWordLegal L Wclean = true ∧
    QueryCount (finiteCodeCircuit L Wclean) = 0 ∧
    GateCount (finiteCodeCircuit L Wclean) = Wclean.length ∧
    Wclean.length =
      (copyTableData image preT pre e hpre).code.length +
        (clearTableData imageT image preT pre e himage hpre).code.length ∧
    Wclean.length ≤
      30 * (preT.nodes + (GrandDAGScan.blockTable imageT preT).nodes) + 2 * m + J := by
  dsimp only
  have hlen :
      (cleanupCodeFromTables imageT image preT pre e himage hpre).length =
        (copyTableData image preT pre e hpre).code.length +
          (clearTableData imageT image preT pre e himage hpre).code.length := by
    simp only [cleanupCodeFromTables, List.length_append]
  have hr := GrandDAGWord.resources image pre e
  rw [← cleanupCodeFromTables_eq imageT image preT pre e himage hpre,
    ← hpre.nodes_eq,
    ← GrandDAGScan.blockTable_nodes_eq imageT image preT pre himage hpre] at hr
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hlen, hr.2.2.2⟩

/-- Legality, zero query count, gate count, exact length decomposition, and cleanup
subword bound for `partialCleanupWordFromTables`. -/
theorem partialCleanupWordFromTables_resources (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
    let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
    let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
    let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
    let Wclean := cleanupCodeFromTables imageT image preT pre e himage hpre
    finiteWordLegal L W' = true ∧
    QueryCount (finiteCodeCircuit L W') = 0 ∧
    GateCount (finiteCodeCircuit L W') = W'.length ∧
    W'.length =
      2 * (leafArrayTableData κ preT pre probT prob ratioT ratio
        k hB hcap b hb hpre hprob hratio).code.length +
      (treeWordFromTables (k + 1) p b hb).length +
      Wclean.length ∧
    Wclean.length ≤
      30 * (preT.nodes + (GrandDAGScan.blockTable imageT preT).nodes) + 2 * m + J := by
  dsimp only
  rw [partialCleanupWordFromTables_eq κ imageT image preT pre probT prob ratioT ratio
        k hB hcap b hb himage hpre hprob hratio,
      leafArrayTableData_code κ preT pre probT prob ratioT ratio
        k hB hcap b hb hpre hprob hratio,
      treeWordFromTables_eq (k + 1) p b hb,
      cleanupCodeFromTables_eq imageT image preT pre _ himage hpre,
      hpre.nodes_eq,
      GrandDAGScan.blockTable_nodes_eq imageT image preT pre himage hpre]
  exact RegisteredScanPartialCleanup.resources
    (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) image pre b hb hcap

/-- Explicit gate-count bound for `partialCleanupWordFromTables` in terms of
`(leafArrayTable ...).nodes`, `stageGateBound`, `preT.nodes`, and
`(GrandDAGScan.blockTable imageT preT).nodes`. -/
theorem partialCleanupWordFromTables_gate_bound (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    (partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio).length ≤
      2 * (30 * (RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap).nodes +
        slots p * (k + 1)) +
      (p + 1) * RegisteredScanDepth.stageGateBound (k + 1) p b + 2 * p +
      (30 * (preT.nodes + (GrandDAGScan.blockTable imageT preT).nodes) + 2 * m + J) := by
  let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
  let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
  rw [partialCleanupWordFromTables_eq,
    RegisteredScanSourceBank.leafArrayTable_nodes_eq κ preT pre probT prob
      ratioT ratio k hB hcap hpre hprob hratio,
    hpre.nodes_eq,
    GrandDAGScan.blockTable_nodes_eq imageT image preT pre himage hpre,
    ← (finiteCodeCircuit_counts L
      (RegisteredScanPartialCleanup.word g image pre b hb hcap)).2]
  exact RegisteredScanPartialCleanup.gate_bound g image pre b hb hcap

/-- Exact expanded emitter work for `partialCleanupPlanFromTables`. -/
theorem work_partialCleanupPlanFromTables (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio)
    (ws : List (Fin (RegisteredScanCleanupLayout.Width
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
      b hb pre.nodes (GrandDAGScan.block image pre).nodes)))
    (V : List FiniteGateCode) (j : ℕ) :
    let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
    let W := RegisteredScanPartialCleanup.word
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
      image pre b hb hcap
    work [] 0 []
      (partialCleanupPlanFromTables κ imageT image preT pre probT prob ratioT ratio
        k hB hcap b hb himage hpre hprob hratio ws V j) =
      (RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j)).length +
        6 * (W'.length + V.length) + 4 * ws.length + 13 := by
  dsimp only [partialCleanupPlanFromTables]
  let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio
  let W := RegisteredScanPartialCleanup.word
    (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
    image pre b hb hcap
  have hW : W' = W :=
    partialCleanupWordFromTables_eq κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
  have henv :
      RegisteredScanConfiguredGate.envelope W' ws V (RegisteredScanController.initial j) =
        RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j) := by
    rw [hW]
  rw [RegisteredScanInitialEmit.work_plan, henv]

/-- Explicit upper bounds on `(RegisteredScanInitialEmit.input W' ws V j).length` and
`RegisteredScanInitialEmit.budget W' ws V j` for `W' := partialCleanupWordFromTables ...`
in terms of envelope length and explicit table node counts. -/
theorem budget_partialCleanupPlanFromTables_le (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio)
    (ws : List (Fin (RegisteredScanCleanupLayout.Width
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
      b hb pre.nodes (GrandDAGScan.block image pre).nodes)))
    (V : List FiniteGateCode) (j : ℕ) :
    let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
    let W := RegisteredScanPartialCleanup.word
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
      image pre b hb hcap
    let G_bound :=
      2 * (30 * (RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap).nodes +
        slots p * (k + 1)) +
      (p + 1) * RegisteredScanDepth.stageGateBound (k + 1) p b + 2 * p +
      (30 * (preT.nodes + (GrandDAGScan.blockTable imageT preT).nodes) + 2 * m + J)
    (RegisteredScanInitialEmit.input W' ws V j).length ≤
      (RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j)).length +
        39 * (W'.length + V.length) + 24 * ws.length + 84 ∧
    RegisteredScanInitialEmit.budget W' ws V j ≤
      3 * (RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j)).length +
        45 * (G_bound + V.length) + 28 * ws.length + 98 := by
  dsimp only
  have hg := partialCleanupWordFromTables_gate_bound κ imageT image preT pre probT prob
    ratioT ratio k hB hcap b hb himage hpre hprob hratio
  set W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio
  set W := RegisteredScanPartialCleanup.word
    (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
    image pre b hb hcap
  have hW : W' = W :=
    partialCleanupWordFromTables_eq κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
  have henv :
      RegisteredScanConfiguredGate.envelope W' ws V (RegisteredScanController.initial j) =
        RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j) := by
    rw [hW]
  have hi := RegisteredScanInitialEmit.input_length_le W' ws V j
  have hw := RegisteredScanInitialEmit.work_plan W' ws V j
  rw [henv] at hi hw
  refine ⟨hi, ?_⟩
  unfold RegisteredScanInitialEmit.budget
  rw [henv]
  omega

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanFiniteSourcePlan
