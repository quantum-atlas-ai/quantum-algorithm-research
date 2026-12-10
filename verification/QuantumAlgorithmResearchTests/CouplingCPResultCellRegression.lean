import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanResultCellPreparation
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanResultCellWrite
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredResultCell
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanMeasurementContinuation
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanDispatcher
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.ClassicalTape.TapeCompilation
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Actual result-cell preparation and a conditional same-position write.
The outcome is explicitly latched at the separate write table's entry.
Neither Born outcome production nor that control handoff is proved here;
there is no deterministic Runs composition across a quantum measurement. -/
namespace Tests.CouplingCPResultCell
set_option autoImplicit false
set_option warningAsError true
open Turing
open QuantumAlgorithmResearch.CouplingCPCharacterization
open General General.RegisteredScanController

def word : List FiniteGateCode := [.cx 5 0,.tdg 5]
def wireZero : Fin 6 := ⟨0,by decide⟩
def wireFive : Fin 6 := ⟨5,by decide⟩
def seeds : List (Fin 6) := [wireFive]
def swap : List FiniteGateCode := [.h 0]
def tailTasks : List (Task 6) := [.erase [],.word [.cx 5 0],.repeat 1]
def measureZero : Bits :=
  RegisteredScanConfiguredMeasurement.response word seeds swap wireZero []
def measureFive : Bits :=
  RegisteredScanConfiguredMeasurement.response word seeds swap wireFive tailTasks
def gateH : Bits := RegisteredScanGateRecord.bits (.h 0)++
  RegisteredScanConfiguredGate.envelope word seeds swap (.running tailTasks)
def gateCX : Bits := RegisteredScanGateRecord.bits (.cx 5 0)++
  RegisteredScanConfiguredGate.envelope word seeds swap (.running tailTasks)

example : finiteWordLegal 6 word=true ∧ finiteWordLegal 6 swap=true := by decide

-- The current dispatcher includes mode 10. Preparation consumes that mode,
-- retaining the complete bare event and pending envelope after its cell.
example : RegisteredScanDispatcher.reply word seeds swap (.measure wireFive)
    (.pending wireFive tailTasks)=[true,false]++measureFive := rfl

example : RegisteredScanEventRecord.read measureFive=
    some (.measure 5,RegisteredScanConfiguredGate.envelope word seeds swap
      (.pending wireFive tailTasks)) :=
  RegisteredScanConfiguredMeasurement.response_read word seeds swap wireFive tailTasks

example : RegisteredScanGateRecord.bits (.cx 5 0)=natBits 4++natBits 5++natBits 0 := rfl

-- One raw machine precedes all payloads, including the empty payload.
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ payload : Bits, Runs M ([true,false]++payload) (false::payload)
        (C*(1+payload.length)^2) (C*(1+payload.length)^2) :=
  RegisteredScanResultCellPreparation.raw_machine

def receipt {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ)
    (payload : Bits) : Prop :=
  Runs M ([true,false]++payload) (false::payload)
    (C*(1+payload.length)^2) (C*(1+payload.length)^2)

-- Both measurement addresses, empty/nonempty task tails, H/CX and empty R
-- use the same preparation machine. Gate payloads test transport only.
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      receipt M C measureZero ∧ receipt M C measureFive ∧
      receipt M C gateH ∧ receipt M C gateCX ∧ receipt M C [] := by
  obtain ⟨q,M,C,hC,hM⟩ := RegisteredScanResultCellPreparation.raw_machine
  exact ⟨q,M,C,hC,hM measureZero,hM measureFive,hM gateH,hM gateCX,hM []⟩

-- A stale finite-local true does not determine the new reserved tape cell.
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution RegisteredScanResultCellPreparation.program
    ⟨some (.first 0),some true,
      RegisteredScanResultCellPreparation.store ([true,false]++measureFive).reverse []⟩
    ⟨none,none,RegisteredScanResultCellPreparation.store (false::measureFive).reverse []⟩
    (1000*(1+measureFive.length)^2) :=
  RegisteredScanResultCellPreparation.complete_poly measureFive (some true)

example (payload : Bits) (b : Bool) :
    (Tape.mk₁ ((false::payload).map some)).write (some b)=
      Tape.mk₁ ((b::payload).map some) :=
  RegisteredScanResultCellWrite.write_reserved payload b

-- Both directions execute the same fixed three-state table, starting at
-- their explicitly different latched labels, and halt after one write.
example : run RegisteredScanResultCellWrite.program 1
    ⟨RegisteredScanResultCellWrite.latched false,Tape.mk₁ ((false::measureFive).map some)⟩=
    some ⟨2,Tape.mk₁ ((false::measureFive).map some)⟩ :=
  (RegisteredScanResultCellWrite.run_write measureFive false).1

example : run RegisteredScanResultCellWrite.program 1
    ⟨RegisteredScanResultCellWrite.latched true,Tape.mk₁ ((false::measureFive).map some)⟩=
    some ⟨2,Tape.mk₁ ((true::measureFive).map some)⟩ :=
  (RegisteredScanResultCellWrite.run_write measureFive true).1

example (payload : Bits) (b : Bool) :
    offset RegisteredScanResultCellWrite.program
      ⟨RegisteredScanResultCellWrite.latched b,Tape.mk₁ ((false::payload).map some)⟩ 1=0 ∧
    TM0.step RegisteredScanResultCellWrite.program
      ⟨2,Tape.mk₁ ((b::payload).map some)⟩=none :=
  (RegisteredScanResultCellWrite.run_write payload b).2

-- This preserves the original clean receipt and its absolute zero head.
-- The subsequent run deliberately uses a separate table/latched entry;
-- it is not a new Runs conclusion for the old preparation machine.
example {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
    (input payload : Bits) (time space : ℕ)
    (h : Runs M input (false::payload) time space) (b : Bool) :
    ∃ t cfg,
      t≤time ∧ BitMachineAfter M (input.map some) t=some cfg ∧
      TM0.step M cfg=none ∧ headPosition M input t=0 ∧
      cfg.Tape=Tape.mk₁ ((false::payload).map some) ∧
      run RegisteredScanResultCellWrite.program 1
        ⟨RegisteredScanResultCellWrite.latched b,cfg.Tape⟩=
        some ⟨2,Tape.mk₁ ((b::payload).map some)⟩ ∧
      offset RegisteredScanResultCellWrite.program
        ⟨RegisteredScanResultCellWrite.latched b,cfg.Tape⟩ 1=0 ∧
      TM0.step RegisteredScanResultCellWrite.program
        ⟨2,Tape.mk₁ ((b::payload).map some)⟩=none :=
  RegisteredScanResultCellWrite.after_runs M input payload time space h b

-- Moving right after the old left/write trick leaves a nonblank symbol on
-- the left. A relative Tape equality alone does not establish Runs at zero.
example : ((((Tape.mk₁ ([true].map some)).move .left).write (some false)).move .right).left.nth 0 =
    some false := rfl

-- The written cell matches the existing bare continuation byte-for-byte.
-- This theorem still starts after the external outcome is available.
example (o : Fin 2) :
    (Tape.mk₁ ((false::measureFive).map some)).write (some (decide (o≠0)))=
      Tape.mk₁ ((decide (o≠0)::RegisteredScanConfiguredMeasurement.response
        word seeds swap wireFive tailTasks).map some) :=
  RegisteredScanResultCellWrite.write_reserved measureFive (decide (o≠0))

example : advance word seeds swap (.pending wireFive tailTasks) (some 0)=
    .ok (.silent,.running tailTasks) := rfl

example : advance word seeds swap (.pending wireFive tailTasks) (some 1)=
    .ok (.silent,.running (.word [.x 5]::tailTasks)) := rfl

-- The two uniform machines are on opposite sides of the unimplemented
-- measurement/latch handoff. These two Runs are deliberately not composed.
example :
    ∃ (qA : ℕ) (MA : TM0.Machine Symbol (Fin (qA+1))) (CA : ℕ)
      (qB : ℕ) (MB : TM0.Machine Symbol (Fin (qB+1))) (CB : ℕ),
      0<CA ∧ 0<CB ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (w : Fin N) (rest : List (Fin N))
        (ts : List (Task N)) (o : Fin 2),
      let tail := .erase rest::ts
      let response := RegisteredScanConfiguredMeasurement.response W ws V w tail
      let after := State.running (supply w o tail)
      let D := 1+(natBits w.val).length+
        (RegisteredScanControlBits.natList (rest.map Fin.val)).length+
        (RegisteredScanControlBits.tasks ts).length+
        (RegisteredScanConfiguredGate.configBits W ws V).length
      Runs MA (RegisteredScanDispatcher.reply W ws V (.measure w) (.pending w tail))
        (false::response) (CA*D^2) (CA*D^2) ∧
      Runs MB (decide (o≠0)::response) (RegisteredScanConfiguredGate.request W ws V after)
        (CB*D^2) (CB*D^2) ∧
      advance W ws V (.pending w tail) (some o)=.ok (.silent,after) ∧
      stateDenote W ws V after=FixedAngle.labelResetMeasured w o (denote W ws V tail) :=
  RegisteredScanConfiguredResultCell.raw_endpoints

def endpointReceipt {qA qB N : ℕ}
    (MA : TM0.Machine Symbol (Fin (qA+1))) (CA : ℕ)
    (MB : TM0.Machine Symbol (Fin (qB+1))) (CB : ℕ)
    (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode)
    (w : Fin N) (rest : List (Fin N)) (ts : List (Task N)) (o : Fin 2) : Prop :=
  let tail := .erase rest::ts
  let response := RegisteredScanConfiguredMeasurement.response W ws V w tail
  let after := State.running (supply w o tail)
  let D := 1+(natBits w.val).length+
    (RegisteredScanControlBits.natList (rest.map Fin.val)).length+
    (RegisteredScanControlBits.tasks ts).length+
    (RegisteredScanConfiguredGate.configBits W ws V).length
  Runs MA (RegisteredScanDispatcher.reply W ws V (.measure w) (.pending w tail))
    (false::response) (CA*D^2) (CA*D^2) ∧
  Runs MB (decide (o≠0)::response) (RegisteredScanConfiguredGate.request W ws V after)
    (CB*D^2) (CB*D^2) ∧
  advance W ws V (.pending w tail) (some o)=.ok (.silent,after) ∧
  stateDenote W ws V after=FixedAngle.labelResetMeasured w o (denote W ws V tail)

-- Both fixed machines precede all actual source graphs/layouts. The same
-- e supplies the measured seed wire, W and paid SWAP; the seed-list split
-- is classical data, not a supplied quantum-output or cleanup certificate.
example :
    ∃ (qA : ℕ) (MA : TM0.Machine Symbol (Fin (qA+1))) (CA : ℕ)
      (qB : ℕ) (MB : TM0.Machine Symbol (Fin (qB+1))) (CB : ℕ),
      0<CA ∧ 0<CB ∧
      ∀ {m B R J p κ : ℕ}
        (image : GrandDAGBlock (m+R) (Fin m)) (pre : GrandDAGScan.Preimage m R J)
        (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
        (k : ℕ) (hB : 0<B) (hcap : R+J=p+1) (b : ℕ) (hb : 0<b) (j : ℕ),
      let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
      let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
      let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
      let W := RegisteredScanPartialCleanup.word g image pre b hb hcap
      let ws := GrandObserved.seedWires e
      let V := GrandReturned.swapWord e
      ∀ (w : Fin L) (rest : List (Fin L)), ws=w::rest → ∀ o : Fin 2,
      advance W ws V (.running (.erase ws::[.word V,.repeat j])) none=
        .ok (.measure w,.pending w (.erase rest::[.word V,.repeat j])) ∧
      endpointReceipt MA CA MB CB W ws V w rest [.word V,.repeat j] o ∧
      finiteWordLegal L W=true := by
  obtain ⟨qA,MA,CA,qB,MB,CB,hCA,hCB,hM⟩ := RegisteredScanConfiguredResultCell.raw_endpoints
  refine ⟨qA,MA,CA,qB,MB,CB,hCA,hCB,?_⟩
  intro m B R J p κ image pre prob ratio k hB hcap b hb j
  dsimp only
  intro w rest hsplit o
  let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
  let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
  let W := RegisteredScanPartialCleanup.word g image pre b hb hcap
  let ws := GrandObserved.seedWires e
  let V := GrandReturned.swapWord e
  have hs : ws=w::rest := hsplit
  have hm : advance W ws V (.running (.erase ws::[.word V,.repeat j])) none=
      .ok (.measure w,.pending w (.erase rest::[.word V,.repeat j])) := by rw [hs]; rfl
  exact ⟨hm,hM W ws V w rest [.word V,.repeat j] o,
    (RegisteredScanPartialCleanup.resources g image pre b hb hcap).1⟩

end Tests.CouplingCPResultCell
