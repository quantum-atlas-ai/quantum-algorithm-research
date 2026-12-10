import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredTrivial
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredInitialRepeatMachine
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanMeasurementContinuation
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanDispatcher
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! A legal scan-controller fixture distinguishes running dispatch cases.
The fixed raw dispatcher must select its actual subprogram from tape; these
typed traces do not by themselves constitute that machine. Measurement bits
remain external, and no ordinary raw composition crosses a quantum action. -/
namespace Tests.CouplingCPScanDispatcher
set_option autoImplicit false
set_option warningAsError true
open Turing
open QuantumAlgorithmResearch.CouplingCPCharacterization
open General General.RegisteredScanController

def word : List FiniteGateCode := [.cx 5 0,.tdg 5]
def wire : Fin 6 := ⟨5,by decide⟩
def seeds : List (Fin 6) := [wire]
def swap : List FiniteGateCode := [.h 0]
def pendingOne : State 6 := .pending wire [.erase [],.word swap,.repeat 1]

example : finiteWordLegal 6 word=true ∧ finiteWordLegal 6 swap=true := by decide

-- A CX has classical tag four. The empty-word marker five has a complete
-- seven-bit natural field too; address five is a separate ordinary field.
example : RegisteredScanGateRecord.bits (.cx 5 0)=natBits 4++natBits 5++natBits 0 := rfl
example : RegisteredScanControlBits.word []=natBits 5 := rfl
example : (natBits 4).length=(natBits 5).length := rfl
example : natBits 4≠natBits 5 := by decide

example : advance word seeds swap (initial 2) none=
    .ok (.silent,.running [.word word,.erase seeds,.word swap,.repeat 1]) := rfl

example : advance word seeds swap
    (.running [.word word,.erase seeds,.word swap,.repeat 1]) none=
    .ok (.gate (.cx 5 0),.running [.word [.tdg 5],.erase seeds,.word swap,.repeat 1]) := rfl

example : advance word seeds swap
    (.running [.word [.tdg 5],.erase seeds,.word swap,.repeat 1]) none=
    .ok (.gate (.tdg 5),.running [.word [],.erase seeds,.word swap,.repeat 1]) := rfl

example : advance word seeds swap
    (.running [.word [],.erase seeds,.word swap,.repeat 1]) none=
    .ok (.silent,.running [.erase seeds,.word swap,.repeat 1]) := rfl

example : advance word seeds swap
    (.running [.erase seeds,.word swap,.repeat 1]) none=
    .ok (.measure wire,pendingOne) := rfl

-- This is a real accepted-advance trace from initial2, not a Shape input.
example : Execution word seeds swap 5 (initial 2) pendingOne := by
  exact .step none .silent rfl
    (.step none (.gate (.cx 5 0)) rfl
      (.step none (.gate (.tdg 5)) rfl
        (.step none .silent rfl
          (.step none (.measure wire) rfl (.nil pendingOne)))))

-- Both current supplied outcomes are admitted; the one branch requests X5
-- while zero proceeds to the still-present empty erase task.
example : advance word seeds swap pendingOne (some 0)=
    .ok (.silent,.running [.erase [],.word swap,.repeat 1]) := rfl

example : advance word seeds swap pendingOne (some 1)=
    .ok (.silent,.running [.word [.x 5],.erase [],.word swap,.repeat 1]) := rfl

example : Execution word seeds swap 4 pendingOne (initial 1) := by
  exact .step (some 0) .silent rfl
    (.step none .silent rfl
      (.step none (.gate (.h 0)) rfl
        (.step none .silent rfl (.nil (initial 1)))))

example : Execution word seeds swap 6 pendingOne (initial 1) := by
  exact .step (some 1) .silent rfl
    (.step none (.gate (.x 5)) rfl
      (.step none .silent rfl
        (.step none .silent rfl
          (.step none (.gate (.h 0)) rfl
            (.step none .silent rfl (.nil (initial 1)))))))

-- These are the seven running classes: gate, measurement, empty word,
-- empty erase, repeat zero, finish, and reachable positive repeat.
example : advance word seeds swap (.running [.erase [],.word swap,.repeat 1]) none=
    .ok (.silent,.running [.word swap,.repeat 1]) := rfl

example : advance word seeds swap (initial 1) none=
    .ok (.silent,.running [.word word,.erase seeds,.word swap,.repeat 0]) := rfl

example : advance word seeds swap (initial 0) none=.ok (.silent,.running []) := rfl
example : advance word seeds swap (.running []) none=.ok (.finish,.finished) := rfl

-- Positive repeat is not repeat zero, and raw measurement event five is not
-- a word terminator or an instruction to obtain the next outcome for free.
example : (RegisteredScanControlBits.state (initial 1 : State 6)).take 5=
    [false,true,true,true,true] := rfl
example : (RegisteredScanControlBits.state (initial 0 : State 6)).take 5=
    [false,true,true,true,false] := rfl
example : RegisteredScanEventRecord.ofEvent (Event.measure wire)=some (.measure 5) := rfl
example : advance word seeds swap pendingOne none=.error .missingFeedback := rfl

-- Complete literal type: the single finite machine precedes all source,
-- configuration and reachable-trace parameters. Reachability is actual
-- advance execution, not a route or correctly-restored-input certificate.
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode)
        {n steps : ℕ} {ts : List (Task N)},
      Execution W ws V steps (initial n) (.running ts) →
      let pair := tickResult (tick W ws V ts)
      let D := 1+(RegisteredScanConfiguredGate.envelope W ws V (.running ts)).length
      Runs M (RegisteredScanConfiguredGate.request W ws V (.running ts))
        (RegisteredScanDispatcher.reply W ws V pair.1 pair.2) (C*D^3) (C*D^3) ∧
      advance W ws V (.running ts) none=.ok pair := RegisteredScanDispatcher.raw_step

-- A compact assertion for this concrete fixture only; it keeps the exact
-- input/output bytes, both resource bounds and actual advance in every use.
def receipt {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ)
    (ts : List (Task 6)) : Prop :=
  let pair := tickResult (tick word seeds swap ts)
  let D := 1+(RegisteredScanConfiguredGate.envelope word seeds swap (.running ts)).length
  Runs M (RegisteredScanConfiguredGate.request word seeds swap (.running ts))
    (RegisteredScanDispatcher.reply word seeds swap pair.1 pair.2) (C*D^3) (C*D^3) ∧
  advance word seeds swap (.running ts) none=.ok pair

-- All eight receipts below use the very same M, including both distinct
-- gate tags and all seven running classes. Feedback is used only in the
-- accepted typed trace to the later empty-erase state, not generated by M.
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      receipt M C [.repeat 2] ∧
      receipt M C [.word word,.erase seeds,.word swap,.repeat 1] ∧
      receipt M C [.word [.tdg 5],.erase seeds,.word swap,.repeat 1] ∧
      receipt M C [.word [],.erase seeds,.word swap,.repeat 1] ∧
      receipt M C [.erase seeds,.word swap,.repeat 1] ∧
      receipt M C [.erase [],.word swap,.repeat 1] ∧
      receipt M C [.repeat 0] ∧ receipt M C [] := by
  obtain ⟨q,M,C,hC,hM⟩ := RegisteredScanDispatcher.raw_step
  have h₁ : Execution word seeds swap 1 (initial 2)
      (.running [.word word,.erase seeds,.word swap,.repeat 1]) :=
    .step none .silent rfl (.nil _)
  have h₂ : Execution word seeds swap 2 (initial 2)
      (.running [.word [.tdg 5],.erase seeds,.word swap,.repeat 1]) :=
    .step none .silent rfl (.step none (.gate (.cx 5 0)) rfl (.nil _))
  have h₃ : Execution word seeds swap 3 (initial 2)
      (.running [.word [],.erase seeds,.word swap,.repeat 1]) :=
    .step none .silent rfl (.step none (.gate (.cx 5 0)) rfl
      (.step none (.gate (.tdg 5)) rfl (.nil _)))
  have h₄ : Execution word seeds swap 4 (initial 2)
      (.running [.erase seeds,.word swap,.repeat 1]) :=
    .step none .silent rfl (.step none (.gate (.cx 5 0)) rfl
      (.step none (.gate (.tdg 5)) rfl (.step none .silent rfl (.nil _))))
  have h₆ : Execution word seeds swap 6 (initial 2)
      (.running [.erase [],.word swap,.repeat 1]) :=
    .step none .silent rfl (.step none (.gate (.cx 5 0)) rfl
      (.step none (.gate (.tdg 5)) rfl (.step none .silent rfl
        (.step none (.measure wire) rfl (.step (some 0) .silent rfl (.nil _))))))
  have hf : Execution word seeds swap 1 (initial 0) (.running []) :=
    .step none .silent rfl (.nil _)
  exact ⟨q,M,C,hC,hM word seeds swap (.nil (initial 2)),
    hM word seeds swap h₁,hM word seeds swap h₂,hM word seeds swap h₃,
    hM word seeds swap h₄,hM word seeds swap h₆,
    hM word seeds swap (.nil (initial 0)),hM word seeds swap hf⟩

-- Mode ten remains visible in both action results. Existing old bare-action
-- resumption theorems cannot be applied by an unpaid caller drop of two bits.
example (g : FiniteGateCode) (next : State 6) :
    RegisteredScanDispatcher.reply word seeds swap (.gate g) next=
      [true,false]++RegisteredScanEventRecord.bits (.gate g)++
        RegisteredScanConfiguredGate.envelope word seeds swap next := rfl

example (next : State 6) :
    RegisteredScanDispatcher.reply word seeds swap (.measure wire) next=
      [true,false]++natBits 5++natBits 5++
        RegisteredScanConfiguredGate.envelope word seeds swap next := rfl

-- The same machine also precedes the actual source graph/layout parameters.
-- Its state is reachable under that same word/seed/swap configuration, and
-- the source word's legality is derived from the existing paid resources.
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {m B R J p κ : ℕ}
        (image : GrandDAGBlock (m+R) (Fin m)) (pre : GrandDAGScan.Preimage m R J)
        (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
        (k : ℕ) (hB : 0<B) (hcap : R+J=p+1) (b : ℕ) (hb : 0<b),
      let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
      let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
      let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
      let W := RegisteredScanPartialCleanup.word g image pre b hb hcap
      let ws := GrandObserved.seedWires e
      let V := GrandReturned.swapWord e
      ∀ {n steps : ℕ} {ts : List (Task L)},
      Execution W ws V steps (initial n) (.running ts) →
      let pair := tickResult (tick W ws V ts)
      let D := 1+(RegisteredScanConfiguredGate.envelope W ws V (.running ts)).length
      Runs M (RegisteredScanConfiguredGate.request W ws V (.running ts))
        (RegisteredScanDispatcher.reply W ws V pair.1 pair.2) (C*D^3) (C*D^3) ∧
      advance W ws V (.running ts) none=.ok pair ∧ finiteWordLegal L W=true := by
  obtain ⟨q,M,C,hC,hM⟩ := RegisteredScanDispatcher.raw_step
  refine ⟨q,M,C,hC,?_⟩
  intro m B R J p κ image pre prob ratio k hB hcap b hb
  dsimp only
  intro n steps ts hex
  let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
  let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
  let W := RegisteredScanPartialCleanup.word g image pre b hb hcap
  let ws := GrandObserved.seedWires e
  let V := GrandReturned.swapWord e
  have h := hM W ws V hex
  exact ⟨h.1,h.2,(RegisteredScanPartialCleanup.resources g image pre b hb hcap).1⟩

end Tests.CouplingCPScanDispatcher
