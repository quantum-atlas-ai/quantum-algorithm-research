import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanDispatcher
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanDriverLoopTrace
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanDriverLoopStorage
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanDriverLoopMachine
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanDriverLoop
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Until-first-event loop fixtures. Typed traces contain no supplied result
inside the loop: a measurement stops it. Returned action/finish modes stay in
the full reply. Physical quantum actions, outcome production and re-entry
after such an action are separate obligations. -/
namespace Tests.CouplingCPScanDriverLoop
set_option autoImplicit false
set_option warningAsError true
open Turing
open QuantumAlgorithmResearch.CouplingCPCharacterization
open General General.RegisteredScanController

def word : List FiniteGateCode := [.cx 5 0,.tdg 5]
def wire : Fin 6 := ⟨5,by decide⟩
def seeds : List (Fin 6) := [wire]
def swap : List FiniteGateCode := [.h 0]
def afterFirst : State 6 :=
  .running [.word [.tdg 5],.erase seeds,.word swap,.repeat 1]
def afterFeedbackZero : State 6 := .running [.erase [],.word swap,.repeat 1]
def afterH : State 6 := .running [.word [],.repeat 1]

example : Execution word seeds swap 2 (initial 2) afterFirst :=
  .step none .silent rfl (.step none (.gate (.cx 5 0)) rfl (.nil afterFirst))

-- This running input is supplied after the earlier physical pause. No
-- pending state or actual result bit is an input to the silent loop itself.
example : Execution word seeds swap 2 afterFeedbackZero afterH :=
  .step none .silent rfl (.step none (.gate (.h 0)) rfl (.nil afterH))

example : Execution word seeds swap 3
    (.running [.word [],.repeat 0]) .finished :=
  .step none .silent rfl (.step none .silent rfl (.step none .finish rfl (.nil .finished)))

example : advance word seeds swap (.pending wire [.erase [],.word swap,.repeat 1]) (some 0)=
    .ok (.silent,afterFeedbackZero) := rfl

-- The first CX response retains the entire action mode and event record.
example : RegisteredScanDispatcher.reply word seeds swap (.gate (.cx 5 0)) afterFirst=
    [true,false]++RegisteredScanGateRecord.bits (.cx 5 0)++
      RegisteredScanConfiguredGate.envelope word seeds swap afterFirst := rfl

example : RegisteredScanDispatcher.reply word seeds swap .finish .finished=
    [true,true]++natBits 6++RegisteredScanConfiguredGate.envelope word seeds swap .finished := rfl

-- An all-empty iteration has no earlier gate/measure event. Its final finish
-- call is counted: initial0 takes two calls and initial1 takes six calls.
example : Execution [] ([] : List (Fin 1)) [] 2 (initial 0) .finished :=
  .step none .silent rfl (.step none .finish rfl (.nil .finished))

example : Execution [] ([] : List (Fin 1)) [] 6 (initial 1) .finished :=
  .step none .silent rfl
    (.step none .silent rfl
      (.step none .silent rfl
        (.step none .silent rfl
          (.step none .silent rfl (.step none .finish rfl (.nil .finished))))))

example : stateBudget [] ([] : List (Fin 1)) [] (initial 0)=2 := rfl
example : stateBudget [] ([] : List (Fin 1)) [] (initial 1)=6 := rfl

open RegisteredScanDriverLoopTrace

-- The exact prefix relation records that every preceding call was silent
-- and the final call is the first external event, not just an arbitrary trace.
example : FirstEvent word seeds swap [.repeat 2] 2 (.gate (.cx 5 0)) afterFirst :=
  .silent rfl (.stop rfl (by simp))

example : FirstEvent word seeds swap [.erase [],.word swap,.repeat 1]
    2 (.gate (.h 0)) afterH := .silent rfl (.stop rfl (by simp))

example : FirstEvent word seeds swap [.word [],.repeat 0] 3 .finish .finished :=
  .silent rfl (.silent rfl (.stop rfl (by simp)))

example : FirstEvent [] ([] : List (Fin 1)) [] [.repeat 0] 2 .finish .finished :=
  RegisteredScanDriverLoopTrace.empty_prefix 0

example : FirstEvent [] ([] : List (Fin 1)) [] [.repeat 1] 6 .finish .finished :=
  RegisteredScanDriverLoopTrace.empty_prefix 1

example {N : ℕ} (n : ℕ) :
    FirstEvent [] ([] : List (Fin N)) [] [.repeat n] (4*n+2) .finish .finished :=
  RegisteredScanDriverLoopTrace.empty_prefix n

-- Existence is derived from actual advance and its decreasing proof budget.
-- No selected event, correctly-computed next state or byte bound is an input.
example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (ts : List (Task N)) :
    ∃ k event next, FirstEvent W ws V ts k event next :=
  RegisteredScanDriverLoopTrace.exists_first W ws V ts

example {N : ℕ} {W : List FiniteGateCode} {ws : List (Fin N)}
    {V : List FiniteGateCode} {ts : List (Task N)} {k : ℕ}
    {event : Event N} {next : State N} (h : FirstEvent W ws V ts k event next) :
    1≤k ∧ k ≤ stateBudget W ws V (.running ts) ∧ event≠.silent ∧
      Execution W ws V k (.running ts) next :=
  ⟨RegisteredScanDriverLoopTrace.positive h,RegisteredScanDriverLoopTrace.budget_bound h,
    RegisteredScanDriverLoopTrace.external h,RegisteredScanDriverLoopTrace.execution h⟩

-- Every intermediate accepted trace has its true encoded size charged to
-- configuration and the original counter, including reset and pending wires.
-- Gate address legality is deliberately not a premise of this size theorem.
example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (n : ℕ) {steps : ℕ} {s : State N}
    (hex : Execution W ws V steps (initial n) s) :
    1+(RegisteredScanConfiguredGate.envelope W ws V s).length ≤
      100*RegisteredScanDriverLoopStorage.budgetBits W ws V n :=
  RegisteredScanDriverLoopStorage.reachable_bound W ws V n hex

-- These are actual parent-program executions, including both real transfers
-- and mode pops. Returning a non-silent event retains its full 10/11 prefix.
example (envelope : Bits) (v : RegisteredScanDriverLoopMachine.Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution RegisteredScanDriverLoopMachine.program
      ⟨some (.modeTransfer 0),v,
        RegisteredScanDriverLoopMachine.replyOnly (false::envelope).reverse⟩
      ⟨some (.tick .probe),last,RegisteredScanDriverLoopMachine.readerOnly envelope⟩
      (100*(1+envelope.length)^2) :=
  RegisteredScanDriverLoopMachine.silent_return envelope v

example (bit : Bool) (payload : Bits) (v : RegisteredScanDriverLoopMachine.Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution RegisteredScanDriverLoopMachine.program
      ⟨some (.modeTransfer 0),v,
        RegisteredScanDriverLoopMachine.replyOnly (true::bit::payload).reverse⟩
      ⟨none,last,RegisteredScanDriverLoopMachine.replyOnly (true::bit::payload).reverse⟩
      (100*(1+payload.length)^2) :=
  RegisteredScanDriverLoopMachine.stop_return bit payload v

-- One fixed machine precedes every configuration and actual reachable
-- trace. Neither a FirstEvent proof nor a next-state/size certificate is
-- supplied to this raw endpoint; the proof derives them from the input.
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode)
        {n steps : ℕ} {ts : List (Task N)},
      Execution W ws V steps (initial n) (.running ts) →
      ∃ (k : ℕ) (event : Event N) (next : State N),
        FirstEvent W ws V ts k event next ∧ 1≤k ∧
        k ≤ stateBudget W ws V (.running ts) ∧ event≠.silent ∧
        Runs M (RegisteredScanConfiguredGate.request W ws V (.running ts))
          (RegisteredScanDispatcher.reply W ws V event next)
          (C*k*(RegisteredScanDriverLoopStorage.budgetBits W ws V n)^3)
          (C*k*(RegisteredScanDriverLoopStorage.budgetBits W ws V n)^3) :=
  RegisteredScanDriverLoop.raw_loop

def receipt {q N : ℕ} (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ)
    (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode)
    (n : ℕ) (ts : List (Task N)) : Prop :=
  ∃ (k : ℕ) (event : Event N) (next : State N),
    FirstEvent W ws V ts k event next ∧ 1≤k ∧
    k ≤ stateBudget W ws V (.running ts) ∧ event≠.silent ∧
    Runs M (RegisteredScanConfiguredGate.request W ws V (.running ts))
      (RegisteredScanDispatcher.reply W ws V event next)
      (C*k*(RegisteredScanDriverLoopStorage.budgetBits W ws V n)^3)
      (C*k*(RegisteredScanDriverLoopStorage.budgetBits W ws V n)^3)

-- The same M handles the CX5 configuration and both empty-counter cases.
-- Exact first-event counts are checked above independently of this receipt.
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      receipt M C word seeds swap 2 [.repeat 2] ∧
      receipt M C [] ([] : List (Fin 1)) [] 0 [.repeat 0] ∧
      receipt M C [] ([] : List (Fin 1)) [] 1 [.repeat 1] := by
  obtain ⟨q,M,C,hC,hM⟩ := RegisteredScanDriverLoop.raw_loop
  exact ⟨q,M,C,hC,hM word seeds swap (.nil (initial 2)),
    hM [] ([] : List (Fin 1)) [] (.nil (initial 0)),
    hM [] ([] : List (Fin 1)) [] (.nil (initial 1))⟩

-- The uniform raw machine also precedes the actual source DAG and physical
-- layout. Its W, seed wires and paid SWAP all come from that same layout;
-- legality is derived from resources rather than supplied as a certificate.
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
      receipt M C W ws V n ts ∧ finiteWordLegal L W=true := by
  obtain ⟨q,M,C,hC,hM⟩ := RegisteredScanDriverLoop.raw_loop
  refine ⟨q,M,C,hC,?_⟩
  intro m B R J p κ image pre prob ratio k hB hcap b hb
  dsimp only
  intro n steps ts hex
  let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
  let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
  let W := RegisteredScanPartialCleanup.word g image pre b hb hcap
  let ws := GrandObserved.seedWires e
  let V := GrandReturned.swapWord e
  exact ⟨hM W ws V hex,(RegisteredScanPartialCleanup.resources g image pre b hb hcap).1⟩

end Tests.CouplingCPScanDriverLoop
