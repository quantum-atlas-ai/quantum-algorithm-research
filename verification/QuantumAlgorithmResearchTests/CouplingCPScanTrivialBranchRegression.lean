import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredGate
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanEventRecord
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredTrivial
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Canonical empty-task and finish boundaries of the actual scan controller.
The forward DriverReply mode is classical data. Pure encoding or parsing does
not implement a paid caller dispatcher, and old heterogeneous branch outputs
are not silently changed into this reply format. -/
namespace Tests.CouplingCPScanTrivialBranch
set_option autoImplicit false
set_option warningAsError true
open Turing
open QuantumAlgorithmResearch.CouplingCPCharacterization
open General General.RegisteredScanController

example {N : ℕ} (ts : List (Task N)) :
    RegisteredScanControlBits.state (.running (.word []::ts)) =
      [false,true,false]++natBits 5++RegisteredScanControlBits.tasks ts := by
  simp [RegisteredScanControlBits.state,RegisteredScanControlBits.tasks,
    RegisteredScanControlBits.task,RegisteredScanControlBits.word]

example {N : ℕ} (ts : List (Task N)) :
    RegisteredScanControlBits.state (.running (.erase []::ts)) =
      [false,true,true,false,false]++RegisteredScanControlBits.tasks ts := rfl

example {N : ℕ} (ts : List (Task N)) :
    RegisteredScanControlBits.state (.running (.repeat 0::ts)) =
      [false,true,true,true,false]++RegisteredScanControlBits.tasks ts := rfl

example {N : ℕ} :
    RegisteredScanControlBits.state (.running [] : State N)=[false,false] := rfl

-- An empty word consumes its whole seven-bit natural-five terminator,
-- after the three state/task header bits. These four prefixes differ.
example : ([false,true,false]++natBits 5).length=10 := rfl
example : ([false,true,true,false,false] : Bits).length=5 := rfl
example : ([false,true,true,true,false] : Bits).length=5 := rfl
example : ([false,false] : Bits).length=2 := rfl

example {N : ℕ} :
    (RegisteredScanControlBits.state (initial 1 : State N)).take 5 =
      [false,true,true,true,true] := rfl

example {N : ℕ} (ts : List (Task N)) :
    (RegisteredScanControlBits.state (.running (.repeat 0::ts))).take 5 =
      [false,true,true,true,false] := rfl

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (ts : List (Task N)) :
    advance W ws V (.running (.word []::ts)) none=.ok (.silent,.running ts) := rfl

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (ts : List (Task N)) :
    advance W ws V (.running (.erase []::ts)) none=.ok (.silent,.running ts) := rfl

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (ts : List (Task N)) :
    advance W ws V (.running (.repeat 0::ts)) none=.ok (.silent,.running ts) := rfl

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) :
    advance W ws V (.running []) none=.ok (.finish,.finished) := rfl

example {N : ℕ} : RegisteredScanEventRecord.ofEvent (Event.silent : Event N)=none := rfl
example {N : ℕ} : RegisteredScanEventRecord.ofEvent (Event.finish : Event N)=some .finish := rfl
example : RegisteredScanEventRecord.bits .finish=natBits 6 := rfl

-- Removing an empty head preserves the complete later CX/TDG word and
-- repeat task. Address five in those suffixes is not a branch terminator.
example : advance [.h 5] ([⟨5,by decide⟩] : List (Fin 6)) [.tdg 5]
    (.running [.word [],.erase [],.word [.cx 5 0,.tdg 5],.repeat 3]) none=
      .ok (.silent,.running [.erase [],.word [.cx 5 0,.tdg 5],.repeat 3]) := rfl

example : advance [.h 5] ([⟨5,by decide⟩] : List (Fin 6)) [.tdg 5]
    (.running [.erase [],.word [.cx 5 0,.tdg 5],.repeat 3]) none=
      .ok (.silent,.running [.word [.cx 5 0,.tdg 5],.repeat 3]) := rfl

-- Finishing is a separate advance after the silent removal of repeat zero.
example : advance [] ([] : List (Fin 5)) [] (initial 0) none=
    .ok (.silent,.running []) := rfl

example : advance [] ([] : List (Fin 5)) [] (.running []) none=
    .ok (.finish,.finished) := rfl

namespace TM
export RegisteredScanTrivialMachine
  (Kind prefixBits replyBits program store complete_poly raw_machine)
end TM
namespace CT
export RegisteredScanConfiguredTrivial
  (before after event suffix response raw_configured_trivial)
end CT

example : TM.prefixBits .emptyWord=[false,true,false]++natBits 5 := rfl
example : TM.prefixBits .emptyErase=[false,true,true,false,false] := rfl
example : TM.prefixBits .zeroRepeat=[false,true,true,true,false] := rfl
example : TM.prefixBits .finish=[false,false] := rfl

example (tail : Bits) : TM.replyBits .emptyWord tail=false::false::tail := rfl
example (tail : Bits) : TM.replyBits .emptyErase tail=false::false::tail := rfl
example (tail : Bits) : TM.replyBits .zeroRepeat tail=false::false::tail := rfl
example (tail : Bits) : TM.replyBits .finish tail=
    [true,true]++natBits 6++[true,true]++tail := rfl

example : TM.replyBits .zeroRepeat [] ≠ TM.replyBits .finish [] := by decide

-- Kind is quantified after the fixed program, not stored in its Local.
-- The complete execution accepts either initially saved Option Bool and
-- clears that Local and the reader, retaining only the actual output bank.
example (kind : TM.Kind) (tail : Bits) (v : Option Bool) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution TM.program
      ⟨some .start,v,TM.store (TM.prefixBits kind++tail) []⟩
      ⟨none,none,TM.store [] (TM.replyBits kind tail).reverse⟩
      (10000*(1+tail.length)^2) := TM.complete_poly kind tail v

example (tail : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution TM.program
      ⟨some .start,some true,TM.store (TM.prefixBits .finish++tail) []⟩
      ⟨none,none,TM.store [] (TM.replyBits .finish tail).reverse⟩
      (10000*(1+tail.length)^2) := TM.complete_poly .finish tail (some true)

example (tail : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution TM.program
      ⟨some .start,some false,TM.store (TM.prefixBits .emptyWord++tail) []⟩
      ⟨none,none,TM.store [] (TM.replyBits .emptyWord tail).reverse⟩
      (10000*(1+tail.length)^2) := TM.complete_poly .emptyWord tail (some false)

example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ (kind : TM.Kind) (tail : Bits),
      Runs M (TM.prefixBits kind++tail).reverse (TM.replyBits kind tail)
        (C*(1+tail.length)^2) (C*(1+tail.length)^2) := TM.raw_machine

-- Finishing has no arbitrary task suffix: auxiliary ts is ignored, but the
-- whole actual configuration still appears after the finished-state bytes.
example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (ts : List (Task N)) :
    CT.suffix W ws V .finish ts=RegisteredScanConfiguredGate.configBits W ws V := rfl

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (ts : List (Task N)) :
    CT.response W ws V .finish ts=[true,true]++natBits 6++
      RegisteredScanConfiguredGate.envelope W ws V .finished := rfl

example : CT.response [.h 5] ([⟨5,by decide⟩] : List (Fin 6)) [.tdg 5]
    .emptyWord [.word [.cx 5 0,.tdg 5],.repeat 3] =
      false::RegisteredScanConfiguredGate.envelope [.h 5]
        ([⟨5,by decide⟩] : List (Fin 6)) [.tdg 5]
        (.running [.word [.cx 5 0,.tdg 5],.repeat 3]) := rfl

example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (kind : TM.Kind) (ts : List (Task N)),
      let D := 1+(CT.suffix W ws V kind ts).length
      Runs M (RegisteredScanConfiguredGate.request W ws V (CT.before kind ts))
        (CT.response W ws V kind ts) (C*D^2) (C*D^2) ∧
      advance W ws V (CT.before kind ts) none=.ok (CT.event kind,CT.after kind ts) ∧
      stateDenote W ws V (CT.after kind ts)=stateDenote W ws V (CT.before kind ts) :=
  CT.raw_configured_trivial

-- One fixed raw machine consumes the four canonical branches for the same
-- actual source word, seed layout and paid swap. Source generation and a
-- global reply parser/dispatcher are not supplied as certificates or claims.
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
      ∀ (kind : TM.Kind) (ts : List (Task L)),
      let D := 1+(CT.suffix W ws V kind ts).length
      Runs M (RegisteredScanConfiguredGate.request W ws V (CT.before kind ts))
        (CT.response W ws V kind ts) (C*D^2) (C*D^2) ∧
      advance W ws V (CT.before kind ts) none=.ok (CT.event kind,CT.after kind ts) ∧
      stateDenote W ws V (CT.after kind ts)=stateDenote W ws V (CT.before kind ts) ∧
      finiteWordLegal L W=true := by
  obtain ⟨q,M,C,hC,hM⟩ := CT.raw_configured_trivial
  refine ⟨q,M,C,hC,?_⟩
  intro m B R J p κ image pre prob ratio k hB hcap b hb
  dsimp only
  intro kind ts
  let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
  let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
  let W := RegisteredScanPartialCleanup.word g image pre b hb hcap
  let ws := GrandObserved.seedWires e
  let V := GrandReturned.swapWord e
  have hr := hM W ws V kind ts
  exact ⟨hr.1,hr.2.1,hr.2.2,(RegisteredScanPartialCleanup.resources g image pre b hb hcap).1⟩

-- The paid resume consumes a canonical silent mode cell and physically
-- prepares the reversed next request. It does not parse arbitrary modes.
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ envelope : Bits, Runs M (false::envelope) envelope.reverse
        (C*(1+envelope.length)^2) (C*(1+envelope.length)^2) :=
  RegisteredScanTrivialMachine.raw_silent_resume

-- Finish responses have an actual one as their leading cell, so they are
-- outside that silent-input contract, even if their payload contains wire5.
example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (ts : List (Task N)) (envelope : Bits) :
    CT.response W ws V .finish ts ≠ false::envelope := by
  intro h
  have hh := congrArg (fun bs : Bits => bs.head?) h
  change (some true : Option Bool)=some false at hh
  cases hh

-- The composed fixed machine covers all three silent kinds under every
-- configuration. The excluded finish premise is a canonical-domain bound,
-- not an initial Local kind oracle or a full reply-mode rejection theorem.
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (kind : TM.Kind) (ts : List (Task N)),
      kind≠.finish →
      let D := 1+(CT.suffix W ws V kind ts).length
      Runs M (RegisteredScanConfiguredGate.request W ws V (CT.before kind ts))
        (RegisteredScanConfiguredGate.request W ws V (CT.after kind ts)) (C*D^2) (C*D^2) ∧
      advance W ws V (CT.before kind ts) none=.ok (.silent,CT.after kind ts) ∧
      stateDenote W ws V (CT.after kind ts)=stateDenote W ws V (CT.before kind ts) :=
  RegisteredScanConfiguredTrivial.raw_silent_continuation

end Tests.CouplingCPScanTrivialBranch
