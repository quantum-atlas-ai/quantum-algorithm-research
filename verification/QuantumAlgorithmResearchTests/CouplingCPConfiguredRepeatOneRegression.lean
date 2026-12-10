import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredNatListCopy
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredWordCopy
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanRepeatOneBits
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredRepeatOneMachine
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Canonical configured-field executions and the actual repeat-one boundary.
These consumers do not assert malformed-input validation or execute a quantum
gate. The raw machine reads its complete canonical configuration from tape. -/
namespace Tests.CouplingCPConfiguredRepeatOne
set_option autoImplicit false
set_option warningAsError true
open Turing
open QuantumAlgorithmResearch.CouplingCPCharacterization
open General General.RegisteredScanController

namespace NC
export RegisteredScanConfiguredNatCopy (Local program store putIO readLast complete_exact)
end NC
namespace WC
export RegisteredScanConfiguredWordCopy (program complete_poly)
end WC
namespace LC
export RegisteredScanConfiguredNatListCopy (program complete_poly)
end LC
namespace CB
export RegisteredScanControlBits (natList word state)
end CB
namespace RB
export RegisteredScanRepeatOneBits (expanded)
end RB
namespace CG
export RegisteredScanConfiguredGate (configBits request)
end CG

-- Both actual canonical emits preserve the exact local tag; all other work
-- banks are explicit in store. Five is a natural value, not an end marker.
example (tail cfg tasks tag : Bits) (v : NC.Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution NC.program
      ⟨some (.read (.read .unary)),v,NC.store (natBits 5++tail) [] cfg tasks tag⟩
      ⟨none,NC.putIO (NC.readLast 5 v) none,
        NC.store tail (5:ℕ).bits ((natBits 5).reverse++cfg)
          ((natBits 5).reverse++tasks) tag⟩
      (1000*(1+(natBits 5).length+tail.length+cfg.length+tasks.length)^2) :=
  NC.complete_exact 5 tail cfg tasks tag v

-- A canonical list includes the actual nil marker; its numerical fields
-- are copied and then drained, while an arbitrary tag-bank spectator stays.
example (tail cfg tasks tag : Bits) (v : NC.Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution LC.program
      ⟨some .loop,v,NC.store (CB.natList [5,0,5]++tail) [] cfg tasks tag⟩
      ⟨none,last,NC.store tail [] ((CB.natList [5,0,5]).reverse++cfg)
        ((CB.natList [5,0,5]).reverse++tasks) tag⟩
      (4400*(1+(CB.natList [5,0,5]++tail).length+cfg.length+tasks.length)^3) :=
  LC.complete_poly [5,0,5] tail cfg tasks tag v

example (tail cfg tasks tag : Bits) (v : NC.Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution LC.program
      ⟨some .loop,v,NC.store (CB.natList []++tail) [] cfg tasks tag⟩
      ⟨none,last,NC.store tail [] ((CB.natList []).reverse++cfg)
        ((CB.natList []).reverse++tasks) tag⟩
      (4400*(1+(CB.natList []++tail).length+cfg.length+tasks.length)^3) :=
  LC.complete_poly [] tail cfg tasks tag v

-- Address five appears in unary and binary gate records, followed by a
-- genuine tag-position terminator. The word copier clears its tag stack.
example (tail cfg tasks : Bits) (v : NC.Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution WC.program
      ⟨some (.copy .tagReady (.read (.read .unary))),v,
        NC.store (CB.word [.h 5,.cx 5 0,.tdg 5]++tail) [] cfg tasks []⟩
      ⟨none,last,NC.store tail [] ((CB.word [.h 5,.cx 5 0,.tdg 5]).reverse++cfg)
        ((CB.word [.h 5,.cx 5 0,.tdg 5]).reverse++tasks) []⟩
      (20000*(1+(CB.word [.h 5,.cx 5 0,.tdg 5]++tail).length+
        cfg.length+tasks.length)^3) :=
  WC.complete_poly [.h 5,.cx 5 0,.tdg 5] tail cfg tasks v

example (tail cfg tasks : Bits) (v : NC.Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution WC.program
      ⟨some (.copy .tagReady (.read (.read .unary))),v,
        NC.store (CB.word []++tail) [] cfg tasks []⟩
      ⟨none,last,NC.store tail [] ((CB.word []).reverse++cfg)
        ((CB.word []).reverse++tasks) []⟩
      (20000*(1+(CB.word []++tail).length+cfg.length+tasks.length)^3) :=
  WC.complete_poly [] tail cfg tasks v

example : finiteWordLegal 6 [.h 5,.cx 5 0,.tdg 5]=true := by decide

-- N itself may be five; this field precedes the word grammar.
example : CG.configBits [] ([] : List (Fin 5)) [] =
    natBits 5++CB.word []++CB.natList []++CB.word [] := rfl

example : CG.configBits [.h 5,.cx 5 0] ([⟨5,by decide⟩] : List (Fin 6)) [.tdg 5] =
    natBits 6++CB.word [.h 5,.cx 5 0]++CB.natList [5]++CB.word [.tdg 5] := rfl

-- Identical initial state bytes cannot determine the two different
-- expansions. Complete configuration, and hence the request, distinguishes them.
example : CB.state (initial 1 : State 1) =
    [false,true,true,true,true,false,true,false] := rfl

example :
    CG.request [.h 0] ([] : List (Fin 1)) [] (initial 1) ≠
      CG.request [.x 0] ([] : List (Fin 1)) [] (initial 1) := by decide

example :
    CB.state (RB.expanded [.h 0] ([] : List (Fin 1)) []) ≠
      CB.state (RB.expanded [.x 0] ([] : List (Fin 1)) []) := by decide

-- Empty words and wire lists remain four real tasks after the silent step.
example : RB.expanded [] ([] : List (Fin 5)) [] =
    .running [.word [],.erase [],.word [],.repeat 0] := rfl

example : advance [] ([] : List (Fin 5)) [] (initial 1) none =
    .ok (.silent,.running [.word [],.erase [],.word [],.repeat 0]) := rfl

example : advance [.h 5,.cx 5 0] ([⟨5,by decide⟩] : List (Fin 6)) [.tdg 5]
    (RB.expanded [.h 5,.cx 5 0] [⟨5,by decide⟩] [.tdg 5]) none =
    .ok (.gate (.h 5),.running [.word [.cx 5 0],.erase [⟨5,by decide⟩],
      .word [.tdg 5],.repeat 0]) := rfl

-- Finite control and its clock coefficient precede all configurations.
-- The full raw endpoint consumes a reversed initial request and returns the
-- reversed expanded request, including its actual copied configuration.
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode),
      let D := 1+(CG.configBits W ws V).length
      Runs M (CG.request W ws V (initial 1))
        (CG.request W ws V (RB.expanded W ws V)) (C*D^3) (C*D^3) ∧
      advance W ws V (initial 1) none=.ok (.silent,RB.expanded W ws V) :=
  RegisteredScanConfiguredRepeatOneMachine.raw_repeat_one

-- This is the same actual source word, seed-wire list and paid swap word,
-- rather than three independent configurations or an execution certificate.
-- Source generation, quantum action and the remaining controller branches
-- are not consequences of this raw repeat-one transaction.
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
      let D := 1+(CG.configBits W ws V).length
      Runs M (CG.request W ws V (initial 1))
        (CG.request W ws V (RB.expanded W ws V)) (C*D^3) (C*D^3) ∧
      advance W ws V (initial 1) none=.ok (.silent,RB.expanded W ws V) ∧
      finiteWordLegal L W=true := by
  obtain ⟨q,M,C,hC,hM⟩ := RegisteredScanConfiguredRepeatOneMachine.raw_repeat_one
  refine ⟨q,M,C,hC,?_⟩
  intro m B R J p κ image pre prob ratio k hB hcap b hb
  dsimp only
  have hr := hM
    (RegisteredScanPartialCleanup.word
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) image pre b hb hcap)
    (GrandObserved.seedWires
      (RegisteredScanCleanupLayout.wires
        (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
        b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes))
    (GrandReturned.swapWord
      (RegisteredScanCleanupLayout.wires
        (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
        b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes))
  exact ⟨hr.1,hr.2,(RegisteredScanPartialCleanup.resources
    (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) image pre b hb hcap).1⟩

-- The fixed composed machine returns the first gate as a visible response.
-- Expansion and emission remain two real typed transitions, with both raw
-- stages, their intermediate request and the composition step paid.
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (g : FiniteGateCode) (gs : List FiniteGateCode)
        (ws : List (Fin N)) (V : List FiniteGateCode),
      let after : State N := .running [.word gs,.erase ws,.word V,.repeat 0]
      let D := 1+(CG.configBits (g::gs) ws V).length
      Runs M (CG.request (g::gs) ws V (initial 1))
        (RegisteredScanConfiguredGate.response (g::gs) ws V g after)
        (C*D^3) (C*D^3) ∧
      advance (g::gs) ws V (initial 1) none=
        .ok (.silent,RB.expanded (g::gs) ws V) ∧
      advance (g::gs) ws V (RB.expanded (g::gs) ws V) none=
        .ok (.gate g,after) ∧
      RegisteredScanGateRecord.read
        (RegisteredScanConfiguredGate.response (g::gs) ws V g after)=
        some (g,RegisteredScanConfiguredGate.envelope (g::gs) ws V after) :=
  RegisteredScanConfiguredRepeatOneMachine.raw_first_gate

end Tests.CouplingCPConfiguredRepeatOne
