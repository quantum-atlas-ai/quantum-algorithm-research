import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredGate
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredNatPred
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredFields
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredInitialRepeatMachine
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! The actual initial-repeat boundary for an arbitrary positive counter.
Only the singleton initial task list is consumed: no task-tail scanner or
repeat-zero execution is postulated by these consumers. -/
namespace Tests.CouplingCPConfiguredInitialRepeat
set_option autoImplicit false
set_option warningAsError true
open Turing
open QuantumAlgorithmResearch.CouplingCPCharacterization
open General General.RegisteredScanController

namespace NP
export RegisteredScanConfiguredNatPred (Local program store complete_poly)
end NP
namespace CF
export RegisteredScanConfiguredFields (Local program taskPrefix complete_poly)
end CF

-- The unchanged controller decrements the actual initial repeat task.
example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) :
    advance W ws V (initial (j+1)) none =
      .ok (.silent,.running [.word W,.erase ws,.word V,.repeat j]) := rfl

-- Four literal state/task bits, a canonical counter field, then the actual
-- nil task-list bit precede configuration. No arbitrary task tail occurs.
example {N : ℕ} (j : ℕ) :
    RegisteredScanControlBits.state (initial (j+1) : State N) =
      [false,true,true,true]++natBits (j+1)++[false] := rfl

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) :
    RegisteredScanControlBits.state
      (.running [.word W,.erase ws,.word V,.repeat j] : State N) =
      [false,true,false]++RegisteredScanControlBits.word W++[true,true,false]++
        RegisteredScanControlBits.natList (ws.map Fin.val)++[true,false]++
        RegisteredScanControlBits.word V++[true,true,true]++natBits j++[false] := by
  simp [RegisteredScanControlBits.state,RegisteredScanControlBits.tasks,
    RegisteredScanControlBits.task,List.append_assoc]

-- These positive-counter cases cross both zero and binary-width boundaries.
example : advance [] ([] : List (Fin 5)) [] (initial 1) none =
    .ok (.silent,.running [.word [],.erase [],.word [],.repeat 0]) := rfl

example : advance [] ([] : List (Fin 5)) [] (initial 4) none =
    .ok (.silent,.running [.word [],.erase [],.word [],.repeat 3]) := rfl

example : advance [] ([] : List (Fin 5)) [] (initial 8) none =
    .ok (.silent,.running [.word [],.erase [],.word [],.repeat 7]) := rfl

-- Canonical zero has one bit; 4→3 and 8→7 shrink the natural field rather
-- than retaining a fixed-width leading zero. The raw predecessor must meet
-- these actual encodings, not just preserve the decoded numerical value.
example : natBits 0=[false] := rfl
example : natBits 3=[true,true,false,true,true] := rfl
example : natBits 7=[true,true,true,false,true,true,true] := rfl
example : (natBits 3).length < (natBits 4).length := by decide
example : (natBits 7).length < (natBits 8).length := by decide

-- A legal five-valued address/list member remains data, with a CX second
-- operand and a TDG task; the counter is an independent canonical field.
example : finiteWordLegal 6 [.h 5,.cx 5 0,.tdg 5]=true := by decide

example : advance [.h 5,.cx 5 0] ([⟨5,by decide⟩] : List (Fin 6)) [.tdg 5]
    (initial 8) none =
    .ok (.silent,.running [.word [.h 5,.cx 5 0],.erase [⟨5,by decide⟩],
      .word [.tdg 5],.repeat 7]) := rfl

example : RegisteredScanConfiguredGate.configBits [] ([] : List (Fin 5)) [] =
    natBits 5++RegisteredScanControlBits.word []++
      RegisteredScanControlBits.natList []++RegisteredScanControlBits.word [] := rfl

-- H and X share all initial-state bits, but their actual configurations
-- and their first expanded word tasks differ.
example :
    RegisteredScanConfiguredGate.configBits [.h 0] ([] : List (Fin 1)) [] ≠
      RegisteredScanConfiguredGate.configBits [.x 0] ([] : List (Fin 1)) [] := by decide

example (j : ℕ) :
    RegisteredScanControlBits.state
      (.running [.word [.h 0],.erase [],.word [],.repeat j] : State 1) ≠
    RegisteredScanControlBits.state
      (.running [.word [.x 0],.erase [],.word [],.repeat j] : State 1) := by
  intro h
  have hprefix := congrArg (fun xs : Bits => xs.take 4) h
  change ([false,true,false,false] : Bits) =
    [false,true,false,true] at hprefix
  cases hprefix

-- The runtime predecessor reads the actual positive field. Its complete
-- canonical output is appended to an arbitrary old output, and its three
-- spectator banks remain unchanged. No numerical predecessor certificate
-- or fixed-width output is supplied by the caller.
example (j : ℕ) (tail cfg tasks tag oldout : Bits) (v : NP.Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution NP.program
      ⟨some (.read .unary),v,NP.store (natBits (j+1)++tail) [] [] [] cfg tasks tag oldout⟩
      ⟨none,last,NP.store tail [] [] [] cfg tasks tag ((natBits j).reverse++oldout)⟩
      (100000*(1+(natBits (j+1)).length+tail.length+oldout.length)^2) :=
  NP.complete_poly j tail cfg tasks tag oldout v

example (tail cfg tasks tag oldout : Bits) (v : NP.Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution NP.program
      ⟨some (.read .unary),v,NP.store (natBits 1++tail) [] [] [] cfg tasks tag oldout⟩
      ⟨none,last,NP.store tail [] [] [] cfg tasks tag ((natBits 0).reverse++oldout)⟩
      (100000*(1+(natBits 1).length+tail.length+oldout.length)^2) :=
  NP.complete_poly 0 tail cfg tasks tag oldout v

example (tail cfg tasks tag oldout : Bits) (v : NP.Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution NP.program
      ⟨some (.read .unary),v,NP.store (natBits 4++tail) [] [] [] cfg tasks tag oldout⟩
      ⟨none,last,NP.store tail [] [] [] cfg tasks tag ((natBits 3).reverse++oldout)⟩
      (100000*(1+(natBits 4).length+tail.length+oldout.length)^2) :=
  NP.complete_poly 3 tail cfg tasks tag oldout v

example (tail cfg tasks tag oldout : Bits) (v : NP.Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution NP.program
      ⟨some (.read .unary),v,NP.store (natBits 8++tail) [] [] [] cfg tasks tag oldout⟩
      ⟨none,last,NP.store tail [] [] [] cfg tasks tag ((natBits 7).reverse++oldout)⟩
      (100000*(1+(natBits 8).length+tail.length+oldout.length)^2) :=
  NP.complete_poly 7 tail cfg tasks tag oldout v

-- This is the actual field scanner's full state: the configuration and
-- three-task prefix are both reverse accumulators; output and work are zero.
example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (v : CF.Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution CF.program
      ⟨some (.readN (.read .unary)),v,RegisteredScanConfiguredNatCopy.store
        (RegisteredScanConfiguredGate.configBits W ws V) [] [] [] []⟩
      ⟨none,last,RegisteredScanConfiguredNatCopy.store [] []
        (RegisteredScanConfiguredGate.configBits W ws V).reverse
        (CF.taskPrefix W ws V).reverse []⟩
      (100000000*(1+(RegisteredScanConfiguredGate.configBits W ws V).length)^3) :=
  CF.complete_poly N W ws V v

-- The machine and coefficient are fixed before every actual configuration
-- and runtime counter. Only the singleton initial task list is specified.
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (j : ℕ),
      let D := 1+(RegisteredScanConfiguredGate.configBits W ws V).length+
        (natBits (j+1)).length
      Runs M (RegisteredScanConfiguredGate.request W ws V (initial (j+1)))
        (RegisteredScanConfiguredGate.request W ws V
          (RegisteredScanConfiguredInitialRepeatBits.expanded W ws V j))
        (C*D^3) (C*D^3) ∧
      advance W ws V (initial (j+1)) none=
        .ok (.silent,RegisteredScanConfiguredInitialRepeatBits.expanded W ws V j) :=
  RegisteredScanConfiguredInitialRepeatMachine.raw_initial_repeat

-- Nonempty W adds one paid packet transaction. Its gate stays visible for
-- the caller: silent expansion and gate emission are two separate advances.
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (g : FiniteGateCode) (gs : List FiniteGateCode)
        (ws : List (Fin N)) (V : List FiniteGateCode) (j : ℕ),
      let after : State N := .running [.word gs,.erase ws,.word V,.repeat j]
      let D := 1+(RegisteredScanConfiguredGate.configBits (g::gs) ws V).length+
        (natBits (j+1)).length
      Runs M (RegisteredScanConfiguredGate.request (g::gs) ws V (initial (j+1)))
        (RegisteredScanConfiguredGate.response (g::gs) ws V g after)
        (C*D^3) (C*D^3) ∧
      advance (g::gs) ws V (initial (j+1)) none=
        .ok (.silent,RegisteredScanConfiguredInitialRepeatBits.expanded (g::gs) ws V j) ∧
      advance (g::gs) ws V (RegisteredScanConfiguredInitialRepeatBits.expanded (g::gs) ws V j) none=
        .ok (.gate g,after) ∧
      RegisteredScanGateRecord.read
        (RegisteredScanConfiguredGate.response (g::gs) ws V g after)=
        some (g,RegisteredScanConfiguredGate.envelope (g::gs) ws V after) :=
  RegisteredScanConfiguredInitialRepeatMachine.raw_initial_first_gate

-- The original source's word, seed erasures and swap share one real layout.
-- Its word legality is derived; no quantum-output certificate is an input.
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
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
      let D := 1+(RegisteredScanConfiguredGate.configBits W ws V).length+(natBits (j+1)).length
      Runs M (RegisteredScanConfiguredGate.request W ws V (initial (j+1)))
        (RegisteredScanConfiguredGate.request W ws V
          (RegisteredScanConfiguredInitialRepeatBits.expanded W ws V j))
        (C*D^3) (C*D^3) ∧
      advance W ws V (initial (j+1)) none=
        .ok (.silent,RegisteredScanConfiguredInitialRepeatBits.expanded W ws V j) ∧
      finiteWordLegal L W=true := by
  obtain ⟨q,M,C,hC,hM⟩ := RegisteredScanConfiguredInitialRepeatMachine.raw_initial_repeat
  refine ⟨q,M,C,hC,?_⟩
  intro m B R J p κ image pre prob ratio k hB hcap b hb j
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
        b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes)) j
  exact ⟨hr.1,hr.2,(RegisteredScanPartialCleanup.resources
    (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) image pre b hb hcap).1⟩

-- Actual accepted protocol executions, rather than a caller-supplied Shape
-- certificate, force a repeat-headed reachable state to have no task tail.
example {N n steps r : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) {tail : List (Task N)}
    (h : Execution W ws V steps (initial n) (.running (.repeat r::tail))) :
    tail=[] ∧ r≤n :=
  RegisteredScanConfiguredInitialRepeatMachine.reachable_repeat_tail W ws V h

-- One fixed raw machine covers every such reachable positive-repeat branch.
-- The trace is typed protocol reachability; no physical feedback generation,
-- arbitrary task-tail scanner or complete quantum driver is inferred here.
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (n steps j : ℕ) (tail : List (Task N)),
      Execution W ws V steps (initial n) (.running (.repeat (j+1)::tail)) →
      let D := 1+(RegisteredScanConfiguredGate.configBits W ws V).length+
        (natBits (j+1)).length
      Runs M (RegisteredScanConfiguredGate.request W ws V (.running (.repeat (j+1)::tail)))
        (RegisteredScanConfiguredGate.request W ws V
          (RegisteredScanConfiguredInitialRepeatBits.expanded W ws V j)) (C*D^3) (C*D^3) ∧
      advance W ws V (.running (.repeat (j+1)::tail)) none=
        .ok (.silent,RegisteredScanConfiguredInitialRepeatBits.expanded W ws V j) :=
  RegisteredScanConfiguredInitialRepeatMachine.raw_reachable_positive_repeat

end Tests.CouplingCPConfiguredInitialRepeat
