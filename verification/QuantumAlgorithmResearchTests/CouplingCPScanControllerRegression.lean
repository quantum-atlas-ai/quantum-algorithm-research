import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanController
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanControllerStorage
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Strict consumers of the actual scan task protocol. Both feedback values
are executed as data; no quantum output or execution certificate is supplied.
The call budget is abstract and does not identify a Python or raw-machine
clock. -/
namespace Tests.CouplingCPScanController
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open FixedWord General.RegisteredScanController
open General.GrandDAGScan General.RegisteredScanMass General.RegisteredScanCleanupLayout

private def w : Fin 2 := 1
private def body : List FiniteGateCode := [.h 0,.cx 0 1]
private def eraseWires : List (Fin 2) := [0,1]
private def swap : List FiniteGateCode := [.cx 0 1,.cx 1 0,.cx 0 1]
private def tail : List (Task 2) := [.erase [0],.word swap,.repeat 0]

example : supply w 0 tail=tail := rfl
example : supply w 1 tail=.word [.x 1] :: tail := rfl
example : advance body eraseWires swap (.pending w tail) (some 0)=
    .ok (.silent,.running tail) := rfl
example : advance body eraseWires swap (.pending w tail) (some 1)=
    .ok (.silent,.running (.word [.x 1] :: tail)) := rfl
example : advance body eraseWires swap (.pending w tail) none=
    .error .missingFeedback := rfl
example : advance body eraseWires swap (.running tail) (some 0)=
    .error .unsolicitedFeedback := rfl
example : advance body eraseWires swap (.finished : State 2) none=
    .error .alreadyFinished := rfl
example : advance body eraseWires swap (.finished : State 2) (some 1)=
    .error .alreadyFinished := rfl

example : tick body eraseWires swap [.repeat 1]=
    .silent [.word body,.erase eraseWires,.word swap,.repeat 0] := rfl
example : tick body eraseWires swap [.erase [w]]=
    .measure w [.erase []] := rfl

-- Empty words, empty wire lists and zero repetitions still have protocol cost.
example : tick ([] : List FiniteGateCode) ([] : List (Fin 0)) [] [.repeat 0]=
    .silent [] := rfl
example : advance ([] : List FiniteGateCode) ([] : List (Fin 0)) [] (.running []) none=
    .ok (.finish,.finished) := rfl

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (tasks : List (Task N)) :
    tickDenote W ws V (tick W ws V tasks)=denote W ws V tasks :=
  tick_correct W ws V tasks

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (wire : Fin N) (o : Fin 2) (tasks : List (Task N)) :
    denote W ws V (supply wire o tasks)=
      FixedAngle.labelResetMeasured wire o (denote W ws V tasks) :=
  supply_correct W ws V wire o tasks

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) {calls : ℕ} {last : State N}
    (h : Execution W ws V calls (initial j) last) :
    calls ≤ j*(W.length+V.length+4*ws.length+4)+2 :=
  initial_execution_budget W ws V j h

-- Complete stored values are bounded, without assuming pointer sharing.
example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) {calls : ℕ} {last : State N}
    (h : Execution W ws V calls (initial j) last) :
    (RegisteredScanControllerStorage.stateTasks last).length ≤ 4 ∧
      RegisteredScanControllerStorage.statePayload last ≤ W.length+V.length+ws.length ∧
      (RegisteredScanControllerStorage.stateCounters last).length ≤ 1 ∧
      ∀ r ∈ RegisteredScanControllerStorage.stateCounters last, r ≤ j :=
  RegisteredScanControllerStorage.initial_execution_storage W ws V j h

-- Four task cells are reachable even with empty words and no measured wires.
example : (RegisteredScanControllerStorage.stateTasks
    (tickResult (tick ([] : List FiniteGateCode) ([] : List (Fin 0)) []
      [.repeat 1])).2).length = 4 := rfl

-- This is the original actual count producer, scan, preimage copy and rank
-- cleanup word, followed by every measured seed reset and the paid SWAP.
-- No semantic output premise appears in the consumer.
example {m B R J p κ : ℕ}
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1) (b : ℕ) (hb : 0 < b) (j : ℕ) :
    let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
    stateDenote (RegisteredScanPartialCleanup.word g image pre b hb hcap)
      (GrandObserved.seedWires (wires g b hb hcap pre.nodes (block image pre).nodes))
      (GrandReturned.swapWord (wires g b hb hcap pre.nodes (block image pre).nodes))
      (initial j)=RegisteredScanReturned.repeatedProgram g image pre b hb hcap j := by
  dsimp only
  exact initial_actual _ image pre b hb hcap j

example {m B R J p κ : ℕ}
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1) (b : ℕ) (hb : 0 < b) (j calls : ℕ) :
    let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
    let W := RegisteredScanPartialCleanup.word g image pre b hb hcap
    let ws := GrandObserved.seedWires (wires g b hb hcap pre.nodes (block image pre).nodes)
    let V := GrandReturned.swapWord (wires g b hb hcap pre.nodes (block image pre).nodes)
    ∀ last, Execution W ws V calls (initial j) last →
      calls ≤ j*(W.length+V.length+4*ws.length+4)+2 ∧
      (RegisteredScanControllerStorage.stateTasks last).length ≤ 4 ∧
      RegisteredScanControllerStorage.statePayload last ≤ W.length+V.length+ws.length := by
  dsimp only
  intro last h
  have hs := RegisteredScanControllerStorage.initial_execution_storage _ _ _ j h
  exact ⟨initial_execution_budget _ _ _ j h, hs.1, hs.2.1⟩

end Tests.CouplingCPScanController
