import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanGateExchange
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Paid resumption and adjacent actual source gates. A previous event was
delivered at an external boundary; the composed machine emits the next one.
These classical raw transactions do not apply either quantum gate. -/
namespace Tests.CouplingCPScanGateExchange
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
open Turing
open QuantumAlgorithmResearch.CouplingCPCharacterization
open General General.RegisteredScanController
open scoped Classical

-- A real machine prepares the reversed next request from a forward response.
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (g : FiniteGateCode) (gs : List FiniteGateCode) (ts : List (Task N)),
      Runs M (RegisteredScanControlBits.response g gs ts)
        (RegisteredScanControlBits.state (RegisteredScanControlBits.gateNext gs ts)).reverse
        (C*(1+(RegisteredScanGateRecord.bits g).length+
          (RegisteredScanControlBits.state (RegisteredScanControlBits.gateNext gs ts)).length)^2)
        (C*(1+(RegisteredScanGateRecord.bits g).length+
          (RegisteredScanControlBits.state (RegisteredScanControlBits.gateNext gs ts)).length)^2) := by
  obtain ⟨q,M,C,hC,hM⟩ := RegisteredScanGateResponseMachine.raw_machine
  refine ⟨q,M,C,hC,?_⟩
  intro N g gs ts
  exact hM g (RegisteredScanControlBits.state (RegisteredScanControlBits.gateNext gs ts))

-- Even when old/current/later gate values coincide, one record is consumed.
example : RegisteredScanControlBits.response (.h 0) [.h 0,.h 0] ([] : List (Task 1)) ≠
    RegisteredScanControlBits.response (.h 0) [.h 0] ([] : List (Task 1)) := by
  intro he
  have hl := congrArg List.length he
  have hp := RegisteredScanControlBits.gate_progress (.h 0) [.h 0] ([] : List (Task 1))
  simp only [RegisteredScanControlBits.response,List.length_append] at hl
  simp only [RegisteredScanControlBits.gateNext] at hl hp
  omega

-- The same fixed composed machine consumes one actual source response and
-- emits its next actual gate, preserving every later erase/SWAP/repeat task.
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {m B R J p κ : ℕ}
        (image : GrandDAGBlock (m+R) (Fin m)) (pre : GrandDAGScan.Preimage m R J)
        (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
        (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1) (b : ℕ) (hb : 0 < b)
        (j : ℕ) (previous head : FiniteGateCode) (rest : List FiniteGateCode),
      let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
      let W := RegisteredScanPartialCleanup.word g image pre b hb hcap
      let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
      let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
      let ws := GrandObserved.seedWires e
      let V := GrandReturned.swapWord e
      let ts : List (Task L) := [.erase ws,.word V,.repeat j]
      W=previous::head::rest →
      let before : State L := .running (.word (head::rest)::ts)
      let after := RegisteredScanControlBits.gateNext rest ts
      let D := 1+(RegisteredScanGateRecord.bits previous).length+
        (RegisteredScanControlBits.state before).length
      (Runs M (RegisteredScanControlBits.response previous (head::rest) ts)
          (RegisteredScanControlBits.response head rest ts) (C*D^2) (C*D^2) ∧
        advance W ws V before none=.ok (.gate head,after) ∧
        RegisteredScanGateRecord.read (RegisteredScanControlBits.response head rest ts)=
          some (head,RegisteredScanControlBits.state after) ∧
        (RegisteredScanControlBits.state after).length <
          (RegisteredScanControlBits.state before).length) ∧
        finiteCodeLegal L previous=true ∧ finiteCodeLegal L head=true := by
  obtain ⟨q,M,C,hC,hM⟩ := RegisteredScanGateExchange.raw_gate_exchange
  refine ⟨q,M,C,hC,?_⟩
  intro m B R J p κ image pre prob ratio k hB hcap b hb j previous head rest
  dsimp only
  intro hword
  have hl := (RegisteredScanPartialCleanup.resources
    (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) image pre b hb hcap).1
  unfold finiteWordLegal at hl
  have hp := (List.all_eq_true.mp hl) previous (by rw [hword]; simp)
  have hg := (List.all_eq_true.mp hl) head (by rw [hword]; simp)
  have he := hM (RegisteredScanPartialCleanup.word
    (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) image pre b hb hcap)
    (GrandObserved.seedWires (RegisteredScanCleanupLayout.wires
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb hcap pre.nodes
      (GrandDAGScan.block image pre).nodes))
    (GrandReturned.swapWord (RegisteredScanCleanupLayout.wires
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb hcap pre.nodes
      (GrandDAGScan.block image pre).nodes)) previous head rest
    [.erase (GrandObserved.seedWires (RegisteredScanCleanupLayout.wires
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb hcap pre.nodes
      (GrandDAGScan.block image pre).nodes)),
     .word (GrandReturned.swapWord (RegisteredScanCleanupLayout.wires
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb hcap pre.nodes
      (GrandDAGScan.block image pre).nodes)),.repeat j]
  exact ⟨he,hp,hg⟩

end Tests.CouplingCPScanGateExchange
