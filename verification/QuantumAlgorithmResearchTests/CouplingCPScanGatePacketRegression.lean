import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanGatePacket
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! A real raw gate response consumes this record and retains the complete
typed next state. Requests are explicitly reversed. These consumers do not
prepare the next request from a forward response for free. -/
namespace Tests.CouplingCPScanGatePacket
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
open Turing

open QuantumAlgorithmResearch.CouplingCPCharacterization
open General General.RegisteredScanController
open scoped Classical

-- A wire/address equal to five is data, not an end-word bit substring.
example : RegisteredScanControlBits.word [.h 5] ≠ RegisteredScanControlBits.word [] := by
  decide

example : RegisteredScanControlBits.natList [5] ≠ natBits 5 := by decide

example {N : ℕ} (g : FiniteGateCode) (gs : List FiniteGateCode) (ts : List (Task N)) :
    RegisteredScanGateRecord.read (RegisteredScanControlBits.response g gs ts)=
      some (g,RegisteredScanControlBits.state (RegisteredScanControlBits.gateNext gs ts)) :=
  RegisteredScanControlBits.read_complete g gs ts

-- The first event changes after the first record is consumed. Reusing the
-- old whole packet would instead read h0 again.
example :
    RegisteredScanGateRecord.read
      ((RegisteredScanControlBits.state (.running [.word [.h 0,.x 1]] : State 0)).drop
        RegisteredScanControlBits.header.length) ≠
    RegisteredScanGateRecord.read
      ((RegisteredScanControlBits.state (RegisteredScanControlBits.gateNext [.x 1] ([] : List (Task 0)))).drop
        RegisteredScanControlBits.header.length) := by
  rw [RegisteredScanControlBits.gate_body_read]
  change _ ≠ RegisteredScanGateRecord.read
    ((RegisteredScanControlBits.state (.running [.word [.x 1]] : State 0)).drop
      RegisteredScanControlBits.header.length)
  rw [RegisteredScanControlBits.gate_body_read]
  decide

-- The same fixed raw machine works for all actual Scan source words. Its
-- gate legality comes from actual resources, not a parser-width promise.
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {m B R J p κ : ℕ}
        (image : GrandDAGBlock (m+R) (Fin m)) (pre : GrandDAGScan.Preimage m R J)
        (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
        (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1) (b : ℕ) (hb : 0 < b)
        (j : ℕ) (head : FiniteGateCode) (rest : List FiniteGateCode),
      let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
      let W := RegisteredScanPartialCleanup.word g image pre b hb hcap
      let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes
        (GrandDAGScan.block image pre).nodes
      let ws := GrandObserved.seedWires e
      let V := GrandReturned.swapWord e
      let ts : List (Task (RegisteredScanCleanupLayout.Width g b hb pre.nodes
        (GrandDAGScan.block image pre).nodes)) := [.erase ws,.word V,.repeat j]
      W=head::rest →
      let before : State (RegisteredScanCleanupLayout.Width g b hb pre.nodes
        (GrandDAGScan.block image pre).nodes) := .running (.word W::ts)
      let after := RegisteredScanControlBits.gateNext rest ts
      let bound := C*(1+(RegisteredScanGateRecord.bits head).length+
        (RegisteredScanControlBits.gateTail rest ts).length)^2
      (Runs M (RegisteredScanControlBits.state before).reverse
          (RegisteredScanControlBits.response head rest ts) bound bound ∧
        advance W ws V before none=.ok (.gate head,after) ∧
        RegisteredScanGateRecord.read (RegisteredScanControlBits.response head rest ts)=
          some (head,RegisteredScanControlBits.state after) ∧
        (RegisteredScanControlBits.state after).length <
          (RegisteredScanControlBits.state before).length) ∧
      finiteCodeLegal (RegisteredScanCleanupLayout.Width g b hb pre.nodes
        (GrandDAGScan.block image pre).nodes) head=true := by
  obtain ⟨q,M,C,hC,hM⟩ := RegisteredScanGatePacket.raw_gate_transaction
  refine ⟨q,M,C,hC,?_⟩
  intro m B R J p κ image pre prob ratio k hB hcap b hb j head rest
  dsimp only
  intro hhead
  have hl := (RegisteredScanPartialCleanup.resources
    (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) image pre b hb hcap).1
  unfold finiteWordLegal at hl
  have hgate := (List.all_eq_true.mp hl) head (by rw [hhead]; exact List.mem_cons_self)
  have he := hM (RegisteredScanPartialCleanup.word
    (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) image pre b hb hcap)
    (GrandObserved.seedWires (RegisteredScanCleanupLayout.wires
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb hcap pre.nodes
      (GrandDAGScan.block image pre).nodes))
    (GrandReturned.swapWord (RegisteredScanCleanupLayout.wires
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb hcap pre.nodes
      (GrandDAGScan.block image pre).nodes)) head rest
    [.erase (GrandObserved.seedWires (RegisteredScanCleanupLayout.wires
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb hcap pre.nodes
      (GrandDAGScan.block image pre).nodes)),
     .word (GrandReturned.swapWord (RegisteredScanCleanupLayout.wires
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb hcap pre.nodes
      (GrandDAGScan.block image pre).nodes)),.repeat j]
  simpa only [hhead] using And.intro he hgate

end Tests.CouplingCPScanGatePacket
