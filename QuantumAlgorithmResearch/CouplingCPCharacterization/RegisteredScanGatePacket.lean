import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanControlBits
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanGatePacketMachine
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! A real raw gate transaction for the same typed controller. The request
is explicitly the reversal of its serialized current state. The response
contains the gate and the complete serialized next state, with this head
record consumed. Other control branches and cross-transaction preparation
and output consumption are not part of this theorem. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanGatePacket
set_option autoImplicit false
open Turing
open RegisteredScanController

/-- One fixed raw TM0 and a uniform quadratic bound implement the nonempty
word gate branch. No execution/output/progress certificate is supplied. -/
theorem raw_gate_transaction :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (g : FiniteGateCode) (gs : List FiniteGateCode)
        (ts : List (Task N)),
      let before : State N := .running (.word (g::gs)::ts)
      let after := RegisteredScanControlBits.gateNext gs ts
      let bound := C*(1+(RegisteredScanGateRecord.bits g).length+
        (RegisteredScanControlBits.gateTail gs ts).length)^2
      Runs M (RegisteredScanControlBits.state before).reverse
        (RegisteredScanControlBits.response g gs ts) bound bound ∧
      advance W ws V before none=.ok (.gate g,after) ∧
      RegisteredScanGateRecord.read (RegisteredScanControlBits.response g gs ts)=
        some (g,RegisteredScanControlBits.state after) ∧
      (RegisteredScanControlBits.state after).length <
        (RegisteredScanControlBits.state before).length := by
  obtain ⟨q,M,C,hC,hM⟩ := RegisteredScanGatePacketMachine.raw_machine
  refine ⟨q,M,C,hC,?_⟩
  intro N W ws V g gs ts
  dsimp only
  refine ⟨?_,RegisteredScanControlBits.advance_gate W ws V g gs ts,
    RegisteredScanControlBits.read_complete g gs ts,RegisteredScanControlBits.gate_progress g gs ts⟩
  have hr := hM g (RegisteredScanControlBits.gateTail gs ts)
  simpa only [RegisteredScanControlBits.gate_factorization,
    RegisteredScanControlBits.response_factorization,RegisteredScanControlBits.header,
    RegisteredScanGatePacketMachine.header] using hr

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanGatePacket
