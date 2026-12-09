import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanControlBits
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanGatePacketMachine
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanGateResponseMachine
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Complete static configuration is carried as
an opaque suffix, and its entire encoded length is paid by both real machines.
Neither machine parses, generates, checks or uses W/ws/V from this suffix.
In particular, repeat expansion and a complete configured controller remain
unimplemented. Calling these theorems does not prepare their input bytes or
execute the requested quantum gate. No source-generation cost is discharged.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfiguredGate
set_option autoImplicit false
open Turing
open RegisteredScanController

variable {N : ℕ}

/-- The runtime configuration sufficient for the existing typed controller.
All words include the existing tag-5 terminator; wires use the distinct
nil/cons natural-list format. N is explicit, rather than an implicit oracle
for the eventual wire validator. The repeat count is already in task data.
No decoder or injectivity of this complete envelope is asserted here. -/
def configBits (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) : Bits :=
  natBits N ++ RegisteredScanControlBits.word W ++
    RegisteredScanControlBits.natList (ws.map Fin.val) ++ RegisteredScanControlBits.word V

def envelope (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (s : State N) : Bits :=
  RegisteredScanControlBits.state s ++ configBits W ws V

/-- The caller supplies this actual reversed byte string; no unpaid forward
to reverse conversion is hidden in the request contract. -/
def request (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (s : State N) : Bits := (envelope W ws V s).reverse

def response (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (g : FiniteGateCode) (s : State N) : Bits :=
  RegisteredScanGateRecord.bits g ++ envelope W ws V s

theorem configBits_length (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) :
    (configBits W ws V).length = (natBits N).length+
      (RegisteredScanControlBits.word W).length+
      (RegisteredScanControlBits.natList (ws.map Fin.val)).length+
      (RegisteredScanControlBits.word V).length := by
  simp only [configBits,List.length_append]

theorem response_read (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (g : FiniteGateCode) (s : State N) :
    RegisteredScanGateRecord.read (response W ws V g s)=some (g,envelope W ws V s) :=
  RegisteredScanGateRecord.read_complete g (envelope W ws V s)

/-- One fixed raw machine and coefficient precede all configurations.
For a nonempty word task the actual packet machine transports every config
bit, emits the actual leading gate and consumes that occurrence in its state.
The typed gate transition is independent of configuration, so this theorem
must not be read as a proof that raw repeat/silent transitions read W/ws/V. -/
theorem raw_configured_gate :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0 < C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (g : FiniteGateCode) (gs : List FiniteGateCode)
        (ts : List (Task N)),
      let before : State N := .running (.word (g::gs)::ts)
      let after := RegisteredScanControlBits.gateNext gs ts
      let D := 1+(RegisteredScanGateRecord.bits g).length+
        (RegisteredScanControlBits.gateTail gs ts).length+(configBits W ws V).length
      Runs M (request W ws V before) (response W ws V g after) (C*D^2) (C*D^2) ∧
      advance W ws V before none=.ok (.gate g,after) ∧
      RegisteredScanGateRecord.read (response W ws V g after)=some (g,envelope W ws V after) ∧
      (envelope W ws V after).length < (envelope W ws V before).length := by
  obtain ⟨q,M,C,hC,hM⟩ := RegisteredScanGatePacketMachine.raw_machine
  refine ⟨q,M,C,hC,?_⟩
  intro N W ws V g gs ts
  dsimp only
  refine ⟨?_,RegisteredScanControlBits.advance_gate W ws V g gs ts,
    response_read W ws V g _,?_⟩
  · have hr := hM g (RegisteredScanControlBits.gateTail gs ts++configBits W ws V)
    simpa only [request,response,envelope,RegisteredScanControlBits.gate_factorization,
      RegisteredScanControlBits.next_factorization,RegisteredScanControlBits.header,
      RegisteredScanGatePacketMachine.header,List.append_assoc,List.length_append,Nat.add_assoc] using hr
  · simp only [envelope,List.length_append]
    exact Nat.add_lt_add_right (RegisteredScanControlBits.gate_progress g gs ts) _

/-- Resumption is a separate real machine: the external caller has delivered
the event before this call. It physically consumes the record and turns the
entire remaining state plus configuration into the next reversed request.
This theorem does not compose across a quantum-action pause. -/
theorem raw_resume :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0 < C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (g : FiniteGateCode) (s : State N),
      let D := 1+(RegisteredScanGateRecord.bits g).length+
        (RegisteredScanControlBits.state s).length+(configBits W ws V).length
      Runs M (response W ws V g s) (request W ws V s) (C*D^2) (C*D^2) := by
  obtain ⟨q,M,C,hC,hM⟩ := RegisteredScanGateResponseMachine.raw_machine
  refine ⟨q,M,C,hC,?_⟩
  intro N W ws V g s
  dsimp only
  have hr := hM g (RegisteredScanControlBits.state s++configBits W ws V)
  simpa only [request,response,envelope,List.length_append,Nat.add_assoc] using hr

/- For the actual source, instantiate W with
RegisteredScanPartialCleanup.word g image pre b hb hcap, ws with the actual
GrandObserved.seedWires e, and V with GrandReturned.swapWord e, for the same
e=RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (block image pre).nodes.
The theorems then transport the full serialized actual configuration. This
substitution proves no preparation/generation/read/validation bound for that
configuration; those remain necessary source-consumer and controller work.
-/
end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfiguredGate
