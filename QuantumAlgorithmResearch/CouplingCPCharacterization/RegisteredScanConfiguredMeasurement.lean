import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanEventRecord
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanMeasureMachine
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPendingMachine
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredGate
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Two configured classical endpoints around an external measurement pause.
The first emits an event and a pending state. The second reads a supplied
outcome and schedules its actual continuation. No composition across the
quantum action or physical generation of that outcome is asserted. Removing
the delivered event and preparing the reversed feedback packet from the
forward response is also a remaining paid interface bridge. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfiguredMeasurement
set_option autoImplicit false
open Turing
open RegisteredScanController
variable {N : ℕ}

/-- A forward action record followed by the complete pending envelope. -/
def response (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode)
    (w : Fin N) (tail : List (Task N)) : Bits :=
  RegisteredScanEventRecord.bits (.measure w.val) ++
    RegisteredScanConfiguredGate.envelope W ws V (.pending w tail)

/-- The caller supplies both the active marker and the actual outcome bit.
The full encoded input length is charged by raw I/O; preparing this packet
from the forward measurement response is a separate obligation. -/
def feedbackRequest (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode)
    (w : Fin N) (tail : List (Task N)) (o : Fin 2) : Bits :=
  ([true,decide (o≠0)] ++ RegisteredScanConfiguredGate.envelope W ws V (.pending w tail)).reverse

theorem request_factor (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (w : Fin N) (rest : List (Fin N)) (ts : List (Task N)) :
    RegisteredScanConfiguredGate.request W ws V (.running (.erase (w::rest)::ts)) =
      ([false,true,true,false,true]++natBits w.val++
        (RegisteredScanControlBits.natList (rest.map Fin.val)++RegisteredScanControlBits.tasks ts++
          RegisteredScanConfiguredGate.configBits W ws V)).reverse := by
  simp [RegisteredScanConfiguredGate.request,RegisteredScanConfiguredGate.envelope,
    RegisteredScanControlBits.state,RegisteredScanControlBits.tasks,RegisteredScanControlBits.task,
    RegisteredScanControlBits.natList,List.append_assoc]

theorem response_factor (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (w : Fin N) (rest : List (Fin N)) (ts : List (Task N)) :
    response W ws V w (.erase rest::ts) =
      natBits 5++natBits w.val++[true,false]++natBits w.val++[true,true,false]++
        (RegisteredScanControlBits.natList (rest.map Fin.val)++RegisteredScanControlBits.tasks ts++
          RegisteredScanConfiguredGate.configBits W ws V) := by
  simp [response,RegisteredScanEventRecord.bits,RegisteredScanConfiguredGate.envelope,
    RegisteredScanControlBits.state,RegisteredScanControlBits.tasks,RegisteredScanControlBits.task,
    List.append_assoc]

theorem response_read (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (w : Fin N) (tail : List (Task N)) :
    RegisteredScanEventRecord.read (response W ws V w tail) =
      some (.measure w.val,RegisteredScanConfiguredGate.envelope W ws V (.pending w tail)) :=
  RegisteredScanEventRecord.read_complete (.measure w.val) _

theorem feedback_factor (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (w : Fin N) (tail : List (Task N)) (o : Fin 2) :
    feedbackRequest W ws V w tail o =
      ([true,decide (o≠0),true,false]++natBits w.val++
        (RegisteredScanControlBits.tasks tail++RegisteredScanConfiguredGate.configBits W ws V)).reverse := by
  simp [feedbackRequest,RegisteredScanConfiguredGate.envelope,RegisteredScanControlBits.state,
    List.append_assoc]

/-- Both endpoints use the same wire and configuration as the typed protocol;
all quantum work remains at the external event boundary. -/
theorem raw_measurement :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (w : Fin N) (rest : List (Fin N)) (ts : List (Task N)),
      let after := State.pending w (.erase rest::ts)
      let D := 1+(natBits w.val).length+
        (RegisteredScanControlBits.natList (rest.map Fin.val)).length+
        (RegisteredScanControlBits.tasks ts).length+(RegisteredScanConfiguredGate.configBits W ws V).length
      Runs M (RegisteredScanConfiguredGate.request W ws V (.running (.erase (w::rest)::ts)))
        (response W ws V w (.erase rest::ts)) (C*D^2) (C*D^2) ∧
      advance W ws V (.running (.erase (w::rest)::ts)) none=.ok (.measure w,after) ∧
      RegisteredScanEventRecord.read (response W ws V w (.erase rest::ts))=
        some (.measure w.val,RegisteredScanConfiguredGate.envelope W ws V after) := by
  obtain ⟨q,M,C,hC,hM⟩ := RegisteredScanMeasureMachine.raw_machine
  refine ⟨q,M,C,hC,?_⟩
  intro N W ws V w rest ts
  dsimp only
  refine ⟨?_,rfl,response_read W ws V w _⟩
  have hr := hM w.val (RegisteredScanControlBits.natList (rest.map Fin.val)++
    RegisteredScanControlBits.tasks ts++RegisteredScanConfiguredGate.configBits W ws V)
  simpa only [request_factor,response_factor,RegisteredScanMeasureMachine.header,
    RegisteredScanMeasureMachine.response,List.length_append,Nat.add_assoc] using hr

/-- A supplied-outcome canonical transaction. It reads the actual bit and
wire, transports every task/configuration bit and schedules X only on one.
It does not prepare this reversed packet from the forward measure response. -/
theorem raw_feedback :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (w : Fin N) (tail : List (Task N)) (o : Fin 2),
      let after := State.running (supply w o tail)
      let D := 1+(natBits w.val).length+(RegisteredScanControlBits.tasks tail).length+
        (RegisteredScanConfiguredGate.configBits W ws V).length
      Runs M (feedbackRequest W ws V w tail o)
        (RegisteredScanConfiguredGate.request W ws V after) (C*D^2) (C*D^2) ∧
      advance W ws V (.pending w tail) (some o)=.ok (.silent,after) := by
  obtain ⟨q,M,C,hC,hM⟩ := RegisteredScanPendingMachine.raw_machine
  refine ⟨q,M,C,hC,?_⟩
  intro N W ws V w tail o
  dsimp only
  refine ⟨?_,rfl⟩
  have hr := hM w.val (RegisteredScanControlBits.tasks tail++
    RegisteredScanConfiguredGate.configBits W ws V) (decide (o≠0))
  rw [feedback_factor]
  fin_cases o <;>
    simpa [RegisteredScanPendingMachine.nextBytes,RegisteredScanPendingMachine.gatePrefix,
      RegisteredScanConfiguredGate.request,RegisteredScanConfiguredGate.envelope,supply,
      RegisteredScanControlBits.state,RegisteredScanControlBits.tasks,RegisteredScanControlBits.task,
      RegisteredScanControlBits.word,RegisteredScanGateRecord.bits,RegisteredScanGateRecord.tag,
      RegisteredScanGateRecord.first,RegisteredScanGateRecord.second,List.append_assoc,Nat.add_assoc]
      using hr

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfiguredMeasurement
