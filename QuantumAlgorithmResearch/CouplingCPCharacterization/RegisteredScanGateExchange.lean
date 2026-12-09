import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanGateResponseMachine
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanGatePacket
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# Paid response resumption followed by the next gate request

The caller has already delivered the previous gate event. The first real
machine removes that old event record and reverses its remaining state; the
second real machine requests the next gate from that state. The newly
requested gate remains in the output response for the caller to execute.
Neither component executes quantum gates. Other controller branches and a
complete raw-controller loop are not claimed here.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanGateExchange
set_option autoImplicit false
open Turing
open RegisteredScanController

/-- One fixed composed raw machine, independent of all quantum dimensions,
gate fields, task tails and static source configurations. Its intermediate
tape is exactly the reverse state required by the existing request machine.
The composition pays its actual additional bridge transition. -/
theorem raw_gate_exchange :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0 < C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (previous g : FiniteGateCode)
        (gs : List FiniteGateCode) (ts : List (Task N)),
      let before : State N := .running (.word (g :: gs) :: ts)
      let after := RegisteredScanControlBits.gateNext gs ts
      let D := 1+(RegisteredScanGateRecord.bits previous).length+
        (RegisteredScanControlBits.state before).length
      Runs M (RegisteredScanControlBits.response previous (g :: gs) ts)
        (RegisteredScanControlBits.response g gs ts) (C*D^2) (C*D^2) ∧
      advance W ws V before none = .ok (.gate g,after) ∧
      RegisteredScanGateRecord.read (RegisteredScanControlBits.response g gs ts) =
        some (g,RegisteredScanControlBits.state after) ∧
      (RegisteredScanControlBits.state after).length <
        (RegisteredScanControlBits.state before).length := by
  obtain ⟨qR,MR,CR,hCR,hR⟩ := RegisteredScanGateResponseMachine.raw_machine
  obtain ⟨qP,MP,CP,hCP,hP⟩ := RegisteredScanGatePacket.raw_gate_transaction
  refine ⟨(qR+1)+qP,composeMachine MR MP,CR+CP+1,by omega,?_⟩
  intro N W ws V previous g gs ts
  dsimp only
  let before : State N := .running (.word (g :: gs) :: ts)
  let D := 1+(RegisteredScanGateRecord.bits previous).length+
    (RegisteredScanControlBits.state before).length
  let E := 1+(RegisteredScanGateRecord.bits g).length+
    (RegisteredScanControlBits.gateTail gs ts).length
  have hE : E ≤ D := by
    dsimp only [E,D,before]
    rw [RegisteredScanControlBits.gate_factorization]
    simp only [List.length_append]
    omega
  have hD : 1 ≤ D := by dsimp only [D]; omega
  have hsq : 1 ≤ D^2 := by nlinarith
  have hp := hP W ws V g gs ts
  dsimp only at hp
  obtain ⟨hpRun,hadvance,hread,hprogress⟩ := hp
  refine ⟨?_,hadvance,hread,hprogress⟩
  have hr := hR previous (RegisteredScanControlBits.state before)
  change Runs MR (RegisteredScanControlBits.response previous (g :: gs) ts)
    (RegisteredScanControlBits.state before).reverse (CR*D^2) (CR*D^2) at hr
  have hpf : CP*E^2 ≤ CP*D^2 :=
    Nat.mul_le_mul_left CP (Nat.pow_le_pow_left hE 2)
  have hclock : CR*D^2+CP*E^2+1 ≤ (CR+CP+1)*D^2 := by
    calc
      _ ≤ CR*D^2+CP*D^2+D^2 := Nat.add_le_add (Nat.add_le_add_left hpf _) hsq
      _ = _ := by ring
  have hsR : CR*D^2 ≤ (CR+CP+1)*D^2 :=
    Nat.mul_le_mul_right (D^2) (by omega)
  have hsP : CP*E^2 ≤ (CR+CP+1)*D^2 :=
    hpf.trans (Nat.mul_le_mul_right (D^2) (by omega))
  exact compose_runs MR MP
    (RegisteredScanControlBits.response previous (g :: gs) ts)
    (RegisteredScanControlBits.state before).reverse
    (RegisteredScanControlBits.response g gs ts)
    (CR*D^2) (CR*D^2) (CP*E^2) (CP*E^2)
    ((CR+CP+1)*D^2) ((CR+CP+1)*D^2)
    hr hpRun hclock hsR hsP

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanGateExchange
