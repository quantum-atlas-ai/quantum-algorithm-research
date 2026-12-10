import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanMeasurementDelivery
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredMeasurement
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# Paid post-measurement classical continuation

The input already contains one physically supplied outcome bit and the forward
measurement response. Delivery consumes the old event and prepares the actual
feedback request; Pending reads that bit and schedules its continuation. The
ordinary raw-machine composition occurs entirely after the measurement pause.
Producing/writing the physical outcome and executing the scheduled X are not
operations of this classical machine. Only canonical response inputs are claimed.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanMeasurementContinuation
set_option autoImplicit false
open Turing
open RegisteredScanController

/-- One machine works for all outcomes, addresses and complete suffixes.
The real bridge transition and both components' full raw I/O are paid. -/
theorem raw_continuation :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0 < C ∧
      ∀ (wire : ℕ) (tail : Bits) (bit : Bool),
        Runs M (bit :: RegisteredScanMeasureMachine.response wire tail)
          (RegisteredScanPendingMachine.nextBytes wire ([true,true,false]++tail) bit)
          (C*(1+(natBits wire).length+tail.length)^2)
          (C*(1+(natBits wire).length+tail.length)^2) := by
  obtain ⟨qD,MD,CD,hCD,hDRun⟩ := RegisteredScanMeasurementDelivery.raw_machine
  obtain ⟨qP,MP,CP,hCP,hPRun⟩ := RegisteredScanPendingMachine.raw_machine
  refine ⟨(qD+1)+qP,composeMachine MD MP,CD+16*CP+1,by omega,?_⟩
  intro wire tail bit
  let D := 1+(natBits wire).length+tail.length
  let E := 1+(natBits wire).length+([true,true,false]++tail).length
  let middle := ([true,bit,true,false]++natBits wire++([true,true,false]++tail)).reverse
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hE : E ≤ 4*D := by
    dsimp only [E,D]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hsq : 1 ≤ D^2 := Nat.one_le_pow 2 D hD
  have hd : Runs MD (bit :: RegisteredScanMeasureMachine.response wire tail) middle
      (CD*D^2) (CD*D^2) := by
    simpa only [middle,D,RegisteredScanMeasurementDelivery.packet,List.append_assoc]
      using hDRun wire tail bit
  have hp := hPRun wire ([true,true,false]++tail) bit
  change Runs MP middle
    (RegisteredScanPendingMachine.nextBytes wire ([true,true,false]++tail) bit)
    (CP*E^2) (CP*E^2) at hp
  have hpf : CP*E^2 ≤ 16*CP*D^2 := by
    have h := Nat.mul_le_mul_left CP (Nat.pow_le_pow_left hE 2)
    nlinarith
  have hclock : CD*D^2+CP*E^2+1 ≤ (CD+16*CP+1)*D^2 := by
    nlinarith
  have hsD : CD*D^2 ≤ (CD+16*CP+1)*D^2 :=
    Nat.mul_le_mul_right (D^2) (by omega)
  have hsP : CP*E^2 ≤ (CD+16*CP+1)*D^2 :=
    hpf.trans (Nat.mul_le_mul_right (D^2) (by omega))
  exact compose_runs MD MP
    (bit :: RegisteredScanMeasureMachine.response wire tail) middle
    (RegisteredScanPendingMachine.nextBytes wire ([true,true,false]++tail) bit)
    (CD*D^2) (CD*D^2) (CP*E^2) (CP*E^2)
    ((CD+16*CP+1)*D^2) ((CD+16*CP+1)*D^2)
    hd hp hclock hsD hsP

/-- The same post-pause machine consumes the delivered measurement event,
preserves every configuration/task bit, and realizes the actual typed pending
branch. An outcome of one schedules X on the original measured wire; an outcome
of zero proceeds directly to the remaining erase task, including an empty one.
The measured outcome's physical availability remains an external premise. -/
theorem raw_configured_continuation :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0 < C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (w : Fin N) (rest : List (Fin N))
        (ts : List (Task N)) (o : Fin 2),
      let after := State.running (supply w o (.erase rest::ts))
      let D := 1+(natBits w.val).length+
        (RegisteredScanControlBits.natList (rest.map Fin.val)).length+
        (RegisteredScanControlBits.tasks ts).length+
        (RegisteredScanConfiguredGate.configBits W ws V).length
      Runs M (decide (o≠0) :: RegisteredScanConfiguredMeasurement.response W ws V w (.erase rest::ts))
        (RegisteredScanConfiguredGate.request W ws V after) (C*D^2) (C*D^2) ∧
      advance W ws V (.pending w (.erase rest::ts)) (some o)=.ok (.silent,after) ∧
      stateDenote W ws V after = FixedAngle.labelResetMeasured w o (denote W ws V (.erase rest::ts)) := by
  obtain ⟨q,M,C,hC,hM⟩ := raw_continuation
  refine ⟨q,M,C,hC,?_⟩
  intro N W ws V w rest ts o
  dsimp only
  refine ⟨?_,rfl,pending_branch W ws V w (.erase rest::ts) o⟩
  have hr := hM w.val (RegisteredScanControlBits.natList (rest.map Fin.val)++
    RegisteredScanControlBits.tasks ts++RegisteredScanConfiguredGate.configBits W ws V)
    (decide (o≠0))
  rw [RegisteredScanConfiguredMeasurement.response_factor]
  fin_cases o <;>
    simpa [RegisteredScanMeasureMachine.response,RegisteredScanPendingMachine.nextBytes,
      RegisteredScanPendingMachine.gatePrefix,RegisteredScanConfiguredGate.request,
      RegisteredScanConfiguredGate.envelope,supply,RegisteredScanControlBits.state,
      RegisteredScanControlBits.tasks,RegisteredScanControlBits.task,RegisteredScanControlBits.word,
      RegisteredScanGateRecord.bits,RegisteredScanGateRecord.tag,RegisteredScanGateRecord.first,
      RegisteredScanGateRecord.second,List.append_assoc,Nat.add_assoc] using hr

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanMeasurementContinuation
