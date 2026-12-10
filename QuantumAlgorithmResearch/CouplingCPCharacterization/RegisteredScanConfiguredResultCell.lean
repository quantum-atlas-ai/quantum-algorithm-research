import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanResultCellPreparation
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanResultCellWrite
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanMeasurementContinuation
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanDispatcher
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Two paid classical endpoints on opposite sides of a measurement pause.
The first really removes the dispatcher mode and reserves a head-zero cell.
The second is the existing real continuation after that cell has been filled.
They are not composed across the pause: generating/latching the actual Born
outcome, decoding the event address and transferring control remain separate
obligations. No extra quantum-tape access model is imposed on the original
addressed-circuit contract. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfiguredResultCell
set_option autoImplicit false
open Turing
open RegisteredScanController
variable {N : ℕ}

/-- The full mode-framed reply is the input of the paid adapter. -/
theorem reply_factor (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (w : Fin N) (tail : List (Task N)) :
    RegisteredScanDispatcher.reply W ws V (.measure w) (.pending w tail) =
      [true,false]++RegisteredScanConfiguredMeasurement.response W ws V w tail := rfl

/-- The complete response, including every task and configuration bit, is
bounded by the same explicit wire/suffix parameter as the post-pause call. -/
theorem response_bound (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (w : Fin N) (rest : List (Fin N))
    (ts : List (Task N)) :
    1+(RegisteredScanConfiguredMeasurement.response W ws V w (.erase rest::ts)).length ≤
      14*(1+(natBits w.val).length+
        (RegisteredScanControlBits.natList (rest.map Fin.val)).length+
        (RegisteredScanControlBits.tasks ts).length+
        (RegisteredScanConfiguredGate.configBits W ws V).length) := by
  rw [RegisteredScanConfiguredMeasurement.response_factor]
  simp only [RegisteredScanMeasureMachine.tag_bits,List.length_append,
    List.length_cons,List.length_nil]
  omega

/-- Both machines and constants precede every width/configuration/outcome.
The first receipt starts with the actual complete dispatcher reply. The
second starts with an already available outcome cell and realizes the same
typed pending branch. The source of that cell is not an input to a claimed
end-to-end execution: that execution is still unproved. -/
theorem raw_endpoints :
    ∃ (qA : ℕ) (MA : TM0.Machine Symbol (Fin (qA+1))) (CA : ℕ)
      (qB : ℕ) (MB : TM0.Machine Symbol (Fin (qB+1))) (CB : ℕ),
      0 < CA ∧ 0 < CB ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (w : Fin N) (rest : List (Fin N))
        (ts : List (Task N)) (o : Fin 2),
      let tail := .erase rest::ts
      let response := RegisteredScanConfiguredMeasurement.response W ws V w tail
      let after := State.running (supply w o tail)
      let D := 1+(natBits w.val).length+
        (RegisteredScanControlBits.natList (rest.map Fin.val)).length+
        (RegisteredScanControlBits.tasks ts).length+
        (RegisteredScanConfiguredGate.configBits W ws V).length
      Runs MA (RegisteredScanDispatcher.reply W ws V (.measure w) (.pending w tail))
        (false::response) (CA*D^2) (CA*D^2) ∧
      Runs MB (decide (o≠0)::response) (RegisteredScanConfiguredGate.request W ws V after)
        (CB*D^2) (CB*D^2) ∧
      advance W ws V (.pending w tail) (some o)=.ok (.silent,after) ∧
      stateDenote W ws V after = FixedAngle.labelResetMeasured w o (denote W ws V tail) := by
  obtain ⟨qA,MA,CA,hCA,hA⟩ := RegisteredScanResultCellPreparation.raw_machine
  obtain ⟨qB,MB,CB,hCB,hB⟩ := RegisteredScanMeasurementContinuation.raw_configured_continuation
  refine ⟨qA,MA,196*CA,qB,MB,CB,Nat.mul_pos (by decide) hCA,hCB,?_⟩
  intro N W ws V w rest ts o
  dsimp only
  obtain ⟨hBRun,hAdvance,hDenote⟩ := hB W ws V w rest ts o
  refine ⟨?_,hBRun,hAdvance,hDenote⟩
  rw [reply_factor]
  have hsize := response_bound W ws V w rest ts
  have hfee : CA*(1+(RegisteredScanConfiguredMeasurement.response W ws V w (.erase rest::ts)).length)^2 ≤
      (196*CA)*(1+(natBits w.val).length+
        (RegisteredScanControlBits.natList (rest.map Fin.val)).length+
        (RegisteredScanControlBits.tasks ts).length+
        (RegisteredScanConfiguredGate.configBits W ws V).length)^2 := by
    calc
      _ ≤ CA*(14*(1+(natBits w.val).length+
          (RegisteredScanControlBits.natList (rest.map Fin.val)).length+
          (RegisteredScanControlBits.tasks ts).length+
          (RegisteredScanConfiguredGate.configBits W ws V).length))^2 :=
        Nat.mul_le_mul_left CA (Nat.pow_le_pow_left hsize 2)
      _ = _ := by ring
  exact runs_mono (hA _) hfee hfee

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfiguredResultCell
