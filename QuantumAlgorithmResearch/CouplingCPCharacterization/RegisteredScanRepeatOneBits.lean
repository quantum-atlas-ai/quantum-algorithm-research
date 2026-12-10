import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredGate
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! The exact initial-repeat-one byte boundary. Configuration fields must be
read and copied by a real machine to realize this expansion; these encoding
identities alone are not a raw execution or a quantum driver. Empty tasks
remain present, and the expansion is a silent step before any gate event. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanRepeatOneBits
set_option autoImplicit false

open RegisteredScanController

variable {N : ℕ}

def expanded (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) : State N :=
  .running [.word W,.erase ws,.word V,.repeat 0]

def body (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode) : Bits :=
  [false,true,false] ++ RegisteredScanControlBits.word W ++ [true,true,false] ++
    RegisteredScanControlBits.natList (ws.map Fin.val) ++ [true,false] ++
    RegisteredScanControlBits.word V ++ [true,true,true,false,false]

theorem initial_state : RegisteredScanControlBits.state (initial 1 : State N) =
    [false,true,true,true,true,false,true,false] := rfl

theorem expanded_state (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) :
    RegisteredScanControlBits.state (expanded W ws V) = body W ws V := by
  have hz : natBits 0 = [false] := rfl
  simp [expanded,body,RegisteredScanControlBits.state,RegisteredScanControlBits.tasks,
    RegisteredScanControlBits.task,hz,List.append_assoc]

theorem advance_repeat_one (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) :
    advance W ws V (initial 1) none = .ok (.silent,expanded W ws V) := rfl

/-- This is the second actual transition; repeat expansion is not skipped. -/
theorem advance_first_gate (g : FiniteGateCode) (gs : List FiniteGateCode)
    (ws : List (Fin N)) (V : List FiniteGateCode) :
    advance (g::gs) ws V (expanded (g::gs) ws V) none =
      .ok (.gate g,.running [.word gs,.erase ws,.word V,.repeat 0]) := rfl

theorem request_initial (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) :
    RegisteredScanConfiguredGate.request W ws V (initial 1) =
      ([false,true,true,true,true,false,true,false] ++
        RegisteredScanConfiguredGate.configBits W ws V).reverse := by
  simp only [RegisteredScanConfiguredGate.request,RegisteredScanConfiguredGate.envelope,initial_state]

theorem request_expanded (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) :
    RegisteredScanConfiguredGate.request W ws V (expanded W ws V) =
      (body W ws V ++ RegisteredScanConfiguredGate.configBits W ws V).reverse := by
  simp only [RegisteredScanConfiguredGate.request,RegisteredScanConfiguredGate.envelope,expanded_state]

theorem body_length (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) :
    (body W ws V).length = (RegisteredScanControlBits.word W).length+
      (RegisteredScanControlBits.natList (ws.map Fin.val)).length+
      (RegisteredScanControlBits.word V).length+13 := by
  simp only [body,List.length_append,List.length_cons,List.length_nil]
  omega

theorem request_expanded_length_lt (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) :
    (RegisteredScanConfiguredGate.request W ws V (expanded W ws V)).length <
      2*(1+(RegisteredScanConfiguredGate.request W ws V (initial 1)).length) := by
  rw [request_initial,request_expanded]
  simp only [List.length_reverse,List.length_append,body_length,
    RegisteredScanConfiguredGate.configBits_length,List.length_cons,List.length_nil]
  omega

/-- A coarse size bound for composing the later packet transaction. -/
theorem request_expanded_length_le (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) :
    (RegisteredScanConfiguredGate.request W ws V (expanded W ws V)).length ≤
      15*(1+(RegisteredScanConfiguredGate.configBits W ws V).length) := by
  rw [request_expanded]
  simp only [List.length_reverse,List.length_append,body_length,
    RegisteredScanConfiguredGate.configBits_length]
  omega

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanRepeatOneBits
