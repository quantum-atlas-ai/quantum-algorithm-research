import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanRepeatOneBits
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Canonical bytes for an initial positive runtime repeat counter. The
counter is input data, and these identities alone are not an execution. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfiguredInitialRepeatBits
set_option autoImplicit false
open RegisteredScanController
variable {N : ℕ}

def expanded (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) : State N :=
  .running [.word W,.erase ws,.word V,.repeat j]

def taskPrefix (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode) : Bits :=
  [false,true,false] ++ RegisteredScanControlBits.word W ++ [true,true,false] ++
    RegisteredScanControlBits.natList (ws.map Fin.val) ++ [true,false] ++
    RegisteredScanControlBits.word V

def body (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) : Bits :=
  taskPrefix W ws V ++ [true,true,true] ++ natBits j ++ [false]

theorem initial_state (j : ℕ) : RegisteredScanControlBits.state (initial (j+1) : State N) =
    [false,true,true,true] ++ natBits (j+1) ++ [false] := rfl

theorem expanded_state (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) :
    RegisteredScanControlBits.state (expanded W ws V j) = body W ws V j := by
  simp [expanded,body,taskPrefix,RegisteredScanControlBits.state,RegisteredScanControlBits.tasks,
    RegisteredScanControlBits.task,List.append_assoc]

theorem advance_positive (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) :
    advance W ws V (initial (j+1)) none = .ok (.silent,expanded W ws V j) := rfl

theorem request_initial (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) :
    RegisteredScanConfiguredGate.request W ws V (initial (j+1)) =
      ([false,true,true,true] ++ natBits (j+1) ++ [false] ++
        RegisteredScanConfiguredGate.configBits W ws V).reverse := by
  simp only [RegisteredScanConfiguredGate.request,RegisteredScanConfiguredGate.envelope,initial_state]

theorem request_expanded (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) :
    RegisteredScanConfiguredGate.request W ws V (expanded W ws V j) =
      (body W ws V j ++ RegisteredScanConfiguredGate.configBits W ws V).reverse := by
  simp only [RegisteredScanConfiguredGate.request,RegisteredScanConfiguredGate.envelope,expanded_state]

theorem prefix_length (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) :
    (taskPrefix W ws V).length = (RegisteredScanControlBits.word W).length+
      (RegisteredScanControlBits.natList (ws.map Fin.val)).length+
      (RegisteredScanControlBits.word V).length+8 := by
  simp only [taskPrefix,List.length_append,List.length_cons,List.length_nil]
  omega

theorem body_length (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) :
    (body W ws V j).length = (RegisteredScanControlBits.word W).length+
      (RegisteredScanControlBits.natList (ws.map Fin.val)).length+
      (RegisteredScanControlBits.word V).length+(natBits j).length+12 := by
  simp only [body,prefix_length,List.length_append,List.length_cons,List.length_nil]
  omega

theorem counter_length_le (j : ℕ) : (natBits j).length≤(natBits (j+1)).length := by
  have h := Nat.size_le_size (show j≤j+1 by omega)
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length,Nat.size_eq_bits_len] at h ⊢
  omega

theorem request_expanded_length_le (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) :
    (RegisteredScanConfiguredGate.request W ws V (expanded W ws V j)).length ≤
      15*(1+(RegisteredScanConfiguredGate.configBits W ws V).length+(natBits (j+1)).length) := by
  have h := counter_length_le j
  rw [request_expanded]
  simp only [List.length_reverse,List.length_append,body_length,
    RegisteredScanConfiguredGate.configBits_length]
  omega

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfiguredInitialRepeatBits
