import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanGateRecord
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanController
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-!
# Explicit bit records for the data controller's gate transaction

The tag 5 terminates a gate word only in tag position. Wire lists instead
have explicit nil/cons bits, so a wire with natural value 5 is ordinary data.
The gate branch retains an empty word task in its actual next state; its
later silent transition is not erased by serialization.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanControlBits
set_option autoImplicit false

open RegisteredScanController

variable {N : ℕ}

/-- A sentinel outside the five gate tags, not a quantum instruction. -/
def word (gs : List FiniteGateCode) : Bits :=
  gs.flatMap RegisteredScanGateRecord.bits ++ natBits 5

def natList : List ℕ → Bits
  | [] => [false]
  | n :: ns => [true] ++ natBits n ++ natList ns

def task : Task N → Bits
  | .word gs => [false] ++ word gs
  | .erase ws => [true,false] ++ natList (ws.map Fin.val)
  | .repeat j => [true,true] ++ natBits j

def tasks : List (Task N) → Bits
  | [] => [false]
  | t :: ts => [true] ++ task t ++ tasks ts

def state : State N → Bits
  | .running ts => [false] ++ tasks ts
  | .pending w ts => [true,false] ++ natBits w.val ++ tasks ts
  | .finished => [true,true]

/-- Running, nonempty task list, word task. -/
def header : Bits := [false,true,false]

def gateTail (gs : List FiniteGateCode) (ts : List (Task N)) : Bits :=
  word gs ++ tasks ts

def gateNext (gs : List FiniteGateCode) (ts : List (Task N)) : State N :=
  .running (.word gs :: ts)

/-- The requested gate record and the complete serialized remaining state. -/
def response (g : FiniteGateCode) (gs : List FiniteGateCode)
    (ts : List (Task N)) : Bits :=
  RegisteredScanGateRecord.bits g ++ state (gateNext gs ts)

theorem word_nil : word [] = natBits 5 := rfl

theorem word_cons (g : FiniteGateCode) (gs : List FiniteGateCode) :
    word (g :: gs) = RegisteredScanGateRecord.bits g ++ word gs := by
  simp only [word,List.flatMap_cons,List.append_assoc]

/-- Exact physical instruction prefix in the complete current state record. -/
theorem gate_factorization (g : FiniteGateCode) (gs : List FiniteGateCode)
    (ts : List (Task N)) :
    state (.running (.word (g :: gs) :: ts)) =
      header ++ RegisteredScanGateRecord.bits g ++ gateTail gs ts := by
  simp [state,tasks,task,word,header,gateTail,List.append_assoc]

/-- Restoring the same header retains the actual word-suffix task, even
when that suffix is empty. -/
theorem next_factorization (gs : List FiniteGateCode) (ts : List (Task N)) :
    state (gateNext gs ts) = header ++ gateTail gs ts := by
  simp [state,gateNext,tasks,task,header,gateTail]

theorem response_factorization (g : FiniteGateCode) (gs : List FiniteGateCode)
    (ts : List (Task N)) :
    response g gs ts = RegisteredScanGateRecord.bits g ++ header ++ gateTail gs ts := by
  simp only [response,next_factorization,List.append_assoc]

/-- This occurrence of the leading gate record is consumed, so copying the
whole current state cannot implement the next state. The remaining word may
of course contain another occurrence of the same gate. -/
theorem gate_progress (g : FiniteGateCode) (gs : List FiniteGateCode)
    (ts : List (Task N)) :
    (state (gateNext gs ts)).length <
      (state (.running (.word (g :: gs) :: ts))).length := by
  have hp : 0 < (RegisteredScanGateRecord.bits g).length := by
    simp only [RegisteredScanGateRecord.bits,List.length_append,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length]
    omega
  rw [next_factorization,gate_factorization]
  simp only [List.length_append]
  omega

/-- The actual gate parser separates the event from its whole next-state
record, preserving the latter as data rather than decoding or executing it. -/
theorem read_complete (g : FiniteGateCode) (gs : List FiniteGateCode)
    (ts : List (Task N)) :
    RegisteredScanGateRecord.read (response g gs ts) =
      some (g,state (gateNext gs ts)) :=
  RegisteredScanGateRecord.read_complete g (state (gateNext gs ts))

/-- Removing only the literal three-bit branch header exposes the same
gate prefix and the exact remaining word/task tail. -/
theorem gate_body_read (g : FiniteGateCode) (gs : List FiniteGateCode)
    (ts : List (Task N)) :
    RegisteredScanGateRecord.read
      ((state (.running (.word (g :: gs) :: ts))).drop header.length) =
      some (g,gateTail gs ts) := by
  rw [gate_factorization]
  change RegisteredScanGateRecord.read (RegisteredScanGateRecord.bits g ++ gateTail gs ts) = _
  exact RegisteredScanGateRecord.read_complete g (gateTail gs ts)

/-- This is exactly the typed gate branch, not a different state transition. -/
theorem advance_gate (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (g : FiniteGateCode) (gs : List FiniteGateCode)
    (ts : List (Task N)) :
    advance W ws V (.running (.word (g :: gs) :: ts)) none =
      .ok (.gate g,gateNext gs ts) := rfl

/-- Gate-word size includes its end marker; this is a bit length, not a clock. -/
theorem word_length (gs : List FiniteGateCode) :
    (word gs).length =
      (gs.map (fun g => (RegisteredScanGateRecord.bits g).length)).sum+(natBits 5).length := by
  simp [word,List.length_flatMap]

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanControlBits
