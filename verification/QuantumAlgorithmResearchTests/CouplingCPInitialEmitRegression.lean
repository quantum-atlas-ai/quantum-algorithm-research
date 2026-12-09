import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanInitialEmitMachine
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! The fixed raw machine consumes an actual field Plan and produces the
original initial request. The natural fields, framing and paid reversal are
kept distinct; the first-gate consumer includes both controller transitions. -/
namespace Tests.CouplingCPInitialEmit
set_option autoImplicit false
set_option warningAsError true
open Turing

open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open RegisteredScanInitialEmit

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) :
    emit [] 0 [] (plan W ws V j) =
      RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j) :=
  emit_plan W ws V j

-- The finite control and coefficient precede all words, addresses and counters.
-- Input is encoded Plan syntax, and output is the complete reversed request.
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (j : ℕ),
        Runs M (input W ws V j)
          (RegisteredScanConfiguredGate.request W ws V (RegisteredScanController.initial j))
          (C*(budget W ws V j)^12) (C*(budget W ws V j)^12) := raw_request

example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (g : FiniteGateCode) (gs : List FiniteGateCode)
        (ws : List (Fin N)) (V : List FiniteGateCode) (j : ℕ),
      let after : RegisteredScanController.State N :=
        .running [.word gs,.erase ws,.word V,.repeat j]
      let B := budget (g::gs) ws V (j+1)
      Runs M (input (g::gs) ws V (j+1))
        (RegisteredScanConfiguredGate.response (g::gs) ws V g after)
        (C*B^12) (C*B^12) ∧
      RegisteredScanController.advance (g::gs) ws V (RegisteredScanController.initial (j+1)) none =
        .ok (.silent,RegisteredScanConfiguredInitialRepeatBits.expanded (g::gs) ws V j) ∧
      RegisteredScanController.advance (g::gs) ws V
        (RegisteredScanConfiguredInitialRepeatBits.expanded (g::gs) ws V j) none =
        .ok (.gate g,after) ∧
      RegisteredScanGateRecord.read
        (RegisteredScanConfiguredGate.response (g::gs) ws V g after) =
        some (g,RegisteredScanConfiguredGate.envelope (g::gs) ws V after) := raw_first_gate

-- The expanded-work term cannot hide a large empty-output loop. Both the
-- actual Plan input and its work are paid and bounded by the literal output.
example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) :
    budget W ws V j ≤
      26*(RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j)).length :=
  budget_le_envelope W ws V j

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) :
    work [] 0 [] (plan W ws V j) =
      (RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j)).length+
      6*(W.length+V.length)+4*ws.length+13 := work_plan W ws V j

-- All actual gate tags and a high address are independent natural fields.
private def W : List FiniteGateCode := [.cx 16 5,.h 0,.x 1]
private def V : List FiniteGateCode := [.tdg 4,.t 2,.cx 5 16]
private def ws : List (Fin 17) := [⟨5,by decide⟩,⟨16,by decide⟩]
private def literalEnvelope : Bits :=
  [false,true,true,true] ++ natBits 32 ++ [false] ++ natBits 17 ++
  natBits 4 ++ natBits 16 ++ natBits 5 ++ natBits 0 ++ natBits 0 ++
  natBits 1 ++ natBits 1 ++ natBits 5 ++
  [true] ++ natBits 5 ++ [true] ++ natBits 16 ++ [false] ++
  natBits 3 ++ natBits 4 ++ natBits 2 ++ natBits 2 ++
  natBits 4 ++ natBits 5 ++ natBits 16 ++ natBits 5

example : emit [] 0 [] (plan W ws V 32) = literalEnvelope := by decide
example : RegisteredScanConfiguredGate.request W ws V
    (RegisteredScanController.initial 32) = literalEnvelope.reverse := by decide

-- Passing the forward bytes as a raw request would have the wrong orientation.
example : literalEnvelope.reverse ≠ literalEnvelope := by decide

-- Runtime Plan syntax is not the requested bytes or a literal of that request.
example : input W ws V 32 ≠ literalEnvelope := by decide
example : input W ws V 32 ≠ literalEnvelope.reverse := by decide
example : natPlan 16 = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Plan.emitNat (.literal 16) := rfl

-- Width zero and repeat zero still retain the initial task and both STOPs.
example : emit [] 0 [] (plan [] ([] : List (Fin 0)) [] 0) =
    [false,true,true,true,false,false,false,true,true,true,false,true,false,true,
     false,true,true,true,false,true,false,true] := by decide

-- Neither the counter nor the CX operand order may be forgotten.
example : emit [] 0 [] (plan W ws V 31) ≠ emit [] 0 [] (plan W ws V 32) := by decide
example : emit [] 0 [] (recordPlan (.cx 16 5)) ≠
    emit [] 0 [] (recordPlan (.cx 5 16)) := by decide

example : RegisteredScanController.advance W ws V (RegisteredScanController.initial 32) none =
    .ok (.silent,RegisteredScanConfiguredInitialRepeatBits.expanded W ws V 31) := rfl
example : RegisteredScanController.advance W ws V
    (RegisteredScanConfiguredInitialRepeatBits.expanded W ws V 31) none =
    .ok (.gate (.cx 16 5),.running [.word [.h 0,.x 1],.erase ws,.word V,.repeat 31]) := rfl

-- A zero counter emits no first gate; the serializer still accepts it.
example : RegisteredScanController.advance W ws V (RegisteredScanController.initial 0) none =
    .ok (.silent,.running []) := rfl

end Tests.CouplingCPInitialEmit
