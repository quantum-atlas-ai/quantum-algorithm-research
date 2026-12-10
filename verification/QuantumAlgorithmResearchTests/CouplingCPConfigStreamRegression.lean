import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfigStream
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Papers.LatentPQCTran26.MainResults.ActualWarmRoute
open Qatlib.Papers.LatentPQCTran26.MainResults.ActualWarmRoute
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! The actual monadic consumer emits the entire original configuration.
Concrete expected records are written as independent natural fields, retaining
both STOP records, every CX operand and the wire-list cons/nil grammar. -/
namespace Tests.CouplingCPConfigStream
set_option autoImplicit false
set_option warningAsError true
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open RegisteredScanConfigStream

-- This is a literal full-output identity for every prior prefix, not a
-- length, checksum or decoded-value comparison.
example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (prior : Bits) :
    foldConfigM (M:=Id) (fun acc chunk => pure (acc ++ chunk)) prior W ws V =
      prior ++ RegisteredScanConfiguredGate.configBits W ws V :=
  foldConfigM_trace W ws V prior

-- Nothing follows the complete configuration: this includes the final STOP
-- and rules out padding or an extra emitted suffix at the trace boundary.
example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (prior : Bits) :
    (foldConfigM (M:=Id) (fun acc chunk => pure (acc ++ chunk))
      prior W ws V).run[prior.length+(RegisteredScanConfiguredGate.configBits W ws V).length]? = none := by
  simp only [Id.run]
  rw [foldConfigM_trace]
  simpa only [List.length_append] using
    List.getElem?_length (prior ++ RegisteredScanConfiguredGate.configBits W ws V)

private def emitted {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) : Bits :=
  foldConfigM (M:=Id) (fun acc chunk => pure (acc ++ chunk)) [] W ws V

-- Width zero, two empty gate words and the empty wire list still emit their
-- width field, both seven-bit STOPs and the distinct wire-list nil bit.
example : emitted [] ([] : List (Fin 0)) [] =
    [false,true,true,true,false,true,false,true,
     false,true,true,true,false,true,false,true] := by decide

private def wires : List (Fin 6) := [⟨5,by decide⟩,⟨0,by decide⟩]
private def sourceWord : List FiniteGateCode := [.cx 5 1,.h 0]
private def returnWord : List FiniteGateCode := [.tdg 4,.cx 1 5,.x 0,.t 1]

-- W and V deliberately contain opposite CX operands, and together exercise
-- all five actual gate tags. The two word terminators are separate fields.
private def expected : Bits :=
  natBits 6 ++
  natBits 4 ++ natBits 5 ++ natBits 1 ++ natBits 0 ++ natBits 0 ++
  natBits 5 ++
  [true] ++ natBits 5 ++ [true] ++ natBits 0 ++ [false] ++
  natBits 3 ++ natBits 4 ++ natBits 4 ++ natBits 1 ++ natBits 5 ++
  natBits 1 ++ natBits 0 ++ natBits 2 ++ natBits 1 ++ natBits 5

example (prior : Bits) :
    foldConfigM (M:=Id) (fun acc chunk => pure (acc ++ chunk)) prior
      sourceWord wires returnWord = prior ++ expected := by
  rw [foldConfigM_trace]
  apply congrArg (fun tail => prior ++ tail)
  decide

-- Reading the actual leading record retains both physical CX addresses.
example : RegisteredScanGateRecord.read
    ((emitted sourceWord wires returnWord).drop (natBits 6).length) =
      some (.cx 5 1,
        natBits 0 ++ natBits 0 ++ natBits 5 ++
        [true] ++ natBits 5 ++ [true] ++ natBits 0 ++ [false] ++
        natBits 3 ++ natBits 4 ++ natBits 4 ++ natBits 1 ++ natBits 5 ++
        natBits 1 ++ natBits 0 ++ natBits 2 ++ natBits 1 ++ natBits 5) := by decide

private def beforeFirstStop : Bits :=
  natBits 6 ++ natBits 4 ++ natBits 5 ++ natBits 1 ++ natBits 0 ++ natBits 0

-- The first STOP leaves the full wire list and return word unread. In
-- particular, the following wire whose value is 5 does not end the config.
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.readNat
    ((emitted sourceWord wires returnWord).drop beforeFirstStop.length) =
      some (5,
        [true] ++ natBits 5 ++ [true] ++ natBits 0 ++ [false] ++
        natBits 3 ++ natBits 4 ++ natBits 4 ++ natBits 1 ++ natBits 5 ++
        natBits 1 ++ natBits 0 ++ natBits 2 ++ natBits 1 ++ natBits 5) := by decide

-- The last STOP is followed by EOF, not an implicit nil or padding bit.
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.readNat
    ((emitted sourceWord wires returnWord).drop (expected.length-7)) =
      some (5,[]) := by decide

example : emitted [] ([⟨5,by decide⟩] : List (Fin 6)) [] ≠
    emitted [] ([] : List (Fin 6)) [] := by decide

example : emitted [.cx 5 1] ([] : List (Fin 6)) [] ≠
    emitted [.cx 1 5] ([] : List (Fin 6)) [] := by decide

example : emitted [.h 0,.x 1] ([] : List (Fin 2)) [] ≠
    emitted [.x 1,.h 0] ([] : List (Fin 2)) [] := by decide

-- Each gate word can be empty independently; the other word and the wire
-- grammar retain their positions on opposite sides of the first STOP.
example : emitted [] ([⟨5,by decide⟩] : List (Fin 6)) [.cx 5 0] =
    natBits 6 ++ natBits 5 ++ [true] ++ natBits 5 ++ [false] ++
      natBits 4 ++ natBits 5 ++ natBits 0 ++ natBits 5 := by decide

example : emitted [.cx 0 5] ([] : List (Fin 6)) [] =
    natBits 6 ++ natBits 4 ++ natBits 0 ++ natBits 5 ++ natBits 5 ++
      [false] ++ natBits 5 := by decide

-- The supplied monadic sink is actually invoked. A rejecting first write
-- propagates failure even for arbitrary words; it cannot return initial.
example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) :
    foldConfigM (M:=Option) (fun (_ : Unit) (_ : Bits) => none) () W ws V = none := rfl

end Tests.CouplingCPConfigStream
