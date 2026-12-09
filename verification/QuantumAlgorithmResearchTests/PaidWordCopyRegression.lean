import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example (word : Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidWordCopy.program
    ⟨some (.copy .emit), default, PaidWordCopy.state word.reverse [] []⟩
    ⟨none, default, PaidWordCopy.state word.reverse [] word.reverse⟩
    (7 * word.length ^ 2 + 17 * word.length + 11) := PaidWordCopy.source_exec word

example (word : Bits) : PaidWordCopy.budget word ≤ 100 * (1 + word.length) ^ 2 :=
  PaidWordCopy.budget_bound word

example : PaidWordCopy.finalState [true, false, false] PaidWordCopy.sourceSlot = [false, false, true] ∧
    PaidWordCopy.finalState [true, false, false] PaidWordCopy.outputSlot = [false, false, true] := ⟨rfl, rfl⟩

example : PaidWordCopy.budget [] = 11 := rfl
