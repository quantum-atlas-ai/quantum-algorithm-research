import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedGateRecordParser
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false

open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open PaidFixedGateRecordParser

private def record (tag first second : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits tag ++ Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits first ++ Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits second

-- Exact valid suffixes, reserved fields, CNOT collision, overflow, empty
-- width and incomplete/noncanonical input are all part of the original codec.
example : validatedSuffix 1 (record 0 0 0) = some [] := by decide
example : validatedSuffix 0 (record 0 0 0) = none := by decide
example : validatedSuffix 2 (record 7 0 1 ++ [true, false]) = some [true, false] := by decide
example : validatedSuffix 2 (record 7 1 1) = none := by decide
example : validatedSuffix 2 (record 15 0 1) = none := by decide
example : validatedSuffix 2 (record 0 0 1) = none := by decide
example : validatedSuffix 1 [false, false] = none := by decide
example : validatedSuffix 1 ([true, false, false] ++ record 0 0 0) = none := by decide

-- The bound and complete Option observation refer to one actual execution;
-- cleanup applies equally to accepted and rejected input, with arbitrary
-- initial finite local state. Width production is outside this subroutine.
example (n : ℕ) (input : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (v : Local) :
    ∃ ticks last,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.tag (.read .unary)), v, ready n.bits.reverse input⟩ = some last ∧
      last.l = none ∧
      last.stk .width = n.bits.reverse ∧
      (∀ bank, last.stk (.work bank) = []) ∧
      (if last.var.ok then some (last.stk .reader) else none) = validatedSuffix n input ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        ⟨some (.tag (.read .unary)), v, ready n.bits.reverse input⟩ ≤
        2000 * (1 + n.bits.length + input.length) ^ 2 := complete n input v

example (n : ℕ) (input rest : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits)
    (h : validatedSuffix n input = some rest) : rest.length + 3 ≤ input.length :=
  accepted_suffix_progress n input rest h

-- The theorem connects the deterministic computed outcome to the unchanged
-- codec independently of any asserted relation on the returned suffix.
example (n : ℕ) (input : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    (if (outcome n.bits.reverse input).1 then some (outcome n.bits.reverse input).2 else none) =
      validatedSuffix n input := outcome_observation n input
