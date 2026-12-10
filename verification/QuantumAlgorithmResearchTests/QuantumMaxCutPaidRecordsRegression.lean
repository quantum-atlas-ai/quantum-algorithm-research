import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedGateRecords
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false

open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedGateRecords

-- The composed reader rejects the short noncanonical payload that the raw
-- range checker alone accepts, and distinguishes CNOT 7 from overflow 15.
example : (CheckedTag.result [true, false, false]).var.2.1 = false := by decide
example : (CheckedTag.result (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 7)).var.2.1 = true := by decide
example : (CheckedTag.result (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 15)).var.2.1 = false := by decide

-- Literal same-run clock target over all input bytes, including malformed
-- fields. No number decoded from the input is used as the time bound.
example (input : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (v : CheckedTag.Local) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun CheckedTag.program ticks
        ⟨some (.read .unary), v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple input [] []⟩ =
          some (CheckedTag.result input) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock CheckedTag.program ticks
        ⟨some (.read .unary), v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple input [] []⟩ ≤
        120 * (1 + input.length) ^ 2 := CheckedTag.complete input v

example (tag : Fin 8) (rest : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (v : CheckedTag.Local) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun CheckedTag.program ticks
        ⟨some (.read .unary), v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits tag.val ++ rest) [] []⟩ =
        some ⟨none, ((true, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField tag.val.bits none), (true, tag, none)),
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple rest [] []⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock CheckedTag.program ticks
        ⟨some (.read .unary), v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits tag.val ++ rest) [] []⟩ ≤
        120 * (1 + (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits tag.val ++ rest).length) ^ 2 :=
  CheckedTag.canonical_execution tag rest v

-- CNOT requires two distinct in-range wires. The one-qubit reserved field
-- is zero even when a nonzero value would name an in-range wire.
example : WireCheck.validBits 7 (2 : ℕ).bits.reverse [] (1 : ℕ).bits.reverse = true := by decide
example : WireCheck.validBits 7 (2 : ℕ).bits.reverse [] [] = false := by decide
example : WireCheck.validBits 7 (2 : ℕ).bits.reverse [] (2 : ℕ).bits.reverse = false := by decide
example : WireCheck.validBits 0 (2 : ℕ).bits.reverse [] (1 : ℕ).bits.reverse = false := by decide
example : WireCheck.validBits 0 [] [] [] = false := by decide

example (n first second : ℕ) (v : WireCheck.Local) :
    ∃ ticks last,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun WireCheck.program ticks
        ⟨some (.compare .first .start), v,
          WireCheck.store n.bits.reverse first.bits.reverse second.bits.reverse [] [] []⟩ =
            some last ∧
      last.l = none ∧
      (last.var.valid = true ↔ first < n ∧
        (if v.tag.val = 7 then second < n ∧ first ≠ second else second = 0)) ∧
      last.stk = WireCheck.store n.bits.reverse first.bits.reverse second.bits.reverse [] [] [] ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock WireCheck.program ticks
        ⟨some (.compare .first .start), v,
          WireCheck.store n.bits.reverse first.bits.reverse second.bits.reverse [] [] []⟩ ≤
        400 * (1 + n.bits.length + first.bits.length + second.bits.length) ^ 2 :=
  WireCheck.canonical_execution n first second v
