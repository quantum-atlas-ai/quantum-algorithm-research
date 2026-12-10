import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedGateFrontend
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open FiniteAlgorithmContract PaidFixedGateFrontend

-- The entire width/count/fuel preparation starts at the compiler's literal
-- reversed input initialization, not at precomputed auxiliary stacks.
example (n : ℕ) (input : Bits) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidFixedGateFrontend.program ticks (TM2.init Slot.binary (decoderInput n input).reverse) =
        some ⟨none, ⟨(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []).var, none⟩, PaidFixedGateFrontend.store (prepared n input)⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock PaidFixedGateFrontend.program ticks (TM2.init Slot.binary (decoderInput n input).reverse) ≤
        2000 * (1 + n + input.length) ^ 3 := complete_init n input

-- Width is big endian for comparison; count is little endian for decrement.
-- Original canonical word bits and actual character-fuel are physically made.
example (n count : ℕ) (rest : Bits) : prepared n (natBits count ++ rest) =
    {reader := rest, width := n.bits.reverse, count := count.bits,
      original := (natBits count ++ rest).reverse, fuel := List.replicate (natBits count ++ rest).length true} :=
  prepared_success n count rest
example (n : ℕ) (input : Bits) : (prepared n input).reader.length ≤ (prepared n input).fuel.length :=
  prepared_reader_fuel n input

-- Actual execution reaches precisely these values after the paid calls.
example : (prepared 2 (natBits 6 ++ [false])).width = [true, false] ∧
    (prepared 2 (natBits 6 ++ [false])).count = [false, true, true] ∧
    (prepared 2 (natBits 6 ++ [false])).reader = [false] := by decide +kernel

-- Noncanonical zero count payload is rejected even though its numeric value
-- could be represented by the empty internal counter.
example : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult [true, false, false] []).var.1 = false := by decide +kernel
example : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult [true] []).var.1 = false := by decide +kernel

-- The original source run actually returns the failed count-header flag.
example : ∃ ticks last,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidFixedGateFrontend.program ticks (TM2.init Slot.binary (decoderInput 0 [true, false, false]).reverse) =
      some last ∧ last.l = none ∧ last.var.checked.1 = false ∧
      last.stk .original = [false, false, true] := by
  obtain ⟨ticks, hr, _⟩ := complete_init 0 [true, false, false]
  refine ⟨ticks, _, hr, rfl, ?_, rfl⟩
  decide +kernel
