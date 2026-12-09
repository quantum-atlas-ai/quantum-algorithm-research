import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedGateDecoder
import Qatlib.Concepts.NonNormalSpec.ResolventWord.ComplexFourRouteLcu
open Qatlib.Concepts.NonNormalSpec.ResolventWord.Native
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false

open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open FixedGateExecution FiniteAlgorithmContract PaidFixedGateDecoder


-- The decoder does not accept an alternative noncanonical byte representation.
example (n : ℕ) (input : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (word : List (LocalGate n))
    (h : FiniteAlgorithmContract.decodeWord n input = some word) :
    input = FiniteAlgorithmContract.wordBits word := decodeWord_sound n input word h

example (n : ℕ) (input : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    decoderOutput n input =
      if (FiniteAlgorithmContract.decodeWord n input).isSome then true :: input else [false] :=
  decoderOutput_eq_preserved n input

example (n : ℕ) (input : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (word : List (LocalGate n))
    (h : FiniteAlgorithmContract.decodeWord n input = some word) :
    3 * word.length + 1 ≤ input.length := accepted_word_length n input word h

-- The flag and clock below come from the same real finite-stack run. Its
-- success is only that of the list-count field, not whole-word validation.
example (n : ℕ) (input : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (v : Header.Local) :
    ∃ ticks last,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Header.program ticks
        ⟨some .width, v, Header.store (decoderInput n input) [] [] []⟩ = some last ∧
      last.l = none ∧ (last.var.1 = true ↔ readNat input ≠ none) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Header.program ticks
        ⟨some .width, v, Header.store (decoderInput n input) [] [] []⟩ ≤
        100 * (n + input.length + 1) ^ 2 := Header.complete_flag n input v

-- A zero count followed by trailing bits is a readable header but an invalid
-- full word. Noncanonical payload zero is rejected by CheckedNat/readNat.
example : readNat [false, false] = some (0, [false]) := by decide
example : FiniteAlgorithmContract.decodeWord 2 [false, false] = none := by decide
example : readNat [true, false, false] = none := by decide

-- Legal CNOT tag seven and an overflowing payload can share the accumulator
-- value seven. The separate success bit must distinguish them.
example : (GateTag.result [true, true, true]).var.1 = true := rfl
example : (GateTag.result [true, true, true, true]).var.1 = false := rfl
example : (GateTag.result [true, true, true, true]).var.2.1 = 7 := by decide

-- This intentionally passes the small-tag component: its input must have
-- already passed CheckedNat before it is used as a canonical gate field.
example : (GateTag.result [false]).var.1 = true := rfl

example (n : Fin 8) (v : GateTag.Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun GateTag.program (GateTag.ticks n.val.bits.reverse)
      ⟨some .start, v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack n.val.bits.reverse⟩ =
      some ⟨none, (true, n, none), Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack []⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock GateTag.program (GateTag.ticks n.val.bits.reverse)
      ⟨some .start, v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack n.val.bits.reverse⟩ ≤
      60 * (1 + n.val.bits.length) ^ 2 := GateTag.canonical_execution n v

example (n : ℕ) (hn : 8 ≤ n) (v : GateTag.Local) :
    ∃ last,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun GateTag.program (GateTag.ticks n.bits.reverse)
        ⟨some .start, v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack n.bits.reverse⟩ = some last ∧
      last.l = none ∧ last.var.1 = false ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock GateTag.program (GateTag.ticks n.bits.reverse)
        ⟨some .start, v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack n.bits.reverse⟩ ≤
        60 * (1 + n.bits.length) ^ 2 := GateTag.reject_out_of_range n hn v
