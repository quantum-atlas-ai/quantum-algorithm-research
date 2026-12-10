import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedSuffix
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example (word input : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidFixedSuffix.program word) (TM2.init 0 input.reverse)
      ⟨none, default, Function.update (fun _ => []) 0 (input ++ word).reverse⟩
      (1 + word.length * (2 * input.length + word.length + 2)) :=
  PaidFixedSuffix.source_exec word input

example : ∃ (q coef : ℕ) (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q + 1))), 0 < coef ∧
    ∀ input : Bits, Runs M input (input ++ [true, false, true])
      (coef * (1 + input.length) ^ 2) (coef * (1 + input.length) ^ 2) :=
  PaidFixedSuffix.raw_append [true, false, true]

-- The live input and fixed suffix have visibly different ends, testing
-- append orientation after the physical pushes onto the reversed input.
example : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (PaidFixedSuffix.program [true, false, true]) 1
    (TM2.init 0 ([false, true] : Bits).reverse)).map (fun c => c.stk 0) =
      some [true, false, true, true, false] := rfl
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidFixedSuffix.program [true, false, true]) 1
    (TM2.init 0 ([false, true] : Bits).reverse) = 28 := rfl
example : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (PaidFixedSuffix.program []) 1
    (TM2.init 0 ([false, true] : Bits).reverse)).map (fun c => c.stk 0) =
      some [true, false] := rfl
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidFixedSuffix.program []) 1
    (TM2.init 0 ([false, true] : Bits).reverse) = 1 := rfl
example : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (PaidFixedSuffix.program [true, false]) 1
    (TM2.init 0 ([] : Bits).reverse)).map (fun c => c.stk 0) = some [false, true] := rfl
