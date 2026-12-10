import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyPowerOfTwo
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The literal Cayley denominator is computed from the sole count input.
-- Neither a power word, a unary count nor a length header is supplied.
example : ∃ (q coef : ℕ) (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q + 1))), 0 < coef ∧
    ∀ d : ℕ, Runs M (natBits d) (natBits (2 * 2 ^ d))
      (coef * (d + 4) ^ 3) (coef * (d + 4) ^ 3) :=
  PaidCayleyPowerOfTwo.raw_denominator

example (d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidCayleyPowerOfTwo.program
      (TM2.init PaidCayleyPowerOfTwo.rawSlot (natBits d).reverse)
      ⟨none, default, Function.update (fun _ => []) PaidCayleyPowerOfTwo.outputSlot
        (natBits (2 * 2 ^ d)).reverse⟩ (PaidCayleyPowerOfTwo.budget d) :=
  PaidCayleyPowerOfTwo.source_exec d

example (d : ℕ) : (natBits (2 * 2 ^ d)).length = 2 * d + 5 :=
  PaidCayleyPowerOfTwo.natBits_denominator_length d

example (counter : Bits) (v : PaidCayleyPowerOfTwo.Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock PaidCayleyPowerOfTwo.program 1
      ⟨some .seed, v, PaidCayleyPowerOfTwo.state [] [] counter [] [] [] []⟩ = 12 := rfl

-- Zero repetitions still run decrement/cleanup and emit the fixed seed 2.
example : PaidCayleyPowerOfTwo.budget 0 = 3834 := rfl
example : (PaidCayleyPowerOfTwo.denominator 0).bits = [false, true] := rfl
example : (PaidCayleyPowerOfTwo.denominator 1).bits = [false, false, true] := rfl
example : (PaidCayleyPowerOfTwo.denominator 2).bits = [false, false, false, true] := rfl
example : (PaidCayleyPowerOfTwo.denominator 3).bits = [false, false, false, false, true] := rfl
