import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCanonicalIntegerDifference
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Canonical ofInt fields from the sole original two natural codecs.
example : ∃ (q coef : ℕ) (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q + 1))), 0 < coef ∧
    ∀ r t : ℕ, Runs M (natBits r ++ natBits t)
      (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt ((r : ℤ) - t)))
      (coef * (1 + (natBits r ++ natBits t).length) ^ 2)
      (coef * (1 + (natBits r ++ natBits t).length) ^ 2) :=
  PaidCanonicalIntegerDifference.raw_difference

example (r t : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidCanonicalIntegerDifference.program
      (TM2.init PaidCanonicalIntegerDifference.rawSlot (natBits r ++ natBits t).reverse)
      ⟨none, default, Function.update (fun _ => []) PaidCanonicalIntegerDifference.outputSlot
        (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt ((r : ℤ) - t))).reverse⟩
      (PaidCanonicalIntegerDifference.budget r t) := PaidCanonicalIntegerDifference.source_exec r t

example : PaidCanonicalIntegerDifference.format (2 - 5 : ℤ) =
    natBits 0 ++ natBits 3 ++ natBits 1 ++ natBits 0 := rfl
example : PaidCanonicalIntegerDifference.format (5 - 2 : ℤ) =
    natBits 3 ++ natBits 0 ++ natBits 1 ++ natBits 0 := rfl
example : PaidCanonicalIntegerDifference.format (5 - 5 : ℤ) =
    natBits 0 ++ natBits 0 ++ natBits 1 ++ natBits 0 := rfl
example : PaidCanonicalIntegerDifference.format (0 - 0 : ℤ) =
    natBits 0 ++ natBits 0 ++ natBits 1 ++ natBits 0 := rfl
example : PaidCanonicalIntegerDifference.format (0 - 3 : ℤ) =
    natBits 0 ++ natBits 3 ++ natBits 1 ++ natBits 0 := rfl
