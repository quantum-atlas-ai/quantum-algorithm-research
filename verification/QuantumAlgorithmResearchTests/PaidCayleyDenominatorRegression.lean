import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyDenominator
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The final consumer exposes the original Cayley denominator, with no supplied
-- power, framing header, fraction codec, execution or scratch-space premise.
example : ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
    ∀ d : ℕ, Runs M (natBits d)
      (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (2 * 2 ^ d)))
      (coef * (d + 4) ^ 3) (coef * (d + 4) ^ 3) :=
  PaidCayleyDenominator.raw_denominator

-- Zero precision emits 2, rather than the unshifted power 1.
example : RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (2 * 2 ^ 0)) =
    natBits 2 ++ natBits 0 ++ natBits 1 ++ natBits 0 := rfl

example : RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (2 * 2 ^ 3)) =
    natBits 16 ++ natBits 0 ++ natBits 1 ++ natBits 0 := rfl

example (d : ℕ) : 1 + (natBits (2 * 2 ^ d)).length ≤ 2 * (d + 4) := by
  change 1 + (natBits (PaidCayleyPowerOfTwo.denominator d)).length ≤ _
  rw [PaidCayleyPowerOfTwo.natBits_denominator_length]
  omega
