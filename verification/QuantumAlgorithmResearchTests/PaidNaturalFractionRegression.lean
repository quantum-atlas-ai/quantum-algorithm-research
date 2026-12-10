import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalFraction
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- One machine per fixed scale, before every runtime field. No scaled natural
-- value or denominator fields are supplied as part of the input.
example (scale : ℕ) :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
      ∀ n : ℕ, Runs M (natBits n)
        (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (scale * n)))
        (coef * (1 + (natBits n).length) ^ 3)
        (coef * (1 + (natBits n).length) ^ 3) :=
  PaidNaturalFraction.raw_scaled scale

-- This is the exact denominator object in the original smallAngle formula.
-- It does not claim to produce the numerator or the complete angle.
example :
    ∃ (r coef : ℕ) (M : TM0.Machine Symbol (Fin (r + 1))), 0 < coef ∧
      ∀ q : ℕ, Runs M (natBits q)
        (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (8 * q)))
        (coef * (1 + (natBits q).length) ^ 3)
        (coef * (1 + (natBits q).length) ^ 3) := PaidNaturalFraction.raw_scaled 8

example (scale n : ℕ) : natBits (n * scale) ++ natBits 0 ++ natBits 1 ++ natBits 0 =
    RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (scale * n)) := by
  simpa only [PaidNaturalFraction.tailFields, List.append_assoc] using
    PaidNaturalFraction.output_eq scale n

example : natBits (7 * 8) ++ PaidNaturalFraction.tailFields =
    natBits 56 ++ natBits 0 ++ natBits 1 ++ natBits 0 := rfl

example (n : ℕ) :
    RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (0 * n)) =
      natBits 0 ++ natBits 0 ++ natBits 1 ++ natBits 0 := by
  simp only [Nat.zero_mul]
  rfl

example (scale : ℕ) :
    RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (scale * 0)) =
      natBits 0 ++ natBits 0 ++ natBits 1 ++ natBits 0 := by
  simp only [Nat.mul_zero]
  rfl
