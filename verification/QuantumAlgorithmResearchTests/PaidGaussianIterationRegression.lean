import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianIteration
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- All original codecs use one fixed square machine without a body premise.
example : ∃ (q H : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < H ∧
    ∀ z : RedundantCayley.Gaussian,
      Runs M (GaussianCodec.encode z) (GaussianCodec.encode (RedundantCayley.square z))
        (H * (1 + (GaussianCodec.encode z).length) ^ 6)
        (H * (1 + (GaussianCodec.encode z).length) ^ 6) :=
  PaidGaussianSquareResources.raw_square

-- The runtime count is actual tape data; every initial original representation
-- is retained at count zero and receives the original square at later counts.
example : ∃ (q H C : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < H ∧ 0 < C ∧
    ∀ (n : ℕ) (z : RedundantCayley.Gaussian),
      Runs M (natBits n ++ framed (GaussianCodec.encode z))
        (GaussianCodec.encode (RedundantCayley.loop z n))
        (C * (GaussianIterationSize.sizeBase H (GaussianCodec.encode z).length n) ^ 2)
        (C * (GaussianIterationSize.sizeBase H (GaussianCodec.encode z).length n) ^ 2) :=
  PaidGaussianIteration.raw_iterates_from_codec

example (z : RedundantCayley.Gaussian) :
    RedundantCayley.PairBound (GaussianCodec.encode z).length z := GaussianCodec.encode_bound z

private def half : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)

-- Original zero keeps both redundant numerator coordinates, and the original
-- add(xy,xy) denominator differs from a rationally equal mul(2,xy).
example : (RedundantCayley.square (half, half)).1.num = (4, 4) := rfl
example : (RedundantCayley.square (half, half)).1.den = (16, 0) := rfl
example : (RedundantCayley.square (half, half)).2.num = (8, 0) := rfl
example : (RedundantCayley.square (half, half)).2.den = (16, 0) := rfl
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul half half)).den = (4, 0) := rfl

-- Signed denominator data are legal and are bounded without normalization.
private def signed : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(3, 3), (0, 2), by decide⟩
example : RedundantCayley.PairBound (GaussianCodec.encode (signed, half)).length (signed, half) :=
  GaussianCodec.encode_bound (signed, half)
