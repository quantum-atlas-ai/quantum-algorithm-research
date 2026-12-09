import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyInitResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

-- Complete literal entry: no angle, power, fractions, execution or workspace
-- is provided as an input premise. Both original fractions are returned.
example : ∃ (states D K H C : ℕ) (M : TM0.Machine Symbol (Fin (states + 1))),
    0 < D ∧ 0 < K ∧ 0 < H ∧ 0 < C ∧ ∀ q r t d : ℕ,
      Runs M (natBits q ++ (natBits r ++ (natBits t ++ natBits d)))
        (GaussianCodec.encode (RedundantCayley.init
          (RedundantCayley.smallAngle q ((r : ℤ) - t) d) d))
        (C * PaidCayleyInitResources.sizeBudget D K H q r t d)
        (C * PaidCayleyInitResources.sizeBudget D K H q r t d) :=
  PaidCayleyInitResources.raw_init

example {b : ℕ} {z : RedundantCayley.Gaussian} (h : RedundantCayley.PairBound b z) :
    (GaussianCodec.encode z).length ≤ 16 * b + 24 := GaussianCodec.encode_length h

example (q r t d : ℕ) : CayleyInitData.model q r t d =
    (CayleyInitData.realValue q r t d, CayleyInitData.imagValue q r t d) :=
  CayleyInitData.model_eq q r t d

-- Even zero input/precision preserves the original redundant unit fields.
example : (RedundantCayley.init (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0) 0).1.num = (16, 0) ∧
    (RedundantCayley.init (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0) 0).1.den = (16, 0) := ⟨rfl, rfl⟩

example : (RedundantCayley.init (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0) 0).2.den = (8, 0) := rfl

example (q r t d : ℕ) : (GaussianCodec.encode (CayleyInitData.model q r t d)).length ≤
    CayleyInitData.width q r t d := (CayleyInitData.codec_lengths q r t d).2.2.2.2.2.2.2.2
