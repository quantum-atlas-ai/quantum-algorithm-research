import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSmallAngleResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

-- Only the original q/r/t/d fields are supplied. All machines and positive
-- coefficients precede every input; no intermediate codec or Runs is assumed.
example : ∃ (states D K C : ℕ) (A : TM0.Machine Symbol (Fin (states + 1))),
    0 < D ∧ 0 < K ∧ 0 < C ∧ ∀ q r t d : ℕ,
      Runs A (natBits q ++ (natBits r ++ (natBits t ++ natBits d)))
        (RedundantGridTable.encode (RedundantCayley.smallAngle q ((r : ℤ) - t) d))
        (C * PaidSmallAngleResources.sizeBudget D K q r t d)
        (C * PaidSmallAngleResources.sizeBudget D K q r t d) :=
  PaidSmallAngleResources.raw_angle

example (q r t d : ℕ) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (RedundantCayley.piBudget d + q + r + t + 5)
      (RedundantCayley.smallAngle q ((r : ℤ) - t) d) :=
  PaidSmallAngleResources.angle_bound q r t d

-- The total division's zero output retains the original denominator fields.
private theorem zero_divisor_fields (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℤ) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg x) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt j)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)).num = (0, 0) ∧
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg x) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt j)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)).den = x.den := by
  rcases x with ⟨⟨p, n⟩, ⟨r, s⟩, h⟩
  simp [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.neg]

example (r t d : ℕ) :
    (RedundantCayley.smallAngle 0 ((r : ℤ) - t) d).num = (0, 0) ∧
      (RedundantCayley.smallAngle 0 ((r : ℤ) - t) d).den = (RedundantCayley.pi d).den :=
  zero_divisor_fields (RedundantCayley.pi d) ((r : ℤ) - t)

-- A redundant zero pair cannot replace the canonical integer difference.
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt ((5 : ℤ) - 5)).num ≠ (5, 5) := by decide

example : (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt ((0 : ℤ) - 3)).num = (0, 3) := rfl

example : (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt ((3 : ℤ) - 0)).num = (3, 0) := rfl
