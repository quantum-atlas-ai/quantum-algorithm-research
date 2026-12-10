import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinAtan
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The sole runtime input is the count: no initial state, power, sign, atan
-- accumulator or generated framing header is a caller-provided argument.
example (base : ℕ) (hb : 0 < base) :
    ∃ (r coef C : ℕ) (N : TM0.Machine Symbol (Fin (r + 1))), 0 < coef ∧ 0 < C ∧
      ∀ n : ℕ, Runs N (natBits n)
        (RedundantGridTable.encode (RedundantCayley.atan
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat base)) n))
        (C * PaidMachinAtan.runBudget base hb coef n)
        (C * PaidMachinAtan.runBudget base hb coef n) :=
  PaidMachinAtan.raw_atan base hb

example (base : ℕ) (hb : 0 < base) :
    ∃ (r coef C : ℕ) (N : TM0.Machine Symbol (Fin (r + 1))), 0 < coef ∧ 0 < C ∧
      ∀ b n : ℕ, base ≤ 2 ^ b →
        Runs N (natBits n)
          (RedundantGridTable.encode (RedundantCayley.atan
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat base)) n))
          (C * PaidMachinAtan.polynomialBudget base coef b n)
          (C * PaidMachinAtan.polynomialBudget base coef b n) :=
  PaidMachinAtan.bounded_atan base hb

example : ∃ (r coef C : ℕ) (N : TM0.Machine Symbol (Fin (r + 1))), 0 < coef ∧ 0 < C ∧
    ∀ n : ℕ, Runs N (natBits n)
      (RedundantGridTable.encode (RedundantCayley.atan
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 5)) n))
      (C * PaidMachinAtan.polynomialBudget 5 coef 3 n)
      (C * PaidMachinAtan.polynomialBudget 5 coef 3 n) := by
  obtain ⟨r, coef, C, N, hc, hC, hN⟩ := PaidMachinAtan.bounded_atan 5 (by decide)
  exact ⟨r, coef, C, N, hc, hC, fun n => hN 3 n (by decide)⟩

example : ∃ (r coef C : ℕ) (N : TM0.Machine Symbol (Fin (r + 1))), 0 < coef ∧ 0 < C ∧
    ∀ n : ℕ, Runs N (natBits n)
      (RedundantGridTable.encode (RedundantCayley.atan
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 239)) n))
      (C * PaidMachinAtan.polynomialBudget 239 coef 8 n)
      (C * PaidMachinAtan.polynomialBudget 239 coef 8 n) := by
  obtain ⟨r, coef, C, N, hc, hC, hN⟩ := PaidMachinAtan.bounded_atan 239 (by decide)
  exact ⟨r, coef, C, N, hc, hC, fun n => hN 8 n (by decide)⟩

-- Both zero-count output and the nonnormalized two-term output are exact.
example : RedundantGridTable.encode (RedundantCayley.atan
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 5)) 0) =
    natBits 0 ++ natBits 0 ++ natBits 1 ++ natBits 0 := rfl
example : RedundantGridTable.encode (RedundantCayley.atan
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 5)) 2) =
    natBits 375 ++ natBits 5 ++ natBits 1875 ++ natBits 0 := rfl
