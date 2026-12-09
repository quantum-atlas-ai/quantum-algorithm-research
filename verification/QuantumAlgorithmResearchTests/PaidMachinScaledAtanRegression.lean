import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinScaledAtan
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

-- One fixed composed machine begins with the sole binary count and ends on
-- the exact original left-scaled atan fields; both bridges are in its budget.
example (base : ℕ) (hb : 0 < base) (b : ℕ) (hbase : base ≤ 2 ^ b) (scale : ℕ) :
    ∃ (r coef C : ℕ) (N : TM0.Machine Symbol (Fin (r + 1))), 0 < coef ∧ 0 < C ∧
      ∀ n : ℕ, Runs N (natBits n)
        (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat scale)
          (RedundantCayley.atan (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat base)) n)))
        (C * (PaidMachinAtan.polynomialBudget base coef b n +
          (1 + (8 * MachinStateSize.accBound b n + 12)) ^ 2 +
          (1 + (8 * MachinStateSize.accBound b n + 12) +
            (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat scale)).length) ^ 3 + 2))
        (C * (PaidMachinAtan.polynomialBudget base coef b n +
          (1 + (8 * MachinStateSize.accBound b n + 12)) ^ 2 +
          (1 + (8 * MachinStateSize.accBound b n + 12) +
            (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat scale)).length) ^ 3 + 2)) :=
  PaidMachinScaledAtan.raw_scaled base hb b hbase scale

example {base b scale n coef coef' : ℕ} (hcoef : coef ≤ coef') :
    PaidMachinScaledAtan.sizeBudget base coef b scale n ≤
      PaidMachinScaledAtan.sizeBudget base coef' b scale n :=
  PaidMachinScaledAtan.sizeBudget_mono_coef hcoef

example (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (scale : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat scale) = Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat scale) x :=
  PaidMachinScaledAtan.mul_ofNat_comm x scale

-- Exact commutation also preserves a negative redundant denominator.
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (⟨(2, 3), (1, 4), by decide⟩ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 16) =
    (⟨(32, 48), (1, 4), by decide⟩ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := rfl

example : (PaidMachinScaledAtan.scaled 5 16 2).num = (6000, 80) ∧
    (PaidMachinScaledAtan.scaled 5 16 2).den = (1875, 0) := ⟨rfl, rfl⟩

-- Scaling by zero retains the original denominator instead of normalizing.
example : (PaidMachinScaledAtan.scaled 5 0 2).num = (0, 0) ∧
    (PaidMachinScaledAtan.scaled 5 0 2).den = (1875, 0) := ⟨rfl, rfl⟩

example : PaidMachinScaledAtan.scaled 239 4 0 = Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0 := rfl
