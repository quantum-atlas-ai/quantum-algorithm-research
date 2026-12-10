import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyNumerators
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidCayleyNumerators.program (PaidCayleyNumerators.initial t)
      ⟨none, default, PaidCayleyNumerators.finalState t⟩ (PaidCayleyNumerators.budget t) :=
  PaidCayleyNumerators.source_exec t

example (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidCayleyNumerators.finalState t PaidCayleyNumerators.denSlot =
      (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul t t))).reverse :=
  PaidCayleyNumerators.den_output t
example (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidCayleyNumerators.finalState t PaidCayleyNumerators.realNumSlot =
      (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul t t))).reverse :=
  PaidCayleyNumerators.realNum_output t
example (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidCayleyNumerators.finalState t PaidCayleyNumerators.imagNumSlot =
      (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2) t)).reverse :=
  PaidCayleyNumerators.imagNum_output t

example {b : ℕ} {t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac} (ht : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b t) :
    PaidCayleyNumerators.budget t ≤ PaidCayleyNumerators.sizeBudget b := PaidCayleyNumerators.budget_bound ht
example {b : ℕ} {t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac} (ht : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b t) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (2 * b + 3) (PaidCayleyNumerators.den t) := PaidCayleyNumerators.den_bound ht
example {b : ℕ} {t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac} (ht : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b t) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (2 * b + 3) (PaidCayleyNumerators.realNum t) := PaidCayleyNumerators.realNum_bound ht
example {b : ℕ} {t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac} (ht : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b t) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (b + 2) (PaidCayleyNumerators.imagNum t) := PaidCayleyNumerators.imagNum_bound ht

-- Equal rational values do not justify replacing the original stored fields.
private def half : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)
example : (PaidCayleyNumerators.den half).num = (5, 0) := rfl
example : (PaidCayleyNumerators.den half).den = (4, 0) := rfl
example : (PaidCayleyNumerators.realNum half).num = (4, 1) := rfl
example : (PaidCayleyNumerators.imagNum half).num = (2, 0) := rfl
example : (PaidCayleyNumerators.imagNum half).den = (2, 0) := rfl
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add half half).den = (4, 0) := rfl
example : (PaidCayleyNumerators.realNum (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)).num = (1, 1) := rfl

example : PaidCayleyNumerators.denSlot ≠ PaidCayleyNumerators.realNumSlot ∧
    PaidCayleyNumerators.denSlot ≠ PaidCayleyNumerators.imagNumSlot ∧
    PaidCayleyNumerators.realNumSlot ≠ PaidCayleyNumerators.imagNumSlot ∧
    PaidCayleyNumerators.denSlot ≠ PaidCayleyNumerators.inputSlot ∧
    PaidCayleyNumerators.realNumSlot ≠ PaidCayleyNumerators.inputSlot ∧
    PaidCayleyNumerators.imagNumSlot ≠ PaidCayleyNumerators.inputSlot := by decide
