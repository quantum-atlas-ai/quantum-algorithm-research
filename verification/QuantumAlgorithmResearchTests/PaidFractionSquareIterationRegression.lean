import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSquareIteration
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidCanonicalIteration
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- A single finite machine and constants precede the count, size parameter and
-- fraction. Its actual output is the exact unreduced iteration.
example :
    ∃ (r coef C : ℕ) (N : TM0.Machine Symbol (Fin (r + 1))), 0 < coef ∧ 0 < C ∧
      ∀ (b n : ℕ) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac), Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x →
        Runs N (natBits n ++ framed (RedundantGridTable.encode x))
          (RedundantGridTable.encode (((fun y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac =>
            Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul y y)^[n]) x))
          (C * (1 + (2 * n + 24 * b + 38) + n + (8 * ((b + 1) * 4 ^ n) + 13) +
            n * (coef * (8 * ((b + 1) * 4 ^ n) + 13) ^ 3) +
            n * (8 * ((b + 1) * 4 ^ n) + 13)) ^ 2)
          (C * (1 + (2 * n + 24 * b + 38) + n + (8 * ((b + 1) * 4 ^ n) + 13) +
            n * (coef * (8 * ((b + 1) * 4 ^ n) + 13) ^ 3) +
            n * (8 * ((b + 1) * 4 ^ n) + 13)) ^ 2) := by
  have hstep : PaidFractionSquareIteration.step =
      fun y => Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul y y := rfl
  simpa only [PaidFractionSquareIteration.sizeBudget, PaidFractionSquareIteration.widthBound,
    PaidFractionSquareIteration.fieldBound, hstep] using
    PaidFractionSquareIteration.bounded_iterates

example (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (n : ℕ) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (((fun y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac =>
      Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul y y)^[n]) x) = Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x ^ (2 ^ n) :=
  PaidFractionSquareIteration.value_iterate x n

-- These field checks do not normalize redundant zero or change denominators.
example : ((PaidFractionSquareIteration.step^[2]) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 3)).num =
    (81, 0) := rfl
example : ((PaidFractionSquareIteration.step^[2]) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 3)).den =
    (1, 0) := rfl
example : ((PaidFractionSquareIteration.step^[2])
    (⟨(2, 2), (0, 1), by decide⟩ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)).num = (128, 128) := rfl

-- The generic loop keeps time and visited-space charges independent.
example :
    ∃ (r : ℕ) (N : TM0.Machine Symbol (Fin (r + 1))) (C : ℕ), 0 < C ∧
      ∀ n a, Runs N (natBits n ++ framed (natBits a)) (natBits a)
        (C * (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase natBits id (fun _ => 0) n a) ^ 2)
        (C * (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase natBits id (fun x => (natBits x).length) n a) ^ 2) := by
  obtain ⟨r, N, C, hC, hN⟩ := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.uniform_iterates identityMachine
    natBits id (fun _ => 0) (fun x => (natBits x).length) (fun x => identity_runs (natBits x))
  refine ⟨r, N, C, hC, ?_⟩
  intro n a
  simpa only [Function.iterate_id, id_eq] using hN n a
