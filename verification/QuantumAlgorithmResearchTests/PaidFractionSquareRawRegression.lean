import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSquareRaw
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionSquareRaw.program
      (TM2.init (.inr 0) (RedundantGridTable.encode x).reverse)
      ⟨none, default, Function.update (fun _ => []) (.inl .output)
        (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x)).reverse⟩
      (PaidFractionSquare.budget x + (RedundantGridTable.encode x).length ^ 2 +
        3 * (RedundantGridTable.encode x).length + 3 + 1) :=
  PaidFractionSquareRaw.source_exec x

example :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
      ∀ x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,
        Runs M (RedundantGridTable.encode x)
          (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x))
          (coef * (1 + (RedundantGridTable.encode x).length) ^ 3)
          (coef * (1 + (RedundantGridTable.encode x).length) ^ 3) :=
  PaidFractionSquareRaw.raw_square

example : Fintype PaidFractionSquareRaw.Slot := inferInstance
example : Fintype PaidFractionSquareRaw.Label := inferInstance
example : Fintype PaidFractionSquareRaw.Local := inferInstance

-- The actual cleanup consumes a nonpalindromic source and preserves the output.
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidFractionSquareRaw.program 5
      ⟨some (.drain 0), default,
        Function.update (Function.update (fun _ => []) (.inr 0) [true, false, false])
          (.inl .output) [false, true]⟩).map
      (fun c => (c.l, c.stk (.inr 0), c.stk (.inl .output), c.stk (.inr 1), c.stk (.inr 2))) =
      some (none, [], [false, true], [], []) := rfl

example :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock PaidFractionSquareRaw.program 5
      ⟨some (.drain 0), default,
        Function.update (Function.update (fun _ => []) (.inr 0) [true, false, false])
          (.inl .output) [false, true]⟩ = 22 := rfl

-- No sign normalization is used; this is a valid negative denominator codec.
example :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionSquareRaw.program
      (TM2.init PaidFractionSquareRaw.sourceSlot
        (RedundantGridTable.encode (⟨(0, 1), (0, 3), by
          norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]⟩ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)).reverse)
      ⟨none, default, Function.update (fun _ => []) PaidFractionSquareRaw.outputSlot
        (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul
          (⟨(0, 1), (0, 3), by norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]⟩ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
          (⟨(0, 1), (0, 3), by norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]⟩ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac))).reverse⟩
      (PaidFractionSquareRaw.budget
        (⟨(0, 1), (0, 3), by norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]⟩ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)) :=
  PaidFractionSquareRaw.source_exec _
