import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianSquareSource
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The only physical input is the eight original canonical natural fields.
example (z : RedundantCayley.Gaussian) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidGaussianSquareSource.program
  (TM2.init PaidGaussianSquareSource.inputSlot (GaussianCodec.encode z).reverse)
  ⟨none,default,PaidGaussianSquareSource.finalState z⟩
  (PaidGaussianSquareSource.budget z) := PaidGaussianSquareSource.source_exec z
example (z : RedundantCayley.Gaussian) :
 PaidGaussianSquareSource.finalState z PaidGaussianSquareSource.outputSlot =
  (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.1 z.1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.2 z.2)) ++
   RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.1 z.2) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.1 z.2))).reverse :=
 PaidGaussianSquareSource.output z
example {b : ℕ} {z : RedundantCayley.Gaussian} (h : RedundantCayley.PairBound b z) :
 PaidGaussianSquareSource.budget z ≤ PaidGaussianSquareSource.inputBudget b :=
 PaidGaussianSquareSource.budget_bound h
example (b : ℕ) :
 PaidGaussianSquareSource.inputBudget b ≤ 10000000000000000*(1+b)^3 :=
 PaidGaussianSquareSource.inputBudget_cubic b
example (z : RedundantCayley.Gaussian) :
 PaidGaussianSquareSource.budget z ≤ 10000000000000000*(1+(GaussianCodec.encode z).length)^3 :=
 (PaidGaussianSquareSource.budget_bound (GaussianCodec.encode_bound z)).trans
  (PaidGaussianSquareSource.inputBudget_cubic _)

-- Value-equivalent formulas have different original redundant fields.
private def half : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac :=
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)
private def sample : RedundantCayley.Gaussian := (half,half)
example : (RedundantCayley.square sample).1.num = (4,4) := rfl
example : (RedundantCayley.square sample).1.den = (16,0) := rfl
example : (RedundantCayley.square sample).2.num = (8,0) := rfl
example : (RedundantCayley.square sample).2.den = (16,0) := rfl
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)
 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul half half)).den = (4,0) := rfl
example : PaidGaussianSquareSource.inputSlot ≠ PaidGaussianSquareSource.outputSlot := by decide
