import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianProductResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.GaussianProductResourcesRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational RedundantCayley
-- A single fixed actual machine accepts the original sixteen natural fields.
-- No product, parsed banks or subroutine run is provided at entry.
example : ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ z w : Gaussian,Runs M (GaussianCodec.encode z++GaussianCodec.encode w)
  (GaussianCodec.encode (SchmidtWedgeData.product z w))
  (coef*(1+(GaussianCodec.encode z++GaussianCodec.encode w).length)^6)
  (coef*(1+(GaussianCodec.encode z++GaussianCodec.encode w).length)^6) := GaussianProductResources.raw_product
example (z w : Gaussian) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution GaussianProductResources.program (GaussianProductResources.initial z w)
  ⟨none,default,GaussianProductResources.finalState z w⟩ (GaussianProductResources.budget z w) :=
 GaussianProductResources.source_exec z w
example (z w : Gaussian) : GaussianProductResources.finalState z w GaussianProductResources.outputSlot=
 (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.1 w.1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.2 w.2))++
  RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.1 w.2) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.2 w.1))).reverse := GaussianProductResources.output z w
example (z w : Gaussian) : GaussianProductResources.budget z w ≤
 GaussianProductResources.sourceCoefficient*(1+(SchmidtWedgeData.productInput z w).length)^3 :=
 GaussianProductResources.budget_bound z w
-- This public envelope is consumed by the later actual matrix wedge as well.
example {K : Type} [Fintype K] (input output : Bits) (B D : ℕ)
 (ho:output.length ≤ 160*input.length+200) (hb:B ≤ D*(1+input.length)^3) :
 PaidResidualCompiler.rawBudget (K:=K) input output B ≤
 GaussianProductResources.rawCoefficient (Fintype.card K) D*(1+input.length)^6 :=
 GaussianProductResources.residual_budget_bound input output B D ho hb
end QuantumAlgorithmResearchTests.GaussianProductResourcesRegression
