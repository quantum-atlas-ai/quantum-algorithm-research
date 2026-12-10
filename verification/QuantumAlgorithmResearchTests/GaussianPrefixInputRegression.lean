import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPrefixInput
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearchTests.GaussianPrefixInputRegression
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
example (z : RedundantCayley.Gaussian) (tail : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidGaussianInput.program
  (TM2.init PaidGaussianInput.rawSlot (GaussianCodec.encode z++tail).reverse)
  ⟨none,default,PaidGaussianInput.state [] tail []
   (RedundantGridTable.encode z.1).reverse (RedundantGridTable.encode z.2).reverse⟩
  (10000*(1+(GaussianCodec.encode z++tail).length)^2) := GaussianPrefixInput.source_exec z tail
example (z : RedundantCayley.Gaussian) :
 GaussianPrefixInput.finalState z [true,false,false] GaussianPrefixInput.readerSlot=[true,false,false] := rfl
example : ([true,false,false]:Bits).reverse≠[true,false,false] := by decide
example (z : RedundantCayley.Gaussian) :
 GaussianPrefixInput.finalState z []=PaidGaussianInput.finalState z := rfl
example (z : RedundantCayley.Gaussian) (tail : Bits) :
 GaussianPrefixInput.finalState z tail PaidGaussianInput.realSlot=(RedundantGridTable.encode z.1).reverse ∧
 GaussianPrefixInput.finalState z tail PaidGaussianInput.imagSlot=(RedundantGridTable.encode z.2).reverse := ⟨rfl,rfl⟩
end QuantumAlgorithmResearchTests.GaussianPrefixInputRegression
