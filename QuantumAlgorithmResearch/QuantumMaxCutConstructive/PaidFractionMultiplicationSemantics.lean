import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplication
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionFullPipeline
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidPairMultiplication
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
/-! Semantic output bridges for the paid unreduced fraction multiplier.

The multiplier's physical output is a canonical eight-field tape.  These
lemmas identify that tape with the redundant `Frac.mul` representation and
with the exact reversed input expected by the paid addition pipeline.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplication
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

 theorem output_encode_mul (x y : Frac) :
    output x.num.1 x.num.2 x.den.1 x.den.2
      y.num.1 y.num.2 y.den.1 y.den.2 =
      RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x y) := by
  simp [output, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.output, RedundantGridTable.encode,
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul, List.append_assoc]

theorem output_pair_add_input (x₁ y₁ x₂ y₂ : Frac) :
    PaidFractionAdditionFullPipeline.inputOfFractions
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x₁ y₁)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x₂ y₂) =
      (output x₁.num.1 x₁.num.2 x₁.den.1 x₁.den.2
        y₁.num.1 y₁.num.2 y₁.den.1 y₁.den.2 ++
       output x₂.num.1 x₂.num.2 x₂.den.1 x₂.den.2
        y₂.num.1 y₂.num.2 y₂.den.1 y₂.den.2).reverse := by
  simp [PaidFractionAdditionFullPipeline.inputOfFractions,
    RedundantGridTable.encode, output_encode_mul, List.append_assoc]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplication
