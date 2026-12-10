import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketProgram
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormScalarArithmeticContracts
open QuantumAlgorithmResearch.MultivarNorm

-- Full independent contracts retain raw integer equality, trace identity and old bills.
def ExpectedG117 : Prop := ∀ (c : ℚ × ℚ) (N : ℕ),
  let W := 64+48*((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight c.1).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight c.2).size+N.size)
  let r := binomialScalarPacketComputed c N
  r.1 = (binomialRationalPacketDivided c N).1 ∧
  r.2.2 = (binomialRationalPacketDivided c N).2 ∧ r.2.1 ≤ binomialScalarOpGateCap W

example : ExpectedG117 := binomial_scalar_packet_computed

def ExpectedG118 : Prop := ∀ (p : BinomialParameterValues) (M : ℕ),
  let r := binomialProgramComputed p M
  r.1 = (binomialProgramFromParameters p M).1 ∧
  r.2.2 = (binomialProgramFromParameters p M).2 ∧
  r.2.1 ≤ binomialProgramOpGateCap p.heightBits M.size

example : ExpectedG118 := binomial_program_computed

def ExpectedG119 : Prop :=
  (∀ (d z : ℚ × ℚ) (τ η : ℚ),
    let r := binomialTargetPacketArithmetic d z τ η
    r.1 = (binomialTargetPacketParametersComputed d z τ η).1 ∧
    r.2.2 = (binomialTargetPacketParametersComputed d z τ η).2 ∧
    r.2.1 ≤ binomialProgramOpGateCap (1454+492*binomialTargetInputBits d z τ η)
      (5+2*binomialTargetInputBits d z τ η)) ∧
  (∀ (d z : ℚ × ℚ) (τ η : ℚ), 0 < τ →
    0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z →
    let r := binomialTargetPacketArithmetic d z τ η
    r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2.1+r.2.2.2.2.2.1+
      r.2.2.2.2.2.2.1+r.2.2.2.2.2.2.2.1+r.2.2.2.2.2.2.2.2 ≤
        binomialArithmeticTotalGateCap (binomialTargetInputBits d z τ η))

example : ExpectedG119 := ⟨binomial_target_arithmetic,binomial_target_packet_arithmetic_work⟩

#print axioms binomial_int_mul_bits
#print axioms binomial_int_add_bits
#print axioms binomial_int_sub_bits
#print axioms binomial_scalar_assembly_computed
#print axioms binomial_scalar_packet_computed
#print axioms binomial_grades_computed
#print axioms binomial_program_computed
#print axioms binomial_target_arithmetic
#print axioms binomial_target_packet_arithmetic_work
#print axioms binomial_packet_arithmetic_target_resources
#print axioms binomial_precision_grid_height_bits

end Tests.MultivarNormScalarArithmeticContracts
