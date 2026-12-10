import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialDivisionProgram
import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialDivisionBudget
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Division
/-! Independent full division/floor/producer contracts, with the positive-divisor premise retained. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormDivisionContracts
open QuantumAlgorithmResearch.MultivarNorm

def ExpectedG98 : Prop := ∀ ds xs : List Bool, 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ds →
  let r := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitDivmod ds xs
  Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue r.quotient = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs/Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ds ∧
  Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue r.remainder = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs%Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ds ∧
  r.quotient.length = xs.length ∧ r.remainder.length ≤ xs.length+ds.length ∧
  r.columns = xs.length ∧ r.gates ≤ 11*xs.length*(xs.length+ds.length)

example : ExpectedG98 := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_divmod

def ExpectedG99 : Prop :=
  (∀ q : ℚ, (binomialRatFloorDivided q).1 = ⌊q⌋₊ ∧
    (binomialRatFloorDivided q).1.size ≤ q.num.natAbs.size ∧
    (binomialRatFloorDivided q).2 ≤ 11*q.num.natAbs.size*(q.num.natAbs.size+q.den.size)) ∧
  (∀ (q : ℚ) (N : ℕ),
    let p := q*(N : ℚ)^2
    let a := p.num.natAbs.size
    let b := p.den.size
    let r := binomialSqrtDownDivided q N
    r.1 = binomialSqrtDownTraced q N ∧
    r.2.1+r.2.2 ≤ 11*a*(a+b)+a*binomialRegisterGateCap a)

example : ExpectedG99 := ⟨binomial_rat_floor_divided,binomial_sqrt_down_divided⟩

def ExpectedG100 : Prop := ∀ (d z : ℚ × ℚ) (τ η : ℚ),
  let r := binomialTargetPacketDivided d z τ η
  r.1 = (binomialTargetPacketRegisters d z τ η).1 ∧
  r.2.2 = (binomialTargetPacketRegisters d z τ η).2 ∧
  (binomialTargetPacketRegisters d z τ η).2 ≤ r.2.1+r.2.2

example : ExpectedG100 := binomial_target_divided

#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_subtract
#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_divmod
#print axioms binomial_rat_floor_divided
#print axioms binomial_sqrt_down_divided
#print axioms binomial_sqrt_down_divided_value
#print axioms binomial_target_divided
#print axioms binomial_divided_target_resources

end Tests.MultivarNormDivisionContracts

namespace Tests.MultivarNormDivisionContracts
open QuantumAlgorithmResearch.MultivarNorm

-- All six operand heights are bounded even outside the semantic accuracy premises.
def ExpectedG101 : Prop := ∀ (d z : ℚ × ℚ) (τ η : ℚ),
  (binomialTargetFloorInputs d z τ η).length = 6 ∧
  ∀ p ∈ binomialTargetFloorInputs d z τ η,
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p).size ≤ 2141+800*binomialTargetInputBits d z τ η

example : ExpectedG101 := binomial_target_floor_input_bits

def ExpectedG102 : Prop :=
  (∀ (d z : ℚ × ℚ) (τ η : ℚ),
    (binomialTargetPacketDivided d z τ η).2.1 =
      ((binomialTargetFloorInputs d z τ η).map (fun p => (binomialRatFloorDivided p).2)).sum ∧
    (binomialTargetPacketDivided d z τ η).2.1 ≤
      132*(2141+800*binomialTargetInputBits d z τ η)^2) ∧
  (∀ (d z : ℚ × ℚ) (τ η : ℚ), 0 < τ →
    0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z →
    let L := binomialTargetInputBits d z τ η
    let S := 126+36*L
    let K := 2141+800*L
    let r := binomialTargetPacketDivided d z τ η
    r.2.1+r.2.2 ≤ 132*K^2+S*(11*(2*S+1)^2+20*(2*S+1)))

example : ExpectedG102 :=
  ⟨fun d z τ η => ⟨binomial_target_division_ledger d z τ η,
    binomial_target_division_input_bound d z τ η⟩,binomial_target_divided_input_work⟩

#print axioms binomial_target_floor_input_bits
#print axioms binomial_target_division_ledger
#print axioms binomial_target_division_input_bound
#print axioms binomial_target_divided_input_work
#print axioms binomial_divided_input_target_resources

end Tests.MultivarNormDivisionContracts
