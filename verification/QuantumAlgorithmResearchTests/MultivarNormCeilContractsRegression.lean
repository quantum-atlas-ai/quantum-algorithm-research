import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialGridProgram
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
/-! Independent full contracts for both ceil grids and the actual three-component producer. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormCeilContracts
open QuantumAlgorithmResearch.MultivarNorm

def ExpectedG103 : Prop :=
  (∀ q : ℚ,
    let H := (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size
    let r := binomialRatCeilBits q
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue r.1 = ⌈q⌉₊ ∧ r.1.length ≤ H+1 ∧ r.2 ≤ 22*H^2+7*H) ∧
  (∀ q : ℚ,
    let H := (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size
    let r := binomialRatGridCeil q
    r.1 = ⌈q⌉₊+1 ∧ 0 < r.1 ∧ r.2 ≤ 22*H^2+12*H+5)

example : ExpectedG103 := ⟨binomial_rat_ceil_bits,binomial_rat_grid_ceil⟩

def ExpectedG104 : Prop :=
  (∀ (d z : ℚ × ℚ) (τ η : ℚ),
    let ε := rationalBinomialComplexSlack τ
    let J := 15+4*binomialTargetInputBits d z τ η
    let r := binomialTargetPacketGridded d z τ η
    r.1 = (binomialTargetPacketDivided d z τ η).1 ∧
    r.2.2 = (binomialTargetPacketDivided d z τ η).2 ∧
    r.2.1 = (binomialRatGridCeil (4*(1+ε)/ε)).2+(binomialRatGridCeil (12/η^2)).2 ∧
    r.2.1 ≤ 44*J^2+24*J+10) ∧
  (∀ (d z : ℚ × ℚ) (τ η : ℚ), 0 < τ →
    0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z →
    let L := binomialTargetInputBits d z τ η
    let J := 15+4*L
    let K := 2141+800*L
    let S := 126+36*L
    let r := binomialTargetPacketGridded d z τ η
    r.2.1+r.2.2.1+r.2.2.2 ≤
      (44*J^2+24*J+10)+132*K^2+S*(11*(2*S+1)^2+20*(2*S+1)))

example : ExpectedG104 := ⟨binomial_target_gridded,binomial_target_gridded_work⟩

#print axioms binomial_bit_any
#print axioms binomial_rat_ceil_bits
#print axioms binomial_rat_grid_ceil
#print axioms binomial_grid_operand_bits
#print axioms binomial_target_gridded
#print axioms binomial_target_gridded_work
#print axioms binomial_gridded_target_resources

end Tests.MultivarNormCeilContracts
