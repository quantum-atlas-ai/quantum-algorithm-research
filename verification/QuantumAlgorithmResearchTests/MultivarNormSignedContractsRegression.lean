import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPrecisionPreprocess
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Product
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData
set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormSignedContracts
open QuantumAlgorithmResearch.MultivarNorm

-- Full independent expectations retain signs, zero denominators and actual costs.
def ExpectedG107 : Prop := ∀ (a : ℤ) (d : ℕ),
  let w := max a.natAbs.size d.size
  let r := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedRat a d
  r.1 = mkRat a d ∧ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight r.1).size ≤ max 1 w ∧
  r.2 ≤ w*(44*w^2+2*w)+44*w^2

example : ExpectedG107 := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_signed_rat

def ExpectedG108 : Prop :=
  (∀ a b : ℚ,
    let H := (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size
    let r := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits a b
    r.1 = a*b ∧ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight r.1).size ≤ H ∧ r.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap H) ∧
  (∀ a b : ℚ,
    let H := (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size
    let r := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits a b
    r.1 = a/b ∧ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight r.1).size ≤ H ∧ r.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap H)

example : ExpectedG108 := ⟨Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_div_bits⟩

def ExpectedG109 : Prop :=
  (∀ (d z : ℚ × ℚ) (τ η : ℚ),
    let r := binomialTargetPacketPreprocessed d z τ η
    r.1 = (binomialTargetPacketGridded d z τ η).1 ∧
    r.2.2 = (binomialTargetPacketGridded d z τ η).2 ∧
    r.2.1 ≤ 2*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap (4+2*binomialTargetInputBits d z τ η)) ∧
  (∀ (d z : ℚ × ℚ) (τ η : ℚ), 0 < τ →
    0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z →
    let L := binomialTargetInputBits d z τ η
    let J := 15+4*L
    let K := 2141+800*L
    let S := 126+36*L
    let r := binomialTargetPacketPreprocessed d z τ η
    r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2 ≤
      2*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap (4+2*L)+(44*J^2+24*J+10)+132*K^2+
        S*(11*(2*S+1)^2+20*(2*S+1)))

example : ExpectedG109 := ⟨binomial_target_preprocessed,binomial_target_preprocessed_work⟩

#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_signed_rat
#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits
#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_div_bits
#print axioms binomial_precision_preprocessed
#print axioms binomial_target_preprocessed
#print axioms binomial_target_preprocessed_work
#print axioms binomial_preprocessed_target_resources

end Tests.MultivarNormSignedContracts
