import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialSourcePreprocess
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Addition
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData
set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormAddContracts
open QuantumAlgorithmResearch.MultivarNorm

-- Independent complete expectations retain signs, cancellation and exact producer identity.
def ExpectedG110 : Prop := ∀ (s t : Bool) (xs ys : List Bool),
  let r := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedAddBits s t xs ys
  r.1 = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude s (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs)+
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude t (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ys) ∧
  r.1.natAbs ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ys ∧
  r.2 ≤ 1+11*max xs.length ys.length

example : ExpectedG110 := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_signed_add_bits

def ExpectedG111 : Prop :=
  (∀ a b : ℚ,
    let H := 1+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size
    let r := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddBits a b
    r.1 = a+b ∧ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight r.1).size ≤ H ∧ r.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap H) ∧
  (∀ a b : ℚ,
    let H := 1+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size
    let r := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatSubBits a b
    r.1 = a-b ∧ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight r.1).size ≤ H ∧ r.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap H)

example : ExpectedG111 := ⟨Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_add_bits,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_sub_bits⟩

def ExpectedG112 : Prop :=
  (∀ (d z : ℚ × ℚ) (τ η : ℚ),
    let r := binomialTargetPacketSourcePreprocessed d z τ η
    r.1 = (binomialTargetPacketPreprocessed d z τ η).1 ∧
    r.2.2 = (binomialTargetPacketPreprocessed d z τ η).2 ∧
    r.2.1 ≤ binomialSourceOpGateCap (15+4*binomialTargetInputBits d z τ η)) ∧
  (∀ (d z : ℚ × ℚ) (τ η : ℚ), 0 < τ →
    0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z →
    let L := binomialTargetInputBits d z τ η
    let J := 15+4*L
    let K := 2141+800*L
    let S := 126+36*L
    let r := binomialTargetPacketSourcePreprocessed d z τ η
    r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2.1+r.2.2.2.2.2 ≤
      binomialSourceOpGateCap J+2*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap (4+2*L)+
        (44*J^2+24*J+10)+132*K^2+S*(11*(2*S+1)^2+20*(2*S+1)))

example : ExpectedG112 := ⟨binomial_target_source_preprocessed,binomial_target_source_preprocessed_work⟩

#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_signed_add_bits
#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_add_bits
#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_sub_bits
#print axioms binomial_source_preprocessed
#print axioms binomial_target_source_preprocessed
#print axioms binomial_target_source_preprocessed_work
#print axioms binomial_source_preprocessed_target_resources

end Tests.MultivarNormAddContracts
