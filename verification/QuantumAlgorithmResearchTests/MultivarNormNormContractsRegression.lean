import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialNormProgram
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData
set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormNormContracts
open QuantumAlgorithmResearch.MultivarNorm

-- Complete independent expectations include zero grids and every preserved cost field.
def ExpectedG113 : Prop := ∀ (c : ℚ × ℚ) (N : ℕ),
  let W := 12+6*((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight c.1).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight c.2).size+N.size)
  let r := binomialComplexUpperComputed c N
  r.1 = (binomialComplexUpperAtGrid c N).1 ∧
  r.2.2 = (binomialComplexUpperAtGrid c N).2 ∧
  (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight r.1.1).size ≤ W ∧ r.2.1 ≤ binomialNormOpGateCap W

example : ExpectedG113 := binomial_complex_upper_computed

def ExpectedG114 : Prop :=
  (∀ (d z : ℚ × ℚ) (τ η : ℚ),
    let r := binomialTargetPacketNormComputed d z τ η
    r.1 = (binomialTargetPacketSourcePreprocessed d z τ η).1 ∧
    r.2.2 = (binomialTargetPacketSourcePreprocessed d z τ η).2 ∧
    r.2.1 ≤ 2*binomialNormOpGateCap (108+36*binomialTargetInputBits d z τ η)) ∧
  (∀ (d z : ℚ × ℚ) (τ η : ℚ), 0 < τ →
    0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z →
    let L := binomialTargetInputBits d z τ η
    let J := 15+4*L
    let K := 2141+800*L
    let S := 126+36*L
    let r := binomialTargetPacketNormComputed d z τ η
    r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2.1+r.2.2.2.2.2.1+r.2.2.2.2.2.2 ≤
      2*binomialNormOpGateCap (108+36*L)+binomialSourceOpGateCap J+
        2*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap (4+2*L)+(44*J^2+24*J+10)+132*K^2+
          S*(11*(2*S+1)^2+20*(2*S+1)))

example : ExpectedG114 := ⟨binomial_target_norm_computed,binomial_target_norm_computed_work⟩

#print axioms binomial_complex_upper_computed
#print axioms binomial_target_norm_computed
#print axioms binomial_target_norm_computed_work
#print axioms binomial_norm_computed_target_resources

end Tests.MultivarNormNormContracts
