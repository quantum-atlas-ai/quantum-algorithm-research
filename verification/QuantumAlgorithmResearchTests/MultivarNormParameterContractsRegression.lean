import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialParameterProgram
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormParameterContracts
open QuantumAlgorithmResearch.MultivarNorm

-- Independent full expectations include every scalar field and singular input branch.
def ExpectedG115 : Prop := ∀ (d z : ℚ × ℚ) (D Z ε : ℚ) (N : ℕ),
  let W := 32+6*((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight D).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight Z).size+
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight ε).size+N.size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight d.1).size+
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight d.2).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight z.1).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight z.2).size)
  let β := rationalBinomialScale D Z ε
  let T := binomialSqrtDownDivided (1-|D|/β) N
  let r := binomialParametersComputed d z D Z ε N
  r.1 = (binomialParameterReference d z D Z ε N,T.1.2) ∧ r.2.2 = T.2 ∧
    r.1.1.heightBits ≤ W ∧ r.2.1 ≤ binomialParameterOpGateCap W

example : ExpectedG115 := binomial_parameters_computed

def ExpectedG116 : Prop :=
  (∀ (d z : ℚ × ℚ) (τ η : ℚ),
    let r := binomialTargetPacketParametersComputed d z τ η
    r.1 = (binomialTargetPacketNormComputed d z τ η).1 ∧
    r.2.2 = (binomialTargetPacketNormComputed d z τ η).2 ∧
    r.2.1 ≤ binomialParameterOpGateCap (1454+492*binomialTargetInputBits d z τ η)) ∧
  (∀ (d z : ℚ × ℚ) (τ η : ℚ), 0 < τ →
    0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z →
    let r := binomialTargetPacketParametersComputed d z τ η
    r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2.1+r.2.2.2.2.2.1+r.2.2.2.2.2.2.1+r.2.2.2.2.2.2.2 ≤
      binomialParameterTotalGateCap (binomialTargetInputBits d z τ η))

example : ExpectedG116 := ⟨binomial_target_parameters_computed,binomial_target_parameters_work⟩

#print axioms binomial_parameters_computed
#print axioms binomial_target_parameters_computed
#print axioms binomial_target_parameters_work
#print axioms binomial_parameters_target_resources

end Tests.MultivarNormParameterContracts
