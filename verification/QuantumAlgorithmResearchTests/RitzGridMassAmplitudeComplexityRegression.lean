import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassAmplitudeComplexity
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1MassAmplitudeProgram q1MassAmplitudeNodeBound
  q1MassAmplitudeAccessSteps q1MassAmplitudeAccessWidth
private theorem check_q1_mass_amplitude_polynomial_resources :
∀ n p r : ℕ, r ≤ p+6 →
  let N := 2^n
  let u := n+p+128
  let gs := q1MassAmplitudeAccessSteps N r
  q1MassAmplitudeNodeBound N r ≤ 2^65*u^7 ∧
  GateCount (reflectionCompile gs) ≤ 2^70*u^7 ∧
  q1MassAmplitudeAccessWidth N r ≤ 2^65*u^7 :=
  q1_mass_amplitude_polynomial_resources

example : q1MassAmplitudeNodeBound (2^0) 0≤2^65*(0+0+128)^7 ∧
    GateCount (reflectionCompile (q1MassAmplitudeAccessSteps (2^0) 0))≤2^70*(0+0+128)^7 ∧
    q1MassAmplitudeAccessWidth (2^0) 0≤2^65*(0+0+128)^7 :=
  q1_mass_amplitude_polynomial_resources 0 0 0 (by decide)
example : q1MassAmplitudeNodeBound (2^0) 6≤2^65*(0+0+128)^7 ∧
    GateCount (reflectionCompile (q1MassAmplitudeAccessSteps (2^0) 6))≤2^70*(0+0+128)^7 ∧
    q1MassAmplitudeAccessWidth (2^0) 6≤2^65*(0+0+128)^7 :=
  q1_mass_amplitude_polynomial_resources 0 0 6 (by decide)
example : q1MassAmplitudeNodeBound (2^1) 6≤2^65*(1+0+128)^7 ∧
    GateCount (reflectionCompile (q1MassAmplitudeAccessSteps (2^1) 6))≤2^70*(1+0+128)^7 ∧
    q1MassAmplitudeAccessWidth (2^1) 6≤2^65*(1+0+128)^7 :=
  q1_mass_amplitude_polynomial_resources 1 0 6 (by decide)
example : q1MassAmplitudeNodeBound (2^2) 14≤2^65*(2+8+128)^7 ∧
    GateCount (reflectionCompile (q1MassAmplitudeAccessSteps (2^2) 14))≤2^70*(2+8+128)^7 ∧
    q1MassAmplitudeAccessWidth (2^2) 14≤2^65*(2+8+128)^7 :=
  q1_mass_amplitude_polynomial_resources 2 8 14 (by decide)
example : q1MassAmplitudeNodeBound (2^10) 18≤2^65*(10+12+128)^7 ∧
    GateCount (reflectionCompile (q1MassAmplitudeAccessSteps (2^10) 18))≤2^70*(10+12+128)^7 ∧
    q1MassAmplitudeAccessWidth (2^10) 18≤2^65*(10+12+128)^7 :=
  q1_mass_amplitude_polynomial_resources 10 12 18 (by decide)
-- Every requested precision is covered without a new accuracy promise.
example (n r : ℕ) :
    GateCount (reflectionCompile (q1MassAmplitudeAccessSteps (2^n) r))≤2^70*(n+r+128)^7 :=
  (q1_mass_amplitude_polynomial_resources n r r (by omega)).2.1

#print axioms q1_mass_amplitude_polynomial_resources
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
