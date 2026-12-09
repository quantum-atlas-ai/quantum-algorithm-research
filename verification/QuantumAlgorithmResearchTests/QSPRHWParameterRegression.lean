import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWParameterEndpoint
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPRHWParameterRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

-- Independent complete literal for G648; no contract import or weakened alias.
example : ∀ e n : ℕ,
  (rhwParameterQuotient e n).value=n/2^e ∧
  (rhwParameterQuotient e n).value.size≤n.size ∧
  (rhwParameterQuotient e n).charge≤1024*(n.size+e.size+8)^2 := rhw_parameter_quotient_certificate
#print axioms rhw_parameter_quotient_certificate

-- Independent complete literal for G649; no contract import or weakened alias.
example : ∀ (e : ℕ) (xs : List ℤ),
  (rhwParameterMass e xs).value=(xs.map (fun z => z.natAbs/2^e+1)).sum ∧
  (rhwParameterMass e xs).value.size≤rhwParameterMassWords xs ∧
  (rhwParameterMass e xs).charge≤65536*(xs.length+1)*(e.size+rhwParameterMassWords xs+8)^2 := rhw_parameter_mass_certificate
#print axioms rhw_parameter_mass_certificate

-- Independent complete literal for G650; no contract import or weakened alias.
example : ∀ (d : ℕ) (a : GaussianDyadicArray d),
  let r := rhwParameterCondition d a
  let U := rhwParameterInputWords d a
  r.value=rhwDyadicCondition d a ∧ 0<r.value ∧ r.value.size≤8*U ∧
    r.charge≤(2:ℕ)^24*U^3 := rhw_parameter_condition_certificate
#print axioms rhw_parameter_condition_certificate

-- Independent complete literal for G651; no contract import or weakened alias.
example : ∀ d k s K : ℕ,
  let r := rhwParameterSchedule d k s K
  let g := s+4*K.size+8
  let U := d.size+k.size+s.size+K.size+16
  r.value=⟨K,g,2*K^2*(g+2),g+(2*(d-k+1)).size+2*K.size+4⟩ ∧
    r.value.guard.size≤16*U ∧ r.value.iterations.size≤16*U ∧ r.value.precision.size≤16*U ∧
    r.charge≤(2:ℕ)^24*U^2 := rhw_parameter_schedule_certificate
#print axioms rhw_parameter_schedule_certificate

-- Independent complete literal for G652; no contract import or weakened alias.
example : ∀ (d k s : ℕ) (a : GaussianDyadicArray d),
  let r := rhwParameterPlan d k s a
  let g := rhwDyadicGuard d s a
  r.value=⟨rhwDyadicCondition d a,g,rhwDyadicIterations d g a,rhwFixedPrecision d k g a⟩ ∧
    r.charge≤rhwParameterBudget d k s a := rhw_parameter_plan_certificate
#print axioms rhw_parameter_plan_certificate

-- Independent complete literal for G653; no contract import or weakened alias.
example : ∀ (d k s : ℕ) (a : GaussianDyadicArray d),
  let g := rhwDyadicGuard d s a
  let out := rhwPlannedRun d k s a
  out.value=rhwFixedGuardedRun d k s a ∧
    out.charge≤rhwParameterBudget d k s a+rhwKernelLoopBound d k g (rhwDyadicIterations d g a) a ∧
    0<(rhwFixedPhaseWords out.value).first ∧
    1/(2*(rhwDyadicCondition d a:ℝ)^2)≤rhwFixedValue out.value (Sum.inl ⟨0,by omega⟩) ∧
    |rhwDyadicWordAngle (rhwFixedPhaseWords out.value)-rhwHankelAngle d k (rhwDyadicCoefficients a)|≤1/(2:ℝ)^s := rhw_planned_run_certificate
#print axioms rhw_planned_run_certificate

-- The huge exponent branch executes without constructing its divisor.
example : (rhwParameterQuotient 1000000000 100).value=0 ∧
    (rhwParameterQuotient 1000000000 100).charge=624 := by decide
example : (rhwParameterQuotient 0 0).value=0 ∧ (rhwParameterQuotient 0 0).charge=32 := by decide
example : (rhwParameterQuotient 3 64).value=8 := by decide
example : (rhwParameterMass 4 []).value=0 ∧ (rhwParameterMass 4 []).charge=4 := by decide
example : (rhwParameterMass 1 [1,-1,0,8,-8]).value=13 := by
  rw [rhw_parameter_mass_value]
  norm_num

private def mixed : GaussianDyadicArray 2 := ⟨3,#v[(7,1),(-9,-2),(3,4)]⟩
example (k s : ℕ) :
    let out := rhwPlannedRun 2 k s mixed
    out.value=rhwFixedGuardedRun 2 k s mixed ∧
      0<(rhwFixedPhaseWords out.value).first ∧
      |rhwDyadicWordAngle (rhwFixedPhaseWords out.value)-
        rhwHankelAngle 2 k (rhwDyadicCoefficients mixed)|≤1/(2:ℝ)^s := by
  have h := rhw_planned_run_certificate 2 k s mixed
  exact ⟨h.1,h.2.2.1,h.2.2.2.2⟩

-- A positive and negative word of equal magnitude give the same derived K.
example (e : ℕ) : (rhwParameterMass e [3,-3]).value=2*(3/2^e+1) := by
  rw [rhw_parameter_mass_value]
  norm_num
  omega

-- The plan fee has encoded-input, rather than numeric-exponent, dependence.
example (d k s : ℕ) (a : GaussianDyadicArray d) :
    (rhwParameterPlan d k s a).charge≤
      (2:ℕ)^36*(gaussianArrayPayload a+d.size+k.size+s.size+32)^3 :=
  (rhw_parameter_plan_certificate d k s a).2.trans (rhw_parameter_encoding_budget d k s a)

end Qatlib.Tests.QSPRHWParameterRegression
