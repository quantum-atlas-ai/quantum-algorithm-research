import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyLinearSourceEndpoint
/-! Independent original-source regression. The four literal types below do not
import the research Contracts or abbreviate their propositions. All fixtures
set_option backward.isDefEq.respectTransparency false
start from original integer coefficients; spec gcd is never executed. -/
set_option autoImplicit false

noncomputable section
namespace Qatlib.Tests.QSPBoundaryCayleyLinearSourceRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- Full frozen G1: original promise, not an assumed successful return; no bound.
theorem FULLG1 : ∀ p : BoundaryCayleyInput, boundaryCayleyLinearSourcePromise p →
    ∃ r : BoundaryCayleyContactResult, boundaryCayleyContactRun p = some r ∧
      0 < r.etaDen ∧ boundaryCayleyContactPoint r ≠ 1 ∧
      ‖boundaryCayleyContactPoint r‖ = 1 ∧
      ‖(boundaryCayleyInputPolynomial p).eval (boundaryCayleyContactPoint r)‖ = 1 ∧
      (boundaryCayleyRatSourcePolynomial p).rootMultiplicity r.coordinate = 2 :=
  QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_linear_source_complete_certificate

-- Full frozen G2: the whole-circle hypothesis is essential, and retained.
theorem FULLG2 : ∀ (p : BoundaryCayleyInput) (r : BoundaryCayleyContactResult),
    boundaryCayleyContactRun p = some r →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ ≤ 1) →
    ∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ = 1 →
      z = boundaryCayleyContactPoint r :=
  QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_linear_contact_unique_certificate

-- Full frozen G3: positivity, non-pole, AND the exact stored coordinate.
theorem FULLG3 : ∀ (p : BoundaryCayleyInput) (r : BoundaryCayleyContactResult),
    boundaryCayleyContactRun p = some r →
    0 < r.etaDen ∧ boundaryCayleyContactPoint r ≠ 1 ∧
      boundaryCayleyContactPoint r = boundaryCayleyPoint (r.coordinate : ℝ) :=
  QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_linear_contact_chart_certificate

-- Full frozen G4: source multiplicity, never canonical-complement multiplicity.
theorem FULLG4 : ∀ (p : BoundaryCayleyInput) (r : BoundaryCayleyContactResult),
    boundaryCayleyContactRun p = some r →
    (boundaryCayleyRatSourcePolynomial p).rootMultiplicity r.coordinate = 2 :=
  QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_linear_contact_multiplicity_certificate

-- Production consumer's FULL type: no result packet supplied by the caller.
theorem FULL_ENDPOINT (p : BoundaryCayleyInput)
    (promise : boundaryCayleyLinearSourcePromise p)
    (bound : ∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ ≤ 1) :
    ∃ r : BoundaryCayleyContactResult, boundaryCayleyContactRun p = some r ∧
      0 < r.etaDen ∧ boundaryCayleyContactPoint r ≠ 1 ∧
      ‖boundaryCayleyContactPoint r‖ = 1 ∧
      ‖(boundaryCayleyInputPolynomial p).eval (boundaryCayleyContactPoint r)‖ = 1 ∧
      (boundaryCayleyRatSourcePolynomial p).rootMultiplicity r.coordinate = 2 ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ = 1 →
        z = boundaryCayleyContactPoint r) :=
  QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_linear_source_endpoint p promise bound

-- P(X) = (1+iX)/2; the unchanged program stores eta=(0,-2,2).
private def smallInput : BoundaryCayleyInput := ⟨1,0,0,1,0,0,2⟩
private def smallResult : BoundaryCayleyContactResult := ⟨[-64,64],1,0,-2,2⟩

theorem small_defect : boundaryCayleyDefect smallInput = ⟨2,-4,4,-4,2⟩ := by
  decide +kernel

theorem small_actual_gcd :
    boundaryCayleyRatEuclidRun (boundaryCayleyRatSource smallInput)
      (boundaryCayleyRatDerivativeSource smallInput) = some [-64,64] := by decide +kernel

theorem small_execution : boundaryCayleyContactRun smallInput = some smallResult := by
  decide +kernel

theorem small_source_promise : boundaryCayleyLinearSourcePromise smallInput := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rw [← boundary_cayley_linear_source_gcd_degree smallInput [-64,64] small_actual_gcd]
  exact Polynomial.natDegree_eq_of_degree_eq_some
    (boundary_cayley_rat_normalized_degree _ (by decide +kernel) (by decide +kernel))

theorem small_point : boundaryCayleyContactPoint smallResult = -Complex.I := by
  apply Complex.ext <;> norm_num [boundaryCayleyContactPoint, smallResult]

theorem small_circle_bound (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(boundaryCayleyInputPolynomial smallInput).eval z‖ ≤ 1 := by
  have he : (boundaryCayleyInputPolynomial smallInput).eval z =
      (2 : ℂ)⁻¹ * (1 + Complex.I*z) := by
    simp [smallInput, boundaryCayleyInputPolynomial]
  rw [he, norm_mul]
  have hh := norm_add_le (1 : ℂ) (Complex.I*z)
  rw [norm_mul, Complex.norm_I, hz] at hh
  norm_num at hh ⊢
  linarith

-- A concrete producer/consumer uses source promise and bound only, retaining
-- every endpoint clause (rather than passing the already-known actual run).
theorem small_complete_consumer :
    ∃ r : BoundaryCayleyContactResult, boundaryCayleyContactRun smallInput = some r ∧
      0 < r.etaDen ∧ boundaryCayleyContactPoint r ≠ 1 ∧
      ‖boundaryCayleyContactPoint r‖ = 1 ∧
      ‖(boundaryCayleyInputPolynomial smallInput).eval (boundaryCayleyContactPoint r)‖ = 1 ∧
      (boundaryCayleyRatSourcePolynomial smallInput).rootMultiplicity r.coordinate = 2 ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial smallInput).eval z‖ = 1 →
        z = boundaryCayleyContactPoint r) :=
  FULL_ENDPOINT smallInput small_source_promise small_circle_bound

theorem small_contact_unique (z : ℂ) (hz : ‖z‖ = 1)
    (hc : ‖(boundaryCayleyInputPolynomial smallInput).eval z‖ = 1) : z = -Complex.I := by
  rw [← small_point]
  exact FULLG2 smallInput smallResult small_execution small_circle_bound z hz hc

-- Recovered original coefficients, not a manufactured successful certificate.
private def recoveredInput : BoundaryCayleyInput := ⟨50,-25,100,-50,-38,-41,200⟩
private def recoveredResult : BoundaryCayleyContactResult :=
  ⟨[33600000/169,16800000/169],-2,3,4,5⟩

theorem recovered_actual_gcd :
    boundaryCayleyRatEuclidRun (boundaryCayleyRatSource recoveredInput)
      (boundaryCayleyRatDerivativeSource recoveredInput) =
        some [33600000/169,16800000/169] := by decide +kernel

theorem recovered_execution : boundaryCayleyContactRun recoveredInput = some recoveredResult := by
  decide +kernel

theorem recovered_source_promise : boundaryCayleyLinearSourcePromise recoveredInput := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rw [← boundary_cayley_linear_source_gcd_degree recoveredInput _ recovered_actual_gcd]
  exact Polynomial.natDegree_eq_of_degree_eq_some
    (boundary_cayley_rat_normalized_degree _ (by decide +kernel) (by decide +kernel))

theorem recovered_exact_chart :
    0 < recoveredResult.etaDen ∧ boundaryCayleyContactPoint recoveredResult ≠ 1 ∧
      boundaryCayleyContactPoint recoveredResult = boundaryCayleyPoint (recoveredResult.coordinate : ℝ) :=
  FULLG3 recoveredInput recoveredResult recovered_execution

theorem recovered_non_dyadic_eta :
    (boundaryCayleyContactPoint recoveredResult).re = 3/5 ∧
      (boundaryCayleyContactPoint recoveredResult).im = 4/5 ∧
      recoveredResult.coordinate = -2 := by
  norm_num [boundaryCayleyContactPoint, recoveredResult]

theorem recovered_source_exact_double :
    (boundaryCayleyRatSourcePolynomial recoveredInput).rootMultiplicity (-2) = 2 :=
  FULLG4 recoveredInput recoveredResult recovered_execution

-- Scope guard: P=(1+X²)/2 has a pole contact and does not enter this class.
theorem pole_c4_zero : (boundaryCayleyDefect ⟨1,0,0,0,1,0,2⟩).c4 = 0 := by decide +kernel

theorem pole_rejected : boundaryCayleyContactRun ⟨1,0,0,0,1,0,2⟩ = none := by decide +kernel

theorem pole_not_promised : ¬ boundaryCayleyLinearSourcePromise ⟨1,0,0,0,1,0,2⟩ := by
  intro hp
  have h := hp.2.1
  rw [pole_c4_zero] at h
  exact (lt_irrefl 0) h

-- Optional scope counterexample, checked on ORIGINAL coefficients:
-- P=(4-3X-3X²)/4. G1 applies although the circle bound is false.
private def scopeInput : BoundaryCayleyInput := ⟨4,0,-3,0,-3,0,4⟩
private def scopeResult : BoundaryCayleyContactResult := ⟨[0,-360],0,-1,0,1⟩

theorem scope_defect : boundaryCayleyDefect scopeInput = ⟨0,0,-180,0,12⟩ := by decide +kernel

theorem scope_actual_gcd :
    boundaryCayleyRatEuclidRun (boundaryCayleyRatSource scopeInput)
      (boundaryCayleyRatDerivativeSource scopeInput) = some [0,-360] := by decide +kernel

theorem scope_execution : boundaryCayleyContactRun scopeInput = some scopeResult := by decide +kernel

theorem scope_source_promise : boundaryCayleyLinearSourcePromise scopeInput := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rw [← boundary_cayley_linear_source_gcd_degree scopeInput _ scope_actual_gcd]
  exact Polynomial.natDegree_eq_of_degree_eq_some
    (boundary_cayley_rat_normalized_degree _ (by decide +kernel) (by decide +kernel))

-- All G1 clauses are consumed with no bound, not just its existence projection.
theorem scope_G1_without_bound :
    ∃ r : BoundaryCayleyContactResult, boundaryCayleyContactRun scopeInput = some r ∧
      0 < r.etaDen ∧ boundaryCayleyContactPoint r ≠ 1 ∧
      ‖boundaryCayleyContactPoint r‖ = 1 ∧
      ‖(boundaryCayleyInputPolynomial scopeInput).eval (boundaryCayleyContactPoint r)‖ = 1 ∧
      (boundaryCayleyRatSourcePolynomial scopeInput).rootMultiplicity r.coordinate = 2 :=
  FULLG1 scopeInput scope_source_promise

theorem scope_source_exact_double :
    (boundaryCayleyRatSourcePolynomial scopeInput).rootMultiplicity 0 = 2 :=
  FULLG4 scopeInput scopeResult scope_execution

theorem scope_normSq_at_I :
    Complex.normSq ((boundaryCayleyInputPolynomial scopeInput).eval Complex.I) = 29/8 := by
  norm_num [scopeInput, boundaryCayleyInputPolynomial, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.I_sq]

theorem scope_no_circle_bound :
    ¬ (∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial scopeInput).eval z‖ ≤ 1) := by
  intro hb
  have h := hb Complex.I Complex.norm_I
  have he := scope_normSq_at_I
  rw [Complex.normSq_eq_norm_sq] at he
  have hn := norm_nonneg ((boundaryCayleyInputPolynomial scopeInput).eval Complex.I)
  nlinarith

theorem scope_second_unit : ‖boundaryCayleyPoint (Real.sqrt 15)‖ = 1 :=
  boundary_cayley_known_pole_point_norm _

theorem scope_second_contact :
    ‖(boundaryCayleyInputPolynomial scopeInput).eval (boundaryCayleyPoint (Real.sqrt 15))‖ = 1 := by
  have hs : (Real.sqrt 15)^2 = 15 := Real.sq_sqrt (by norm_num)
  have he := boundary_cayley_original_defect scopeInput (by decide +kernel) (Real.sqrt 15)
  have ht : (boundaryCayleyQuarticPolynomial (boundaryCayleyDefect scopeInput)).eval₂
      (Int.castRingHom ℝ) (Real.sqrt 15) = 0 := by
    have h4 : (Real.sqrt 15)^4 = 225 := by
      calc
        _ = ((Real.sqrt 15)^2)^2 := by ring
        _ = 225 := by rw [hs]; norm_num
    norm_num [scopeInput, boundaryCayleyDefect, boundaryCayleyQuarticPolynomial, hs, h4]
  rw [ht] at he
  have hp : (0 : ℝ) < (scopeInput.denominator : ℝ)^2 * ((Real.sqrt 15)^2+1)^2 := by
    norm_num [scopeInput, hs]
  have hn := norm_nonneg ((boundaryCayleyInputPolynomial scopeInput).eval (boundaryCayleyPoint (Real.sqrt 15)))
  have hzero := (mul_eq_zero.mp he.symm).resolve_left (ne_of_gt hp)
  nlinarith only [hzero, hn]

theorem scope_second_real_part : (boundaryCayleyPoint (Real.sqrt 15)).re = 7/8 := by
  have hs : (Real.sqrt 15)^2 = 15 := Real.sq_sqrt (by norm_num)
  simp [boundaryCayleyPoint, Complex.div_re, Complex.normSq_apply]
  norm_num [← pow_two, hs]

theorem scope_second_distinct :
    boundaryCayleyPoint (Real.sqrt 15) ≠ boundaryCayleyContactPoint scopeResult := by
  intro h
  have he := congrArg Complex.re h
  rw [scope_second_real_part] at he
  norm_num [boundaryCayleyContactPoint, scopeResult] at he

-- Explicit failure of the bound-free version of G2, from an actual output.
theorem scope_G2_needs_bound :
    ¬ (∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial scopeInput).eval z‖ = 1 →
      z = boundaryCayleyContactPoint scopeResult) := by
  intro h
  exact scope_second_distinct (h _ scope_second_unit scope_second_contact)

-- Informational closure output plus a hard transitive standard-three guard.
#print axioms QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_linear_source_complete_certificate
#print axioms QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_linear_contact_unique_certificate
#print axioms QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_linear_contact_chart_certificate
#print axioms QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_linear_contact_multiplicity_certificate
#print axioms QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_linear_source_endpoint
#print axioms FULLG1
#print axioms FULLG2
#print axioms FULLG3
#print axioms FULLG4
#print axioms FULL_ENDPOINT
#print axioms small_defect
#print axioms small_actual_gcd
#print axioms small_execution
#print axioms small_source_promise
#print axioms small_point
#print axioms small_circle_bound
#print axioms small_complete_consumer
#print axioms small_contact_unique
#print axioms recovered_actual_gcd
#print axioms recovered_execution
#print axioms recovered_source_promise
#print axioms recovered_exact_chart
#print axioms recovered_non_dyadic_eta
#print axioms recovered_source_exact_double
#print axioms pole_c4_zero
#print axioms pole_rejected
#print axioms pole_not_promised
#print axioms scope_defect
#print axioms scope_actual_gcd
#print axioms scope_execution
#print axioms scope_source_promise
#print axioms scope_G1_without_bound
#print axioms scope_source_exact_double
#print axioms scope_normSq_at_I
#print axioms scope_no_circle_bound
#print axioms scope_second_unit
#print axioms scope_second_contact
#print axioms scope_second_real_part
#print axioms scope_second_distinct
#print axioms scope_G2_needs_bound

run_cmd do
  for target in #[
      ``QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_linear_source_complete_certificate,
      ``QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_linear_contact_unique_certificate,
      ``QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_linear_contact_chart_certificate,
      ``QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_linear_contact_multiplicity_certificate,
      ``QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_linear_source_endpoint,
      ``FULLG1,
      ``FULLG2,
      ``FULLG3,
      ``FULLG4,
      ``FULL_ENDPOINT,
      ``small_defect,
      ``small_actual_gcd,
      ``small_execution,
      ``small_source_promise,
      ``small_point,
      ``small_circle_bound,
      ``small_complete_consumer,
      ``small_contact_unique,
      ``recovered_actual_gcd,
      ``recovered_execution,
      ``recovered_source_promise,
      ``recovered_exact_chart,
      ``recovered_non_dyadic_eta,
      ``recovered_source_exact_double,
      ``pole_c4_zero,
      ``pole_rejected,
      ``pole_not_promised,
      ``scope_defect,
      ``scope_actual_gcd,
      ``scope_execution,
      ``scope_source_promise,
      ``scope_G1_without_bound,
      ``scope_source_exact_double,
      ``scope_normSq_at_I,
      ``scope_no_circle_bound,
      ``scope_second_unit,
      ``scope_second_contact,
      ``scope_second_real_part,
      ``scope_second_distinct,
      ``scope_G2_needs_bound] do
    for axiomName in (← Lean.collectAxioms target) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName} in {target}"

end Qatlib.Tests.QSPBoundaryCayleyLinearSourceRegression
