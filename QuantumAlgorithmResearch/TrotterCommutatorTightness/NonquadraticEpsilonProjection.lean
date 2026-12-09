import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticCommutingLayer
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Formal epsilon-zero projection leaves the coupling as a polynomial.
Positive time coefficients of actual source conjugations retain an epsilon
factor without numerical parameter division or evaluation injectivity. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Polynomial Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open TrotterConnectedIsingResearch (coefficientExp coefficientExp_coeff coefficientExp_add)
open TrotterNearOppositeResearch (polynomialEval polynomialEval_monomial)
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Project only the inner epsilon variable to zero, retaining formal g. -/
def jointAtEpsilonZero {R : Type} [Ring R] [Algebra ℝ R] :
    Joint R →ₐ[ℝ] Polynomial R :=
  Polynomial.mapAlgHom
    (Polynomial.eval₂AlgHom (AlgHom.id ℝ R) (0 : R) (fun a => Commute.zero_right a))

@[simp] theorem jointAtEpsilonZero_coeff {R : Type} [Ring R] [Algebra ℝ R]
    (p : Joint R) (n : ℕ) :
    (jointAtEpsilonZero p).coeff n = (p.coeff n).coeff 0 := by
  simp only [jointAtEpsilonZero, Polynomial.coeff_mapAlgHom_apply]
  change (p.coeff n).eval₂ (RingHom.id R) 0 = (p.coeff n).coeff 0
  simp

@[simp] theorem jointAtEpsilonZero_monomial {R : Type} [Ring R] [Algebra ℝ R]
    (n : ℕ) (q : Polynomial R) :
    jointAtEpsilonZero (Polynomial.monomial n q) =
      Polynomial.monomial n (q.coeff 0) := by
  apply Polynomial.ext
  intro i
  simp only [jointAtEpsilonZero_coeff, Polynomial.coeff_monomial]
  split_ifs <;> simp

@[simp] theorem jointAtEpsilonZero_C {R : Type} [Ring R] [Algebra ℝ R]
    (q : Polynomial R) : jointAtEpsilonZero (Polynomial.C q) = Polynomial.C (q.coeff 0) := by
  simpa only [Polynomial.monomial_zero_left] using jointAtEpsilonZero_monomial 0 q

theorem jointAtEpsilonZero_epsilonShift {N : ℕ} (q : Joint (RegisterMatrix N)) :
    jointAtEpsilonZero (epsilonShift q) = 0 := by
  rw [epsilonShift, map_mul, jointAtEpsilonZero_C]
  simp only [Polynomial.coeff_X_zero, Polynomial.C_0, zero_mul]

/-- Every pair of projected signed source occurrences commutes as a g-polynomial. -/
theorem projected_taggedValue_commute {N : ℕ} (x y : TaggedStage N) :
    Commute (jointAtEpsilonZero (taggedValue x)) (jointAtEpsilonZero (taggedValue y)) := by
  have h := congrArg (jointAtEpsilonZero (R := RegisterMatrix N))
    (taggedValue_commutator_epsilonShift x y)
  rw [map_sub, map_mul, map_mul, jointAtEpsilonZero_epsilonShift] at h
  change jointAtEpsilonZero (taggedValue x) * jointAtEpsilonZero (taggedValue y) =
    jointAtEpsilonZero (taggedValue y) * jointAtEpsilonZero (taggedValue x)
  exact sub_eq_zero.mp h

private theorem coefficientExp_map {R S : Type} [Ring R] [Algebra ℝ R]
    [Ring S] [Algebra ℝ S] (f : R →ₐ[ℝ] S) (x : R) (a : ℝ) :
    PowerSeries.map f.toRingHom (coefficientExp x a) = coefficientExp (f x) a := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, coefficientExp_coeff, coefficientExp_coeff]
  exact (map_smul f (a^n/(n.factorial : ℝ)) (x^n)).trans
    (congrArg (fun v : S => (a^n/(n.factorial : ℝ)) • v) (map_pow f x n))

private theorem coefficientExp_const_conjugation {R : Type} [Ring R] [Algebra ℝ R]
    (x y : R) (a : ℝ) (h : Commute x y) :
    coefficientExp x a * PowerSeries.C y * coefficientExp x (-a) = PowerSeries.C y := by
  have hc : Commute (coefficientExp x a) (PowerSeries.C y) := by
    change coefficientExp x a * PowerSeries.C y = PowerSeries.C y * coefficientExp x a
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul, coefficientExp_coeff]
    rw [smul_mul_assoc, mul_smul_comm, (h.pow_left n).eq]
  rw [hc.eq, mul_assoc, coefficientExp_add, add_neg_cancel,
    TrotterNearOppositeResearch.coefficientExp_zero_time, mul_one]

/-- At epsilon zero the entire actual signed source conjugation is constant
in formal time. Coupling remains a polynomial throughout the identity. -/
theorem sourceSeriesConjList_epsilon_projection {N : ℕ} (xs : List (TaggedStage N))
    (target : TaggedStage N) (a : ℝ) :
    PowerSeries.map (jointAtEpsilonZero (R := RegisterMatrix N)).toRingHom
        (sourceSeriesConjList xs a (PowerSeries.C (taggedValue target))) =
      PowerSeries.C (jointAtEpsilonZero (taggedValue target)) := by
  induction xs with
  | nil => rw [sourceSeriesConjList_nil, PowerSeries.map_C]; rfl
  | cons z xs ih =>
    rw [sourceSeriesConjList_cons, map_mul, map_mul, ih]
    have hp : PowerSeries.map (jointAtEpsilonZero (R := RegisterMatrix N)).toRingHom
        (sourceSeriesExp z a) = coefficientExp (jointAtEpsilonZero (taggedValue z)) a :=
      coefficientExp_map jointAtEpsilonZero (taggedValue z) a
    have hm : PowerSeries.map (jointAtEpsilonZero (R := RegisterMatrix N)).toRingHom
        (sourceSeriesExp z (-a)) = coefficientExp (jointAtEpsilonZero (taggedValue z)) (-a) :=
      coefficientExp_map jointAtEpsilonZero (taggedValue z) (-a)
    rw [hp, hm]
    exact coefficientExp_const_conjugation _ _ a (projected_taggedValue_commute z target)

/-- Every positive time coefficient is zero under the formal inner-variable projection. -/
theorem sourceSeriesConjList_epsilon_projection_coeff_zero {N : ℕ}
    (xs : List (TaggedStage N)) (target : TaggedStage N) (a : ℝ)
    (n : ℕ) (hn : 0 < n) :
    jointAtEpsilonZero (PowerSeries.coeff n
      (sourceSeriesConjList xs a (PowerSeries.C (taggedValue target)))) = 0 := by
  have h := congrArg (PowerSeries.coeff n)
    (sourceSeriesConjList_epsilon_projection xs target a)
  simpa only [PowerSeries.coeff_map, PowerSeries.coeff_C,
    if_neg (Nat.ne_of_gt hn)] using! h

/-- This bridge only uses the normed assumptions already present in the
existing coupling evaluator. No norm on a polynomial ring is required. -/
theorem jointAtCoupling_coeff_zero_projection {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    (p : Joint R) (g : ℝ) :
    (jointAtCoupling g p).coeff 0 = polynomialEval g (jointAtEpsilonZero p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
  | monomial n q =>
    rw [jointAtCoupling_monomial, Polynomial.coeff_smul,
      jointAtEpsilonZero_monomial, polynomialEval_monomial]

/-- The exact hz premise required by jointEval_epsilon_bound, for every
positive time coefficient and every real coupling. -/
theorem sourceSeriesConjList_epsilon_constant_zero {N : ℕ} (xs : List (TaggedStage N))
    (target : TaggedStage N) (n : ℕ) (hn : 0 < n) (g : ℝ) :
    (jointAtCoupling g (PowerSeries.coeff n
      (sourceSeriesConjList xs 1 (PowerSeries.C (taggedValue target))))).coeff 0 = 0 := by
  rw [jointAtCoupling_coeff_zero_projection,
    sourceSeriesConjList_epsilon_projection_coeff_zero xs target 1 n hn, map_zero]

/-- The target and prefix are the original signed Suzuki occurrences. -/
theorem originalPrefix_epsilon_constant_zero (N k : ℕ)
    (j : Fin (taggedStages N k).length) (n : ℕ) (hn : 0 < n) (g : ℝ) :
    (jointAtCoupling g (PowerSeries.coeff n
      (sourceSeriesConjList ((taggedStages N k).take j.val) 1
        (PowerSeries.C (taggedValue ((taggedStages N k).get j)))))).coeff 0 = 0 :=
  sourceSeriesConjList_epsilon_constant_zero _ _ n hn g

#print axioms jointAtEpsilonZero
#print axioms jointAtEpsilonZero_coeff
#print axioms jointAtEpsilonZero_monomial
#print axioms jointAtEpsilonZero_C
#print axioms jointAtEpsilonZero_epsilonShift
#print axioms projected_taggedValue_commute
#print axioms sourceSeriesConjList_epsilon_projection
#print axioms sourceSeriesConjList_epsilon_projection_coeff_zero
#print axioms jointAtCoupling_coeff_zero_projection
#print axioms sourceSeriesConjList_epsilon_constant_zero
#print axioms originalPrefix_epsilon_constant_zero
end TrotterNonquadraticResearch
