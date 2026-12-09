module

public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.NearOppositePolynomialEval

@[expose] public section
open Qatlib.Concepts.TrotterFormula.GeneralOrder

/-! Two central real parameters over the actual noncommutative coefficient
ring. The outer variable is g and the inner variable is epsilon. No norm
instance on either polynomial ring is introduced. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNonquadraticResearch
open Polynomial TrotterNearOppositeResearch
open scoped Classical BigOperators

abbrev Joint (R : Type) [Semiring R] := Polynomial (Polynomial R)

variable {R : Type} [NormedRing R]

def jointMass (p : Joint R) : ℝ := p.sum fun _ q => polynomialMass q

theorem jointMass_nonneg (p : Joint R) : 0 ≤ jointMass p :=
  Finset.sum_nonneg fun _ _ => polynomialMass_nonneg _

@[simp] theorem jointMass_zero : jointMass (0 : Joint R) = 0 := by
  simp [jointMass]

@[simp] theorem jointMass_C (q : Polynomial R) :
    jointMass (Polynomial.C q) = polynomialMass q := by
  simp [jointMass]

@[simp] theorem jointMass_monomial (n : ℕ) (q : Polynomial R) :
    jointMass (Polynomial.monomial n q) = polynomialMass q := by
  simp [jointMass]

theorem jointMass_add (p q : Joint R) :
    jointMass (p+q) ≤ jointMass p + jointMass q := by
  let s := p.support ∪ q.support
  have hp : p.support ⊆ s := Finset.subset_union_left
  have hq : q.support ⊆ s := Finset.subset_union_right
  have hpq : (p+q).support ⊆ s := Polynomial.support_add
  unfold jointMass
  rw [Polynomial.sum_eq_of_subset (fun _ a => polynomialMass a) (by simp) hp,
    Polynomial.sum_eq_of_subset (fun _ a => polynomialMass a) (by simp) hq,
    Polynomial.sum_eq_of_subset (fun _ a => polynomialMass a) (by simp) hpq,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  simpa only [Polynomial.coeff_add] using! polynomialMass_add (p.coeff n) (q.coeff n)

theorem jointMass_sum {ι : Type} (s : Finset ι) (f : ι → Joint R) :
    jointMass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, jointMass (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (jointMass_add _ _).trans (add_le_add le_rfl ih)

theorem jointMass_mul (p q : Joint R) :
    jointMass (p*q) ≤ jointMass p * jointMass q := by
  rw [Polynomial.mul_eq_sum_sum]
  calc
    _ ≤ ∑ i ∈ p.support, jointMass (q.sum fun j a =>
        Polynomial.monomial (i+j) (p.coeff i*a)) := jointMass_sum _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, polynomialMass (p.coeff i*q.coeff j) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Polynomial.sum_def, jointMass_monomial] using!
        jointMass_sum q.support
          (fun j => Polynomial.monomial (i+j) (p.coeff i*q.coeff j))
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support,
        polynomialMass (p.coeff i) * polynomialMass (q.coeff j) := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum fun j _ => polynomialMass_mul _ _
    _ = jointMass p * jointMass q := by
      simp only [jointMass, Polynomial.sum_def]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]

@[simp] theorem jointMass_neg (p : Joint R) : jointMass (-p) = jointMass p := by
  unfold jointMass
  simp only [Polynomial.sum_def, Polynomial.support_neg, Polynomial.coeff_neg,
    polynomialMass_neg]

theorem jointMass_sub (p q : Joint R) :
    jointMass (p-q) ≤ jointMass p + jointMass q := by
  simpa only [sub_eq_add_neg, jointMass_neg] using! jointMass_add p (-q)

theorem jointMass_smul [NormedAlgebra ℝ R] (a : ℝ) (p : Joint R) :
    jointMass (a • p) = |a| * jointMass p := by
  unfold jointMass
  rw [Polynomial.sum_smul_index' _ _ _ (by simp)]
  simp only [polynomialMass_smul, Polynomial.sum_def, Finset.mul_sum]

/-- A commutator estimate for joint coefficients, without a polynomial norm. -/
theorem jointMass_comm (p q : Joint R) :
    jointMass (p*q-q*p) ≤ 2 * jointMass p * jointMass q := by
  calc
    _ ≤ jointMass (p*q) + jointMass (q*p) := jointMass_sub _ _
    _ ≤ jointMass p * jointMass q + jointMass q * jointMass p :=
      add_le_add (jointMass_mul _ _) (jointMass_mul _ _)
    _ = _ := by ring

variable [NormedAlgebra ℝ R]

/-- Evaluate the outer coupling variable using central real scalars. -/
def jointAtCoupling (g : ℝ) : Joint R →ₐ[ℝ] Polynomial R :=
  Polynomial.eval₂AlgHom (AlgHom.id ℝ (Polynomial R))
    (algebraMap ℝ (Polynomial R) g) (fun q => (Algebra.commutes g q).symm)

theorem jointAtCoupling_sum (p : Joint R) (g : ℝ) :
    jointAtCoupling g p = p.sum (fun n q => g^n • q) := by
  change p.eval₂ (RingHom.id (Polynomial R)) (algebraMap ℝ (Polynomial R) g) = _
  rw [Polynomial.eval₂_eq_sum]
  simp only [RingHom.id_apply, Algebra.algebraMap_eq_smul_one, _root_.smul_pow,
    one_pow, mul_smul_comm, mul_one]

@[simp] theorem jointAtCoupling_C (q : Polynomial R) (g : ℝ) :
    jointAtCoupling g (Polynomial.C q) = q := by
  rw [jointAtCoupling_sum]
  simp

@[simp] theorem jointAtCoupling_monomial (n : ℕ) (q : Polynomial R) (g : ℝ) :
    jointAtCoupling g (Polynomial.monomial n q) = g^n • q := by
  rw [jointAtCoupling_sum]
  simp

@[simp] theorem jointAtCoupling_zero (p : Joint R) :
    jointAtCoupling 0 p = p.coeff 0 := by
  change p.eval₂ (RingHom.id (Polynomial R)) (algebraMap ℝ (Polynomial R) 0) = _
  simp

/-- Evaluate g first, then epsilon, so every normed coefficient is in R. -/
def jointEval (ε g : ℝ) : Joint R →ₐ[ℝ] R :=
  (polynomialEval ε).comp (jointAtCoupling g)

theorem jointEval_apply (p : Joint R) (ε g : ℝ) :
    jointEval ε g p = polynomialEval ε (jointAtCoupling g p) := rfl

@[simp] theorem jointEval_C (q : Polynomial R) (ε g : ℝ) :
    jointEval ε g (Polynomial.C q) = polynomialEval ε q := by
  simp [jointEval]

@[simp] theorem jointEval_monomial (n : ℕ) (q : Polynomial R) (ε g : ℝ) :
    jointEval ε g (Polynomial.monomial n q) = g^n • polynomialEval ε q := by
  simp [jointEval]

theorem jointAtCoupling_mass_le (p : Joint R) (g : ℝ) (hg : |g| ≤ 1) :
    polynomialMass (jointAtCoupling g p) ≤ jointMass p := by
  rw [jointAtCoupling_sum, Polynomial.sum_def]
  calc
    _ ≤ ∑ n ∈ p.support, polynomialMass (g^n • p.coeff n) := polynomialMass_sum _ _
    _ = ∑ n ∈ p.support, |g|^n * polynomialMass (p.coeff n) := by
      simp only [polynomialMass_smul, abs_pow]
    _ ≤ ∑ n ∈ p.support, polynomialMass (p.coeff n) := by
      apply Finset.sum_le_sum
      intro n _
      have hpow : |g|^n ≤ 1 := by
        simpa using! pow_le_pow_of_le_one (abs_nonneg g) hg (Nat.zero_le n)
      exact (mul_le_mul_of_nonneg_right hpow (polynomialMass_nonneg _)).trans_eq (one_mul _)
    _ = jointMass p := rfl

/-- Removing the outer constant coefficient gains the coupling factor. -/
theorem jointAtCoupling_difference_mass_le (p : Joint R) (g : ℝ) (hg : |g| ≤ 1) :
    polynomialMass (jointAtCoupling g p-jointAtCoupling 0 p) ≤ |g| * jointMass p := by
  have he : jointAtCoupling g p-jointAtCoupling 0 p =
      ∑ n ∈ p.support, (g^n-(0 : ℝ)^n) • p.coeff n := by
    simp only [jointAtCoupling_sum, Polynomial.sum_def, sub_smul, Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ n ∈ p.support, polynomialMass ((g^n-(0 : ℝ)^n) • p.coeff n) :=
      polynomialMass_sum _ _
    _ ≤ ∑ n ∈ p.support, |g| * polynomialMass (p.coeff n) := by
      apply Finset.sum_le_sum
      intro n _
      by_cases hn : n = 0
      · subst n
        simp only [pow_zero, sub_self, zero_smul, polynomialMass_zero]
        exact mul_nonneg (abs_nonneg g) (polynomialMass_nonneg _)
      · have hpow : |g|^n ≤ |g| := by
          simpa only [pow_one] using!
            pow_le_pow_of_le_one (abs_nonneg g) hg (Nat.one_le_iff_ne_zero.mpr hn)
        rw [zero_pow hn, sub_zero, polynomialMass_smul, abs_pow]
        exact mul_le_mul_of_nonneg_right hpow (polynomialMass_nonneg _)
    _ = |g| * jointMass p := by
      simp only [jointMass, Polynomial.sum_def, Finset.mul_sum]

theorem jointEval_epsilon_bound (p : Joint R) (ε g : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1)
    (hz : (jointAtCoupling g p).coeff 0 = 0) :
    ‖jointEval ε g p‖ ≤ |ε| * jointMass p := by
  rw [jointEval_apply]
  have hzero : ∀ n < 1, (jointAtCoupling g p).coeff n = 0 := by
    intro n hn
    have he : n = 0 := by omega
    subst n
    exact hz
  have he := polynomialEval_order_bound (jointAtCoupling g p) 1 ε hε hzero
  simp only [pow_one] at he
  exact he.trans (mul_le_mul_of_nonneg_left (jointAtCoupling_mass_le p g hg) (abs_nonneg ε))

#print axioms jointMass_nonneg
#print axioms jointMass_zero
#print axioms jointMass_C
#print axioms jointMass_monomial
#print axioms jointMass_add
#print axioms jointMass_sum
#print axioms jointMass_mul
#print axioms jointMass_neg
#print axioms jointMass_sub
#print axioms jointMass_smul
#print axioms jointMass_comm
#print axioms jointAtCoupling_sum
#print axioms jointAtCoupling_C
#print axioms jointAtCoupling_monomial
#print axioms jointAtCoupling_zero
#print axioms jointEval_apply
#print axioms jointEval_C
#print axioms jointEval_monomial
#print axioms jointAtCoupling_mass_le
#print axioms jointAtCoupling_difference_mass_le
#print axioms jointEval_epsilon_bound
end TrotterNonquadraticResearch
