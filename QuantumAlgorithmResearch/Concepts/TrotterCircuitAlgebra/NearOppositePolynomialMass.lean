module

public import Qatlib.Concepts.TrotterFormula.GeneralOrder.GeneralTrotterOrderConsumers
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Tactic

@[expose] public section
open Qatlib.Concepts.TrotterFormula.GeneralOrder
/-! Coefficient L1 mass of the actual epsilon polynomials.
Matrix coefficients keep their original noncommutative product. -/
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000
noncomputable section
namespace TrotterNearOppositeResearch
open Polynomial
open scoped Classical BigOperators

variable {R : Type} [NormedRing R]

def polynomialMass (p : Polynomial R) : ℝ := p.sum fun _ a => ‖a‖

theorem polynomialMass_nonneg (p : Polynomial R) : 0 ≤ polynomialMass p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

@[simp] theorem polynomialMass_zero : polynomialMass (0 : Polynomial R)=0 := by
  simp [polynomialMass]

@[simp] theorem polynomialMass_monomial (n : ℕ) (a : R) :
    polynomialMass (Polynomial.monomial n a)=‖a‖ := by
  simp [polynomialMass]

@[simp] theorem polynomialMass_C (a : R) : polynomialMass (Polynomial.C a)=‖a‖ := by
  simp [polynomialMass]

theorem polynomialMass_add (p q : Polynomial R) :
    polynomialMass (p+q) ≤ polynomialMass p+polynomialMass q := by
  let s := p.support ∪ q.support
  have hp : p.support ⊆ s := Finset.subset_union_left
  have hq : q.support ⊆ s := Finset.subset_union_right
  have hpq : (p+q).support ⊆ s := Polynomial.support_add
  unfold polynomialMass
  rw [Polynomial.sum_eq_of_subset (fun _ a => ‖a‖) (by simp) hp,
    Polynomial.sum_eq_of_subset (fun _ a => ‖a‖) (by simp) hq,
    Polynomial.sum_eq_of_subset (fun _ a => ‖a‖) (by simp) hpq,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  simpa only [Polynomial.coeff_add] using! norm_add_le (p.coeff n) (q.coeff n)

theorem polynomialMass_sum {ι : Type} (s : Finset ι) (f : ι → Polynomial R) :
    polynomialMass (∑ i ∈ s,f i) ≤ ∑ i ∈ s,polynomialMass (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (polynomialMass_add _ _).trans (add_le_add le_rfl ih)

theorem polynomialMass_mul (p q : Polynomial R) :
    polynomialMass (p*q) ≤ polynomialMass p*polynomialMass q := by
  rw [Polynomial.mul_eq_sum_sum]
  calc
    _ ≤ ∑ i ∈ p.support,polynomialMass (q.sum fun j a =>
        Polynomial.monomial (i+j) (p.coeff i*a)) := polynomialMass_sum _ _
    _ ≤ ∑ i ∈ p.support,∑ j ∈ q.support,‖p.coeff i*q.coeff j‖ := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Polynomial.sum_def,polynomialMass_monomial] using!
        polynomialMass_sum q.support (fun j => Polynomial.monomial (i+j) (p.coeff i*q.coeff j))
    _ ≤ ∑ i ∈ p.support,∑ j ∈ q.support,‖p.coeff i‖*‖q.coeff j‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum fun j _ => norm_mul_le _ _
    _ = polynomialMass p*polynomialMass q := by
      simp only [polynomialMass,Polynomial.sum_def]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]

theorem polynomialMass_pow (p : Polynomial R) [NormOneClass R] (n : ℕ) :
    polynomialMass (p^n) ≤ polynomialMass p^n := by
  induction n with
  | zero =>
    simp only [pow_zero,← Polynomial.C_1,polynomialMass_C,norm_one]
    exact le_rfl
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (polynomialMass_mul _ _).trans
      (mul_le_mul_of_nonneg_right ih (polynomialMass_nonneg _))

theorem polynomialMass_smul [NormedAlgebra ℝ R] (a : ℝ) (p : Polynomial R) :
    polynomialMass (a • p)=|a| * polynomialMass p := by
  unfold polynomialMass
  rw [Polynomial.sum_smul_index' _ _ _ (by simp)]
  simp only [norm_smul,Real.norm_eq_abs,Polynomial.sum_def,Finset.mul_sum]

@[simp] theorem polynomialMass_neg (p : Polynomial R) : polynomialMass (-p)=polynomialMass p := by
  unfold polynomialMass
  simp only [Polynomial.sum_def,Polynomial.support_neg,Polynomial.coeff_neg,norm_neg]

theorem polynomialMass_sub (p q : Polynomial R) :
    polynomialMass (p-q) ≤ polynomialMass p+polynomialMass q := by
  simpa only [sub_eq_add_neg,polynomialMass_neg] using! polynomialMass_add p (-q)

theorem polynomialMass_erase (p : Polynomial R) (i : ℕ) :
    polynomialMass (p.erase i) ≤ polynomialMass p := by
  unfold polynomialMass
  simp only [Polynomial.sum_def,Polynomial.support_erase]
  calc
    _ = ∑ j ∈ p.support.erase i,‖p.coeff j‖ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Polynomial.erase_ne p (Finset.mem_erase.mp hj).1]
    _ ≤ ∑ j ∈ p.support,‖p.coeff j‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => norm_nonneg _)

#print axioms polynomialMass_add
#print axioms polynomialMass_mul
#print axioms polynomialMass_pow
#print axioms polynomialMass_smul
#print axioms polynomialMass_erase
end TrotterNearOppositeResearch
