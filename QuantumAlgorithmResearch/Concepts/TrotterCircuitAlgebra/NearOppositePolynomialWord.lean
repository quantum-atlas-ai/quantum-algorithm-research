module

public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.NearOppositePolynomialEval
public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.ConnectedIsingCoefficientSeries
public import Qatlib.Concepts.TrotterFormula.SuzukiFourth.SuzukiFourthOrderConsumers

@[expose] public section
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.SuzukiFourth
/-! The finite normalized time coefficients have a dimension-free L1
epsilon-coefficient majorant. No Banach norm on polynomials is installed. -/
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 3000000
noncomputable section
namespace TrotterNearOppositeResearch
open TrotterConnectedIsingResearch

open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [NormOneClass R]

def polynomialListMass (xs : List (Polynomial R)) : ℝ := (xs.map polynomialMass).sum

omit [NormedAlgebra ℝ R] [NormOneClass R] in
theorem polynomialListMass_nonneg (xs : List (Polynomial R)) : 0 ≤ polynomialListMass xs := by
  unfold polynomialListMass
  exact List.sum_nonneg fun x hx => by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact polynomialMass_nonneg p

theorem scalar_exp_convolution (a b : ℝ) (n : ℕ) :
    (∑ kl ∈ Finset.antidiagonal n,
      (a^kl.1/(kl.1.factorial : ℝ)) * (b^kl.2/(kl.2.factorial : ℝ))) =
        (a+b)^n/(n.factorial : ℝ) := by
  have h := congrArg (PowerSeries.coeff n) (coefficientExp_add (1 : ℝ) a b)
  simpa only [PowerSeries.coeff_mul,coefficientExp_coeff,one_pow,smul_eq_mul,mul_one] using! h

theorem polynomialExp_coefficient_mass (p : Polynomial R) (n : ℕ) :
    polynomialMass (PowerSeries.coeff n (coefficientExp p 1)) ≤
      polynomialMass p^n/(n.factorial : ℝ) := by
  rw [coefficientExp_coeff,polynomialMass_smul]
  have hf : 0 ≤ (n.factorial : ℝ)⁻¹ := by positivity
  simp only [one_pow,one_div,abs_of_nonneg hf]
  rw [div_eq_mul_inv,mul_comm (polynomialMass p^n)]
  exact mul_le_mul_of_nonneg_left (polynomialMass_pow p n) hf

theorem polynomialWord_coefficient_mass (xs : List (Polynomial R)) (n : ℕ) :
    polynomialMass (PowerSeries.coeff n (coefficientWord xs)) ≤
      polynomialListMass xs^n/(n.factorial : ℝ) := by
  induction xs generalizing n with
  | nil =>
    have h1 : polynomialMass (1 : Polynomial R)=1 := by
      rw [← Polynomial.C_1,polynomialMass_C,norm_one]
    cases n <;> simp [coefficientWord,polynomialListMass,h1]
  | cons p xs ih =>
    change polynomialMass (PowerSeries.coeff n (coefficientExp p 1 * coefficientWord xs)) ≤ _
    rw [PowerSeries.coeff_mul]
    calc
      _ ≤ ∑ kl ∈ Finset.antidiagonal n,polynomialMass
          (PowerSeries.coeff kl.1 (coefficientExp p 1) *
            PowerSeries.coeff kl.2 (coefficientWord xs)) := polynomialMass_sum _ _
      _ ≤ ∑ kl ∈ Finset.antidiagonal n,
          (polynomialMass p^kl.1/(kl.1.factorial : ℝ)) *
            (polynomialListMass xs^kl.2/(kl.2.factorial : ℝ)) := by
        apply Finset.sum_le_sum
        intro kl _
        have hp := polynomialMass_nonneg p
        exact (polynomialMass_mul _ _).trans
          (mul_le_mul (polynomialExp_coefficient_mass p kl.1) (ih kl.2)
            (polynomialMass_nonneg _) (by positivity))
      _ = (polynomialMass p+polynomialListMass xs)^n/(n.factorial : ℝ) :=
        scalar_exp_convolution _ _ _
      _ = _ := by simp only [polynomialListMass,List.map_cons,List.sum_cons]

omit [NormedAlgebra ℝ R] [NormOneClass R] in
theorem polynomialListMass_append (xs ys : List (Polynomial R)) :
    polynomialListMass (xs++ys)=polynomialListMass xs+polynomialListMass ys := by
  simp only [polynomialListMass,List.map_append,List.sum_append]

omit [NormOneClass R] in
theorem polynomialListMass_smul (xs : List (Polynomial R)) (a : ℝ) :
    polynomialListMass (xs.map fun p => a • p)=|a| * polynomialListMass xs := by
  induction xs with
  | nil => simp [polynomialListMass]
  | cons p xs ih =>
    change polynomialMass (a • p)+polynomialListMass (xs.map fun p => a • p) =
      |a| * (polynomialMass p+polynomialListMass xs)
    rw [polynomialMass_smul,ih,mul_add]

omit [NormedAlgebra ℝ R] [NormOneClass R] in
theorem polynomialListMass_reverse (xs : List (Polynomial R)) :
    polynomialListMass xs.reverse=polynomialListMass xs := by
  simp only [polynomialListMass,List.map_reverse,List.sum_reverse]

/-- An algebra map into actual matrices consumes the same normalized
coefficient recurrence; this is not a new definition of the matrix word. -/
theorem coefficientWord_matrix_map {A : Type} [Ring A] [Algebra ℝ A]
    {I : Type} [Fintype I] [DecidableEq I] (f : A →ₐ[ℝ] Matrix I I ℂ)
    (xs : List A) (n : ℕ) :
    f (PowerSeries.coeff n (coefficientWord xs)) = suzukiSeries (xs.map f) n := by
  induction xs generalizing n with
  | nil => cases n <;> simp [coefficientWord]
  | cons X xs ih =>
    change f (PowerSeries.coeff n (coefficientExp X 1 * coefficientWord xs))=_
    rw [PowerSeries.coeff_mul,map_sum]
    simp only [List.map_cons,suzukiSeries]
    apply Finset.sum_congr rfl
    intro kl _
    rw [map_mul,ih,coefficientExp_coeff,map_smul,map_pow]
    simp only [one_pow,one_div]

#print axioms polynomialWord_coefficient_mass
#print axioms polynomialListMass_smul
#print axioms coefficientWord_matrix_map
end TrotterNearOppositeResearch
