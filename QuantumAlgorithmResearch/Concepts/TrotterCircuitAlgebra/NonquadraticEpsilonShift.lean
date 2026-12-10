module

public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.NonquadraticJointMass
public import Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorSource.InterleavedSuzukiFactorization
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Tactic

@[expose] public section
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
/-! Multiplication by the central inner polynomial variable is injective,
including over the noncommutative matrix coefficient ring. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNonquadraticResearch
open Polynomial Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical

section

def epsilonShift {N : ℕ} (q : Joint (RegisterMatrix N)) : Joint (RegisterMatrix N) :=
  Polynomial.C (Polynomial.X : Polynomial (RegisterMatrix N)) * q

@[simp] theorem epsilonShift_zero (N : ℕ) : epsilonShift (0 : Joint (RegisterMatrix N)) = 0 := by
  simp only [epsilonShift, mul_zero]

@[simp] theorem epsilonShift_neg {N : ℕ} (q : Joint (RegisterMatrix N)) :
    epsilonShift (-q) = -epsilonShift q := by
  unfold epsilonShift
  have hneg (r : Joint (RegisterMatrix N)) : -r = (-1 : ℝ) • r := by
    apply Polynomial.ext
    intro n
    apply Polynomial.ext
    intro m
    simp only [Polynomial.coeff_neg, Polynomial.coeff_smul]
    exact (neg_one_smul ℝ _).symm
  rw [hneg q, mul_smul_comm]
  exact (hneg _).symm

@[simp] theorem epsilonShift_const {N : ℕ} (M : RegisterMatrix N) :
    epsilonShift (Polynomial.C (Polynomial.C M)) =
      Polynomial.C (Polynomial.monomial 1 M) := by
  simp only [epsilonShift, ← Polynomial.C_mul, Polynomial.X,
    Polynomial.monomial_mul_C, one_mul]

@[simp] theorem epsilonShift_coupling {N : ℕ} (M : RegisterMatrix N) :
    epsilonShift (Polynomial.monomial 1 (Polynomial.C M)) =
      Polynomial.monomial 1 (Polynomial.monomial 1 M) := by
  simp only [epsilonShift, Polynomial.C_mul_monomial, Polynomial.X,
    Polynomial.monomial_mul_C, one_mul]

end

theorem epsilonShift_injective (N : ℕ) :
    Function.Injective (epsilonShift : Joint (RegisterMatrix N) → Joint (RegisterMatrix N)) := by
  intro p q h
  apply Polynomial.ext
  intro n
  apply Polynomial.ext
  intro m
  have hc := congrArg (fun r : Joint (RegisterMatrix N) => (r.coeff n).coeff (m+1)) h
  simpa only [epsilonShift, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul] using! hc

@[simp] theorem epsilonShift_eq_zero_iff {N : ℕ} (q : Joint (RegisterMatrix N)) :
    epsilonShift q = 0 ↔ q = 0 := by
  constructor
  · intro h
    apply epsilonShift_injective N
    exact h.trans (epsilonShift_zero N).symm
  · rintro rfl
    exact epsilonShift_zero N

private theorem epsilon_variable_commute {N : ℕ} (p : Joint (RegisterMatrix N)) :
    Commute (Polynomial.C (Polynomial.X : Polynomial (RegisterMatrix N))) p := by
  change _ * _ = _ * _
  apply Polynomial.ext
  intro n
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_mul_C]
  exact (Polynomial.commute_X (p.coeff n)).eq

theorem mul_epsilonShift {N : ℕ} (p q : Joint (RegisterMatrix N)) :
    p * epsilonShift q = epsilonShift (p*q) := by
  unfold epsilonShift
  rw [← mul_assoc, ← (epsilon_variable_commute p).eq, mul_assoc]

theorem epsilonShift_mul {N : ℕ} (p q : Joint (RegisterMatrix N)) :
    epsilonShift p * q = epsilonShift (p*q) := by
  unfold epsilonShift
  exact mul_assoc _ _ _

theorem epsilonShift_sub {N : ℕ} (p q : Joint (RegisterMatrix N)) :
    epsilonShift (p-q) = epsilonShift p - epsilonShift q := by
  have hsub : p-q = p + -q := by abel
  calc
    _ = epsilonShift (p + -q) := congrArg epsilonShift hsub
    _ = epsilonShift p + epsilonShift (-q) := by simp only [epsilonShift, mul_add]
    _ = epsilonShift p - epsilonShift q := by rw [epsilonShift_neg]; abel

theorem epsilonShift_commutator {N : ℕ} (p q : Joint (RegisterMatrix N)) :
    p * epsilonShift q - epsilonShift q * p = epsilonShift (p*q-q*p) := by
  rw [mul_epsilonShift, epsilonShift_mul, epsilonShift_sub]

theorem commute_epsilonShift_iff {N : ℕ} (p q : Joint (RegisterMatrix N)) :
    Commute p (epsilonShift q) ↔ Commute p q := by
  change p * epsilonShift q = epsilonShift q * p ↔ p*q = q*p
  rw [mul_epsilonShift, epsilonShift_mul]
  exact (epsilonShift_injective N).eq_iff

theorem epsilonShift_commutator_eq_zero_iff {N : ℕ} (p q : Joint (RegisterMatrix N)) :
    p * epsilonShift q - epsilonShift q * p = 0 ↔ p*q-q*p = 0 := by
  rw [epsilonShift_commutator, epsilonShift_eq_zero_iff]

#print axioms epsilonShift_injective
#print axioms epsilonShift_eq_zero_iff
#print axioms mul_epsilonShift
#print axioms epsilonShift_mul
#print axioms epsilonShift_sub
#print axioms epsilonShift_commutator
#print axioms commute_epsilonShift_iff
#print axioms epsilonShift_commutator_eq_zero_iff
end TrotterNonquadraticResearch
