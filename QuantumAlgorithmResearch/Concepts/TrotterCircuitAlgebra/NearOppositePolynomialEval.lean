module

public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.NearOppositePolynomialMass

@[expose] public section
open Qatlib.Concepts.TrotterFormula.GeneralOrder
/-! Central real evaluation, derivative and uniform epsilon tails of matrix
polynomials. The coefficient ring need not commute. -/
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000
noncomputable section
namespace TrotterNearOppositeResearch
open Polynomial
open scoped Classical BigOperators

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R]

def polynomialEval (ε : ℝ) : Polynomial R →ₐ[ℝ] R :=
  Polynomial.eval₂AlgHom (AlgHom.id ℝ R) (algebraMap ℝ R ε)
    (fun a => (Algebra.commutes ε a).symm)

theorem polynomialEval_sum (p : Polynomial R) (ε : ℝ) :
    polynomialEval ε p = p.sum (fun n a => ε^n • a) := by
  change p.eval₂ (RingHom.id R) (algebraMap ℝ R ε)=_
  rw [Polynomial.eval₂_eq_sum]
  simp only [RingHom.id_apply,Algebra.algebraMap_eq_smul_one,_root_.smul_pow,
    one_pow,mul_smul_comm,mul_one]

@[simp] theorem polynomialEval_monomial (n : ℕ) (a : R) (ε : ℝ) :
    polynomialEval ε (Polynomial.monomial n a)=ε^n • a := by
  rw [polynomialEval_sum]
  simp

@[simp] theorem polynomialEval_C (a : R) (ε : ℝ) :
    polynomialEval ε (Polynomial.C a)=a := by
  rw [polynomialEval_sum]
  simp

@[simp] theorem polynomialEval_zero (p : Polynomial R) : polynomialEval 0 p=p.coeff 0 := by
  change p.eval₂ (RingHom.id R) (algebraMap ℝ R 0)=_
  simp

theorem polynomialEval_hasDerivAt (p : Polynomial R) :
    HasDerivAt (fun ε : ℝ => polynomialEval ε p) (p.coeff 1) 0 := by
  have h := HasDerivAt.fun_sum (u := p.support) (fun n _ =>
    (hasDerivAt_pow n (0 : ℝ)).smul_const (p.coeff n))
  have hs : (∑ n ∈ p.support,((n : ℝ)*0^(n-1)) • p.coeff n)=p.coeff 1 := by
    by_cases h1 : 1 ∈ p.support
    · rw [Finset.sum_eq_single_of_mem 1 h1]
      · simp
      · intro n _ hn
        by_cases h0 : n=0
        · subst n; simp
        · have hn1 : n-1 ≠ 0 := by omega
          simp [hn1]
    · have hc : p.coeff 1=0 := Polynomial.notMem_support_iff.mp h1
      rw [hc]
      apply Finset.sum_eq_zero
      intro n hn
      have hn1 : n ≠ 1 := by intro h; subst n; exact h1 hn
      by_cases h0 : n=0
      · subst n; simp
      · have hnp : n-1 ≠ 0 := by omega
        simp [hnp]
  rw [hs] at h
  simpa only [polynomialEval_sum,Polynomial.sum_def] using! h

/-- If the first q coefficients vanish, evaluation gains exactly |epsilon|^q
on the unit interval, without paying for the polynomial degree. -/
theorem polynomialEval_order_bound (p : Polynomial R) (q : ℕ) (ε : ℝ)
    (hε : |ε| ≤ 1) (hz : ∀ n < q,p.coeff n=0) :
    ‖polynomialEval ε p‖ ≤ |ε|^q * polynomialMass p := by
  rw [polynomialEval_sum,Polynomial.sum_def]
  calc
    _ ≤ ∑ n ∈ p.support,‖ε^n • p.coeff n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ p.support,|ε|^q * ‖p.coeff n‖ := by
      apply Finset.sum_le_sum
      intro n hn
      have hqn : q ≤ n := by
        by_contra h
        exact (Polynomial.mem_support_iff.mp hn) (hz n (by omega))
      rw [norm_smul,Real.norm_eq_abs,abs_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (abs_nonneg ε) hε hqn) (norm_nonneg _)
    _ = _ := by simp only [polynomialMass,Polynomial.sum_def,Finset.mul_sum]

theorem polynomialEval_linear_remainder (p : Polynomial R) (ε : ℝ)
    (hε : |ε| ≤ 1) (hz : p.coeff 0=0) :
    ‖polynomialEval ε p-ε • p.coeff 1‖ ≤ ε^2 * polynomialMass p := by
  have he : polynomialEval ε (p.erase 1)=polynomialEval ε p-ε • p.coeff 1 := by
    have h := congrArg (polynomialEval ε) (Polynomial.monomial_add_erase p 1)
    rw [map_add,polynomialEval_monomial,pow_one] at h
    exact eq_sub_of_add_eq' h
  rw [← he]
  have hz' : ∀ n < 2,(p.erase 1).coeff n=0 := by
    intro n hn
    interval_cases n <;> simp [hz]
  calc
    _ ≤ |ε|^2 * polynomialMass (p.erase 1) := polynomialEval_order_bound _ 2 ε hε hz'
    _ ≤ |ε|^2 * polynomialMass p :=
      mul_le_mul_of_nonneg_left (polynomialMass_erase p 1) (sq_nonneg _)
    _ = _ := by rw [sq_abs]

#print axioms polynomialEval_hasDerivAt
#print axioms polynomialEval_order_bound
#print axioms polynomialEval_linear_remainder
end TrotterNearOppositeResearch
