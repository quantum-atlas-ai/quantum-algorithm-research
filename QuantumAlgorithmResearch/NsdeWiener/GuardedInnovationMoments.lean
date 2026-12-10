module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic

import QuantumAlgorithmResearch.NsdeWiener.GuardedFourthMomentCubature

/-!

# Limited independence for Gaussian residual polynomials

Every monomial of bounded total degree inspects at most that many
innovations, including when one coordinate occurs more than once.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators

universe u

/-- Two finite rules that agree on all monomial tests involving at
most `order` distinct coordinates agree on every multivariate
polynomial of total degree at most `order`. -/
public theorem guarded_bounded_degree_rule_eq
    {V : Type*} {I J : Type u} [Fintype I] [Fintype J]
    (order : ℕ) (p : MvPolynomial V ℝ) (hDegree : p.totalDegree ≤ order)
    (prob : I → ℝ) (weight : J → ℝ) (innovation : I → V → ℝ) (reference : J → V → ℝ)
    (hMatch : ∀ m : V →₀ ℕ, m.support.card ≤ order →
      (∑ i, prob i * ∏ v ∈ m.support, innovation i v ^ m v) =
        ∑ j, weight j * ∏ v ∈ m.support, reference j v ^ m v) :
    (∑ i, prob i * MvPolynomial.eval (innovation i) p) =
      ∑ j, weight j * MvPolynomial.eval (reference j) p := by
  classical
  have hCard (m : V →₀ ℕ) : m.support.card ≤ m.sum (fun _ e => e) := by
    calc
      m.support.card = ∑ v ∈ m.support, (1 : ℕ) := Finset.card_eq_sum_ones _
      _ ≤ ∑ v ∈ m.support, m v := by
        exact Finset.sum_le_sum fun _ hv =>
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
  have hEval (x : V → ℝ) :
      MvPolynomial.eval x p =
        ∑ m : p.support, p.coeff m.val * ∏ v ∈ m.val.support, x v ^ m.val v := by
    rw [MvPolynomial.eval_eq]
    exact (Finset.sum_coe_sort p.support (fun m =>
      p.coeff m * ∏ v ∈ m.support, x v ^ m v)).symm
  simp_rw [hEval]
  exact guarded_feature_test_eq weight prob
    (fun j (m : p.support) => ∏ v ∈ m.val.support, reference j v ^ m.val v)
    (fun i (m : p.support) => ∏ v ∈ m.val.support, innovation i v ^ m.val v)
    (fun m : p.support => p.coeff m.val) (fun m =>
      hMatch m.val ((hCard m.val).trans ((MvPolynomial.le_totalDegree m.property).trans hDegree)))

end QuantumAlgorithmResearch.NsdeWiener
