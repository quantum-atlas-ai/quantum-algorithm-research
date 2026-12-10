import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
/-!
# Finite convex comparison before averaging a selected score

This module supplies a finite linear-algebra bridge. In the matching
application, membership in the integral matching polytope must separately
provide the convex coefficients and candidate vectors. No graph, matching,
Gaussian, or quantum-state property is asserted here.

The sample consumers apply the comparison at each sample first. The selected
score and all candidate data may depend on that same sample; no independence
assumption occurs. Nonnegative sample weights are enough, so probability
distributions are a special case without an unnecessary normalization premise.

-/

open scoped BigOperators

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive

/-- A linear score of a finite convex combination cannot exceed a bound shared
by all candidates. Edge weights can have either sign. -/
theorem convex_score_le_selected {I E : Type*} [Fintype I] [Fintype E]
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (v : I → E → ℝ) (w : E → ℝ) (b : ℝ)
    (hmax : ∀ i, ∑ e, w e * v i e ≤ b) :
    ∑ e, w e * (∑ i, p i * v i e) ≤ b := by
  classical
  calc
    ∑ e, w e * (∑ i, p i * v i e) =
        ∑ i, p i * (∑ e, w e * v i e) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _hi
      apply Finset.sum_congr rfl
      intro e _he
      exact mul_left_comm (w e) (p i) (v i e)
    _ ≤ ∑ i, p i * b :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmax i) (hp i)
    _ = b := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Apply the finite convex comparison before averaging over samples.
The convex coefficients, candidates, edge weights, and selected bound may all
depend on the sample. The weights `q` need not sum to one. -/
theorem sample_convex_score_le_selected {Ω I E : Type*}
    [Fintype Ω] [Fintype I] [Fintype E]
    (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω)
    (p : Ω → I → ℝ) (hp : ∀ ω i, 0 ≤ p ω i)
    (hsum : ∀ ω, ∑ i, p ω i = 1)
    (v : Ω → I → E → ℝ) (w : Ω → E → ℝ) (b : Ω → ℝ)
    (hmax : ∀ ω i, ∑ e, w ω e * v ω i e ≤ b ω) :
    ∑ ω, q ω * (∑ e, w ω e * (∑ i, p ω i * v ω i e)) ≤
      ∑ ω, q ω * b ω := by
  classical
  apply Finset.sum_le_sum
  intro ω _hω
  exact mul_le_mul_of_nonneg_left
    (convex_score_le_selected (p ω) (hp ω) (hsum ω) (v ω) (w ω) (b ω) (hmax ω))
    (hq ω)

/-- A selector depending on the entire sample can be compared to a convex
combination at that same sample. This is a direct consumer of the previous
lemma, with the bound instantiated by the actual selected candidate score. -/
theorem sample_convex_score_le_selector_score {Ω I E : Type*}
    [Fintype Ω] [Fintype I] [Fintype E]
    (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω)
    (p : Ω → I → ℝ) (hp : ∀ ω i, 0 ≤ p ω i)
    (hsum : ∀ ω, ∑ i, p ω i = 1)
    (v : Ω → I → E → ℝ) (w : Ω → E → ℝ) (select : Ω → I)
    (hselect : ∀ ω i, ∑ e, w ω e * v ω i e ≤
      ∑ e, w ω e * v ω (select ω) e) :
    ∑ ω, q ω * (∑ e, w ω e * (∑ i, p ω i * v ω i e)) ≤
      ∑ ω, q ω * (∑ e, w ω e * v ω (select ω) e) := by
  exact sample_convex_score_le_selected q hq p hp hsum v w
    (fun ω => ∑ e, w ω e * v ω (select ω) e) hselect

/-- Keeping the positive part equals keeping the signed value and adding its
negative tail. This identity makes no probabilistic assumption. -/
theorem max_zero_eq_add_max_neg_zero (d : ℝ) :
    max d 0 = d + max (-d) 0 := by
  rcases le_total d 0 with hd | hd
  · rw [max_eq_right hd, max_eq_left (neg_nonneg.mpr hd)]
    exact (add_neg_cancel d).symm
  · rw [max_eq_left hd, max_eq_right (neg_nonpos.mpr hd), add_zero]

/-- Finite weighted form of the positive-part identity. In a probability
application the last sum is the negative-tail gain; this algebraic equality
itself does not require nonnegative or normalized weights. -/
theorem sample_max_zero_eq_signed_add_negative_tail {Ω : Type*} [Fintype Ω]
    (q d : Ω → ℝ) :
    (∑ ω, q ω * max (d ω) 0) =
      (∑ ω, q ω * d ω) + ∑ ω, q ω * max (-d ω) 0 := by
  classical
  calc
    (∑ ω, q ω * max (d ω) 0) =
        ∑ ω, q ω * (d ω + max (-d ω) 0) := by
      apply Finset.sum_congr rfl
      intro ω _hω
      exact congrArg (fun x : ℝ => q ω * x) (max_zero_eq_add_max_neg_zero (d ω))
    _ = (∑ ω, q ω * d ω) + ∑ ω, q ω * max (-d ω) 0 := by
      simp only [mul_add, Finset.sum_add_distrib]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive
