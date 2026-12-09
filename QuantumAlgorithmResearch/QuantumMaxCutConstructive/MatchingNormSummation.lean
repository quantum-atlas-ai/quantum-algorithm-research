import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Unbundled.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Weighted norm summation for a matching spectral induction

This module proves the scalar cancellation step of the proposed general singlet
spectral bound. `Adj` represents the symmetric conflict relation between distinct
edges. A local norm inequality is multiplied by the nonnegative edge weight and
summed; symmetry turns the adjacent-edge double sum into the missing weight in
an exact partition of the edge set.

The local inequalities and positivity of the weighted norm sum remain explicit
hypotheses. This module does not establish them for quantum projectors, construct
a matching algorithm, or prove the general Quantum Max-Cut approximation theorem.
-/

set_option autoImplicit false
open scoped BigOperators

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingNormSummation

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Total weight of indices distinct from `e` and not adjacent to `e`. -/
def disjointWeight (Adj : I → I → Prop) [DecidableRel Adj]
    (w : I → ℝ) (e : I) : ℝ :=
  ∑ f : I, if f ≠ e ∧ ¬ Adj e f then w f else 0

/-- Total weight of indices adjacent to `e`. -/
def adjacentWeight (Adj : I → I → Prop) [DecidableRel Adj]
    (w : I → ℝ) (e : I) : ℝ :=
  ∑ f : I, if Adj e f then w f else 0

/-- Self, disjoint, and adjacent contributions partition all indices exactly. -/
theorem weight_partition (Adj : I → I → Prop) [DecidableRel Adj]
    (hirr : ∀ e : I, ¬ Adj e e) (w : I → ℝ) (e : I) :
    w e + disjointWeight Adj w e + adjacentWeight Adj w e = ∑ f : I, w f := by
  classical
  have hterm : ∀ f : I,
      (if f = e then w f else 0) +
        (if f ≠ e ∧ ¬ Adj e f then w f else 0) +
        (if Adj e f then w f else 0) = w f := by
    intro f
    by_cases hfe : f = e
    · subst f
      simp [hirr e]
    · by_cases hadj : Adj e f <;> simp [hfe, hadj]
  calc
    w e + disjointWeight Adj w e + adjacentWeight Adj w e =
        (∑ f : I, if f = e then w f else 0) +
          (∑ f : I, if f ≠ e ∧ ¬ Adj e f then w f else 0) +
          (∑ f : I, if Adj e f then w f else 0) := by
            simp [disjointWeight, adjacentWeight]
    _ = ∑ f : I,
        ((if f = e then w f else 0) +
          (if f ≠ e ∧ ¬ Adj e f then w f else 0) +
          (if Adj e f then w f else 0)) := by
            simp only [Finset.sum_add_distrib]
    _ = ∑ f : I, w f := Finset.sum_congr rfl fun f _ => hterm f

omit [DecidableEq I] in
/-- Reversing a symmetric adjacent-edge sum recovers the adjacent weight at the
second index. No sign or normalization assumptions are needed for this identity. -/
theorem weighted_adjacent_sum_comm (Adj : I → I → Prop) [DecidableRel Adj]
    (hsymm : Symmetric Adj) (w a : I → ℝ) :
    (∑ e : I, w e * (∑ f : I, if Adj e f then w f * a f else 0)) =
      ∑ f : I, w f * a f * adjacentWeight Adj w f := by
  classical
  calc
    (∑ e : I, w e * (∑ f : I, if Adj e f then w f * a f else 0)) =
        ∑ e : I, ∑ f : I, if Adj e f then w e * (w f * a f) else 0 := by
          simp only [Finset.mul_sum, mul_ite, mul_zero]
    _ = ∑ f : I, ∑ e : I, if Adj e f then w e * (w f * a f) else 0 :=
      Finset.sum_comm
    _ = ∑ f : I, ∑ e : I, (w f * a f) * (if Adj f e then w e else 0) := by
      apply Finset.sum_congr rfl
      intro f _
      apply Finset.sum_congr rfl
      intro e _
      by_cases hef : Adj e f
      · have hfe : Adj f e := hsymm hef
        simp only [hef, hfe, if_true]
        ring
      · have hfe : ¬ Adj f e := fun h => hef (hsymm h)
        simp [hef, hfe]
    _ = ∑ f : I, w f * a f * adjacentWeight Adj w f := by
      simp only [adjacentWeight, Finset.mul_sum]

/-- Exact cancellation of the local coefficients appearing in the weighted
projection-norm induction. -/
theorem weighted_step_sum_identity (Adj : I → I → Prop) [DecidableRel Adj]
    (hsymm : Symmetric Adj) (hirr : ∀ e : I, ¬ Adj e e)
    (w a : I → ℝ) (B : ℝ) :
    (∑ e : I, w e *
      ((w e + (disjointWeight Adj w e + B - w e) / 2) * a e +
        (1 / 2 : ℝ) * (∑ f : I, if Adj e f then w f * a f else 0))) =
      (((∑ e : I, w e) + B) / 2) * (∑ e : I, w e * a e) := by
  calc
    (∑ e : I, w e *
      ((w e + (disjointWeight Adj w e + B - w e) / 2) * a e +
        (1 / 2 : ℝ) * (∑ f : I, if Adj e f then w f * a f else 0))) =
        (∑ e : I, (w e * a e) *
          (w e + (disjointWeight Adj w e + B - w e) / 2)) +
        (1 / 2 : ℝ) *
          (∑ e : I, w e * (∑ f : I, if Adj e f then w f * a f else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = (∑ e : I, (w e * a e) *
          (w e + (disjointWeight Adj w e + B - w e) / 2)) +
        (1 / 2 : ℝ) * (∑ e : I, w e * a e * adjacentWeight Adj w e) := by
      rw [weighted_adjacent_sum_comm Adj hsymm w a]
    _ = ∑ e : I,
        ((w e * a e) * (w e + (disjointWeight Adj w e + B - w e) / 2) +
          (1 / 2 : ℝ) * (w e * a e * adjacentWeight Adj w e)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    _ = ∑ e : I, (((∑ f : I, w f) + B) / 2) * (w e * a e) := by
      apply Finset.sum_congr rfl
      intro e _
      have hp := weight_partition Adj hirr w e
      have hc : w e + (disjointWeight Adj w e + B - w e) / 2 +
          adjacentWeight Adj w e / 2 = ((∑ f : I, w f) + B) / 2 := by
        linarith
      calc
        (w e * a e) * (w e + (disjointWeight Adj w e + B - w e) / 2) +
            (1 / 2 : ℝ) * (w e * a e * adjacentWeight Adj w e) =
            (w e * a e) * (w e + (disjointWeight Adj w e + B - w e) / 2 +
              adjacentWeight Adj w e / 2) := by ring
        _ = (((∑ f : I, w f) + B) / 2) * (w e * a e) := by rw [hc]; ring
    _ = (((∑ e : I, w e) + B) / 2) * (∑ e : I, w e * a e) := by
      rw [Finset.mul_sum]

/-- Scalar kernel of the general matching spectral induction. The local
inequalities and a strictly positive weighted norm sum imply the global bound.
Nonnegativity of `a` is unnecessary once positivity of that sum is supplied. -/
theorem bound_of_weighted_local_inequalities
    (Adj : I → I → Prop) [DecidableRel Adj]
    (hsymm : Symmetric Adj) (hirr : ∀ e : I, ¬ Adj e e)
    (w a : I → ℝ) (hw : ∀ e : I, 0 ≤ w e) (eigenvalue B : ℝ)
    (hlocal : ∀ e : I,
      eigenvalue * a e ≤ (w e + (disjointWeight Adj w e + B - w e) / 2) * a e +
        (1 / 2 : ℝ) * (∑ f : I, if Adj e f then w f * a f else 0))
    (hpositive : 0 < ∑ e : I, w e * a e) :
    eigenvalue ≤ ((∑ e : I, w e) + B) / 2 := by
  have hsum := Finset.sum_le_sum fun e (_he : e ∈ (Finset.univ : Finset I)) =>
    mul_le_mul_of_nonneg_left (hlocal e) (hw e)
  rw [weighted_step_sum_identity Adj hsymm hirr w a B] at hsum
  have hleft : (∑ e : I, w e * (eigenvalue * a e)) =
      eigenvalue * (∑ e : I, w e * a e) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hleft] at hsum
  exact le_of_mul_le_mul_right hsum hpositive

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingNormSummation
