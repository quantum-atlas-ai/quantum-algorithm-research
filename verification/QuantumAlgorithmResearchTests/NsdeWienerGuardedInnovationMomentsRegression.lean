module

public import QuantumAlgorithmResearch.NsdeWiener.GuardedInnovationMoments

/-!
# Physical quartic and radial sixth tests of guarded Wiener innovations
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerGuardedInnovationMomentsRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators

universe u

private noncomputable def linearReadout {V : Type*} [Fintype V] (a : V → ℝ) : MvPolynomial V ℝ :=
  ∑ i, MvPolynomial.C (a i) * MvPolynomial.X i

private theorem linearReadout_degree {V : Type*} [Fintype V] (a : V → ℝ) :
    (linearReadout a).totalDegree ≤ 1 := by
  unfold linearReadout
  apply (MvPolynomial.totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro i _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C])

private noncomputable def guardedOrdinate {V N : Type*} [Fintype V] [Fintype N]
    (z : Fin 15 → ℝ) (central : V → ℝ) (guard : Fin 15 → V → ℝ)
    (node : N → V → ℝ) (trace : ℝ) : MvPolynomial V ℝ :=
  MvPolynomial.C (-trace) + linearReadout (fun i => central i + ∑ k, z k * guard k i) +
    ∑ n, (linearReadout (node n)) ^ 2

private theorem guardedOrdinate_degree {V N : Type*} [Fintype V] [Fintype N]
    (z : Fin 15 → ℝ) (central : V → ℝ) (guard : Fin 15 → V → ℝ)
    (node : N → V → ℝ) (trace : ℝ) :
    (guardedOrdinate z central guard node trace).totalDegree ≤ 2 := by
  have hLinear : (MvPolynomial.C (-trace) +
      linearReadout (fun i => central i + ∑ k, z k * guard k i)).totalDegree ≤ 2 := by
    apply (MvPolynomial.totalDegree_add _ _).trans
    rw [MvPolynomial.totalDegree_C]
    exact max_le (by decide) ((linearReadout_degree _).trans (by decide))
  have hNodes : (∑ n, (linearReadout (node n)) ^ 2).totalDegree ≤ 2 := by
    apply (MvPolynomial.totalDegree_finsetSum _ _).trans
    apply Finset.sup_le
    intro n _
    exact (MvPolynomial.totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left 2 (linearReadout_degree (node n)))
  unfold guardedOrdinate
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le hLinear hNodes)

/-- The actual physical mixed fourth moment of the terminal abscissa
and the trace-centered guarded ordinate is preserved by matching
tests involving at most twelve distinct innovations. -/
theorem guarded_seed_rule_preserves_mixed_fourth
    {V N : Type*} {I J : Type u} [Fintype V] [Fintype N] [Fintype I] [Fintype J]
    (z : Fin 15 → ℝ) (a central : V → ℝ) (guard : Fin 15 → V → ℝ)
    (node : N → V → ℝ) (trace : ℝ)
    (prob : I → ℝ) (weight : J → ℝ) (seed : I → V → ℝ) (ref : J → V → ℝ)
    (hMatch : ∀ m : V →₀ ℕ, m.support.card ≤ 12 →
      (∑ i, prob i * ∏ v ∈ m.support, seed i v ^ m v) =
        ∑ j, weight j * ∏ v ∈ m.support, ref j v ^ m v) :
    let x (g : V → ℝ) := ∑ v, a v * g v
    let y (g : V → ℝ) := -trace + (∑ v, (central v + ∑ k, z k * guard k v) * g v) +
      ∑ n, (∑ v, node n v * g v) ^ 2
    (∑ i, prob i * ((x (seed i)) ^ 2 * (y (seed i)) ^ 2)) =
      ∑ j, weight j * ((x (ref j)) ^ 2 * (y (ref j)) ^ 2) := by
  let xPoly := linearReadout a
  let yPoly := guardedOrdinate z central guard node trace
  have hx : (xPoly ^ 2).totalDegree ≤ 2 := by
    exact (MvPolynomial.totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left 2 (linearReadout_degree a))
  have hy : (yPoly ^ 2).totalDegree ≤ 4 := by
    exact (MvPolynomial.totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left 2 (guardedOrdinate_degree z central guard node trace))
  have hDegree : (xPoly ^ 2 * yPoly ^ 2).totalDegree ≤ 12 :=
    (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add hx hy).trans (by decide))
  simpa only [xPoly, yPoly, linearReadout, guardedOrdinate, map_sum, map_mul, map_pow, map_add,
    MvPolynomial.eval_C, MvPolynomial.eval_X] using
    guarded_bounded_degree_rule_eq 12 _ hDegree prob weight seed ref hMatch

/-- The seventeen residual coordinates are quadratic polynomials.
Their squared length cubed requires degree twelve, so the same
limited-independence rule preserves the sixth remainder budget. -/
theorem guarded_seed_rule_preserves_radial_sixth
    {V : Type*} {I J : Type u} [Fintype I] [Fintype J]
    (residual : Fin 17 → MvPolynomial V ℝ) (hResidual : ∀ i, (residual i).totalDegree ≤ 2)
    (prob : I → ℝ) (weight : J → ℝ) (seed : I → V → ℝ) (ref : J → V → ℝ)
    (hMatch : ∀ m : V →₀ ℕ, m.support.card ≤ 12 →
      (∑ i, prob i * ∏ v ∈ m.support, seed i v ^ m v) =
        ∑ j, weight j * ∏ v ∈ m.support, ref j v ^ m v) :
    (∑ i, prob i * (∑ k, (MvPolynomial.eval (seed i) (residual k)) ^ 2) ^ 3) =
      ∑ j, weight j * (∑ k, (MvPolynomial.eval (ref j) (residual k)) ^ 2) ^ 3 := by
  have hSq : (∑ k, (residual k) ^ 2).totalDegree ≤ 4 := by
    apply (MvPolynomial.totalDegree_finsetSum _ _).trans
    apply Finset.sup_le
    intro k _
    exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (hResidual k))
  have hDegree : ((∑ k, (residual k) ^ 2) ^ 3).totalDegree ≤ 12 :=
    (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left 3 hSq)
  simpa only [map_pow, map_sum] using
    guarded_bounded_degree_rule_eq 12 _ hDegree prob weight seed ref hMatch

end QuantumAlgorithmResearchTests.NsdeWienerGuardedInnovationMomentsRegression
