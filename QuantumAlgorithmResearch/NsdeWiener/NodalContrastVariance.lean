module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Probability.Moments.Variance

/-!

# Separated nodal averages and independent Gaussian increments
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- The coefficient of increment `k` in a difference of two weighted nodal
averages. Increment `k` contributes precisely to nodes after `k`. -/
@[expose] public noncomputable def nodalContrastCoefficient
    (nodes : Finset ℕ) (early late : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ nodes, if k < j then late j - early j else 0

/-- Every gap increment contributes its full variance to a nodal contrast.
The late weights have unit mass and all lie after each gap increment.
The early weights make no contribution to increments in the gap. -/
public theorem nodal_contrast_gap_variance_floor
    (nodes increments gap : Finset ℕ) (early late : ℕ → ℝ) (h : ℝ)
    (hh : 0 ≤ h) (hGap : gap ⊆ increments)
    (hLateMass : ∑ j ∈ nodes, late j = 1)
    (hEarly : ∀ k ∈ gap, ∀ j ∈ nodes, k < j → early j = 0)
    (hLate : ∀ k ∈ gap, ∀ j ∈ nodes, j ≤ k → late j = 0) :
    h * (gap.card : ℝ) ≤ h * ∑ k ∈ increments, (nodalContrastCoefficient nodes early late k) ^ 2 := by
  have hOne (k : ℕ) (hk : k ∈ gap) : nodalContrastCoefficient nodes early late k = 1 := by
    unfold nodalContrastCoefficient
    calc
      _ = ∑ j ∈ nodes, late j := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hkj : k < j
        · rw [ite_eq_left hkj, hEarly k hk j hj hkj, sub_zero]
        · rw [ite_eq_right hkj, hLate k hk j hj (Nat.le_of_not_gt hkj)]
      _ = _ := hLateMass
  apply mul_le_mul_of_nonneg_left _ hh
  calc
    (gap.card : ℝ) = ∑ _ ∈ gap, (1 : ℝ) := by simp
    _ = ∑ k ∈ gap, (nodalContrastCoefficient nodes early late k) ^ 2 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hOne k hk, one_pow]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hGap (fun _ _ _ => sq_nonneg _)

/-- For square-integrable independent increments of variance `h`, the
actual variance of a weighted nodal contrast is bounded below by the
variance of all increments in its gap. Gaussianity is unnecessary for
this variance estimate. -/
public theorem variance_nodal_contrast_ge_gap
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (nodes increments gap : Finset ℕ) (early late : ℕ → ℝ) (h : ℝ)
    (X : ℕ → Ω → ℝ)
    (hh : 0 ≤ h) (hGap : gap ⊆ increments)
    (hLateMass : ∑ j ∈ nodes, late j = 1)
    (hEarly : ∀ k ∈ gap, ∀ j ∈ nodes, k < j → early j = 0)
    (hLate : ∀ k ∈ gap, ∀ j ∈ nodes, j ≤ k → late j = 0)
    (hX : ∀ k ∈ increments, MemLp (X k) 2 μ)
    (hIndep : Set.Pairwise (↑increments : Set ℕ) fun i j => IndepFun (X i) (X j) μ)
    (hVar : ∀ k ∈ increments, variance (X k) μ = h) :
    h * (gap.card : ℝ) ≤ variance
      (∑ k ∈ increments, fun ω => nodalContrastCoefficient nodes early late k * X k ω) μ := by
  let Y : ℕ → Ω → ℝ := fun k ω => nodalContrastCoefficient nodes early late k * X k ω
  change _ ≤ variance (∑ k ∈ increments, Y k) μ
  have hY (k : ℕ) (hk : k ∈ increments) : MemLp (Y k) 2 μ := (hX k hk).const_mul _
  have hMeas (k : ℕ) : Measurable (fun x : ℝ => nodalContrastCoefficient nodes early late k * x) :=
    measurable_const.mul measurable_id
  have hYIndep : Set.Pairwise (↑increments : Set ℕ) fun i j => IndepFun (Y i) (Y j) μ := by
    intro i hi j hj hij
    exact (hIndep hi hj hij).comp (hMeas i) (hMeas j)
  calc
    _ ≤ h * ∑ k ∈ increments, (nodalContrastCoefficient nodes early late k) ^ 2 :=
      nodal_contrast_gap_variance_floor nodes increments gap early late h hh hGap hLateMass hEarly hLate
    _ = ∑ k ∈ increments, variance (Y k) μ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      change _ = variance (fun ω => nodalContrastCoefficient nodes early late k * X k ω) μ
      rw [variance_const_mul, hVar k hk]
      exact mul_comm _ _
    _ = _ := (IndepFun.variance_sum (s := increments) (X := Y) hY hYIndep).symm

end QuantumAlgorithmResearch.NsdeWiener
