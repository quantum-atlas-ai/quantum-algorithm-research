module

public import QuantumAlgorithmResearch.NsdeWiener.GuardedResidualCubature

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Physical mixed moment of the twenty-six guarded atoms
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerGuardedResidualCubatureRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators

/-- The physical ordinate increment of a residual parameter vector has
one constant term and eleven contributions multiplied by protected
normal coordinates. -/
def guardedOrdinateIncrement (z : Fin 11 → ℝ) (column : Fin 13 → ℝ) : ℝ :=
  column 1 + ∑ j, z j * column j.succ.succ

/-- With the endpoint coordinate and the ten protected coordinates held
fixed, the symmetric thirteen-column rule reproduces the mixed moment
of the two physical terminal coordinates. -/
theorem guarded_physical_mixed_moment
    (x y : ℝ) (z : Fin 11 → ℝ) (factor : Fin 13 → Fin 13 → ℝ) :
    (∑ i, ((x + Real.sqrt 13 * factor i 0) *
      (y + Real.sqrt 13 * guardedOrdinateIncrement z (factor i)) +
      (x - Real.sqrt 13 * factor i 0) *
        (y - Real.sqrt 13 * guardedOrdinateIncrement z (factor i)))) / 26 =
      x * y + ∑ i, factor i 0 * guardedOrdinateIncrement z (factor i) := by
  have hMoment := symmetric_column_rule_bilinear x y (Real.sqrt 13)
    (fun i : Fin 13 => factor i 0) (fun i => guardedOrdinateIncrement z (factor i))
  norm_num [Fintype.card_fin, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)] at hMoment ⊢
  exact hMoment

/-- This quadratic approximant is the average of the two physical
endpoint products for one signed cubature column. -/
noncomputable def guardedProductPair (x y : ℝ) (z : Fin 11 → ℝ) (column : Fin 13 → ℝ) : ℝ :=
  ((x + Real.sqrt 13 * column 0) * (y + Real.sqrt 13 * guardedOrdinateIncrement z column) +
    (x - Real.sqrt 13 * column 0) * (y - Real.sqrt 13 * guardedOrdinateIncrement z column)) / 2

/-- Once the physical mixed moment is certified, a finite target rule
and the actual guarded signed pairs differ by only their two errors
relative to that mixed quadratic approximant. -/
theorem guarded_cubature_mixed_approximation_error_le
    {I : Type*} [Fintype I] (w value rX rY budget : I → ℝ)
    (x y : ℝ) (z : Fin 11 → ℝ) (factor : Fin 13 → Fin 13 → ℝ)
    (pairValue pairBudget : Fin 13 → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hReferenceBudget : ∀ i, |value i - (x + rX i) * (y + rY i)| ≤ budget i)
    (hPairBudget : ∀ j, |pairValue j - guardedProductPair x y z (factor j)| ≤ pairBudget j)
    (hReferenceMoment : (∑ i, w i * ((x + rX i) * (y + rY i))) =
      x * y + ∑ j, factor j 0 * guardedOrdinateIncrement z (factor j)) :
    |(∑ i, w i * value i) - (∑ j, (1 / 13 : ℝ) * pairValue j)| ≤
      (∑ i, w i * budget i) + ∑ j, (1 / 13 : ℝ) * pairBudget j := by
  have hPairMoment : (∑ j, (1 / 13 : ℝ) * guardedProductPair x y z (factor j)) =
      x * y + ∑ j, factor j 0 * guardedOrdinateIncrement z (factor j) := by
    calc
      _ = (∑ j, ((x + Real.sqrt 13 * factor j 0) *
        (y + Real.sqrt 13 * guardedOrdinateIncrement z (factor j)) +
        (x - Real.sqrt 13 * factor j 0) *
          (y - Real.sqrt 13 * guardedOrdinateIncrement z (factor j)))) / 26 := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun j _ => by unfold guardedProductPair; ring)
      _ = _ := guarded_physical_mixed_moment x y z factor
  exact quadratic_rule_comparison_le w value (fun i => (x + rX i) * (y + rY i)) budget
    (fun _ => 1 / 13) pairValue (fun j => guardedProductPair x y z (factor j)) pairBudget
    hw (fun _ => by norm_num) hReferenceBudget hPairBudget
    (hReferenceMoment.trans hPairMoment.symm)

end QuantumAlgorithmResearchTests.NsdeWienerGuardedResidualCubatureRegression
