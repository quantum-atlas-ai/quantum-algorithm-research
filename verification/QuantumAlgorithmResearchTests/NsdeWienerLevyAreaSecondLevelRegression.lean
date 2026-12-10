module

public import QuantumAlgorithmResearch.NsdeWiener.LevyAreaSecondLevel

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NormNum

/-!
# The hidden area in two overlapping rotation planes
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerLevyAreaSecondLevelRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped Matrix

/-- The unit-speed rotation in the first and second coordinate plane. -/
@[expose]
noncomputable def rotate12 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -1, 0; 1, 0, 0; 0, 0, 0]

/-- The unit-speed rotation in the second and third coordinate plane. -/
@[expose]
noncomputable def rotate23 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, 0, -1; 0, 1, 0]

/-- The effect of reversing only the area is visible from the first
input coordinate to the third output coordinate of the physical word. -/
theorem overlapping_planes_levy_area_reversal (u v area : ℝ) :
    (levyOrderedSecondLevel rotate12 rotate23 u v area -
      levyOrderedSecondLevel rotate12 rotate23 u v (-area)) 2 0 = 2 * area := by
  have hComm : (rotate23 * rotate12 - rotate12 * rotate23) 2 0 = 1 := by
    norm_num [rotate12, rotate23, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
  have h := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 2 0)
    (levy_ordered_second_level_area_reversal rotate12 rotate23 u v area)
  simpa only [Matrix.smul_apply, smul_eq_mul, hComm, mul_one] using h

open scoped BigOperators

/-- For an orthogonal matrix and its transpose, the uniform pair has
quadratic mean displacement. Both actual branches use the physical
matrix product and the same zero-shift identity. -/
theorem rotation_transpose_pair_mean_defect
    (U : Matrix (Fin 3) (Fin 3) ℝ)
    (hLeft : star U * U = 1) (hRight : U * star U = 1) :
    (1 / 2 : ℝ) • (U - 1) + (1 / 2 : ℝ) • (star U - 1) =
      (-(1 / 2 : ℝ)) •
        ((1 / 2 : ℝ) • (star (U - 1) * (U - 1)) +
         (1 / 2 : ℝ) • (star (star U - 1) * (star U - 1))) := by
  let D (i : Fin 2) : Matrix (Fin 3) (Fin 3) ℝ := if i = 0 then U else star U
  let weight (_i : Fin 2) : ℝ := 1 / 2
  have hOrth (i : Fin 2) : star (D i) * D i = 1 := by
    by_cases hi : i = 0
    · simpa only [D, ite_eq_left hi] using hLeft
    · simpa only [D, ite_eq_right hi, star_star] using hRight
  have hMean : (∑ i, weight i • star (D i)) = ∑ i, weight i • D i := by
    simp [Fin.sum_univ_two, D, weight, add_comm]
  simpa [Fin.sum_univ_two, D, weight] using orthogonal_mean_defect_eq D weight hOrth hMean

end QuantumAlgorithmResearchTests.NsdeWienerLevyAreaSecondLevelRegression
