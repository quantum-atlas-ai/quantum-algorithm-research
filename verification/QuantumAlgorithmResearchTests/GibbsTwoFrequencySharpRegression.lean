import QuantumAlgorithmResearch.GibbsParentHamiltonian.TwoFrequencySharpConstant

/-! Strict literal consumers for the sharp two-frequency kernel.
The physical full-space exchange-cell gap theorem is a separate analytic
result; these consumers deliberately state the finite kernel they check.
-/

set_option autoImplicit false
set_option warningAsError true

open QuantumAlgorithmResearch.GibbsParentHamiltonian
open scoped BigOperators MatrixOrder ComplexOrder

example (x : ℝ) :
    1 + (1 - (Real.cosh x)⁻¹) / (Real.exp (x ^ 2) - 1) < (3 / 2 : ℝ) :=
  twoFrequencySharpConstant_lt_three_halves x

example (x : ℝ) :
    1 ≤ 1 + (1 - (Real.cosh x)⁻¹) / (Real.exp (x ^ 2) - 1) :=
  twoFrequencySharpConstant_one_le x

example : twoFrequencySharpConstant 0 = 1 := twoFrequencySharpConstant_zero

example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hxy : x < y) :
    twoFrequencySharpConstant y < twoFrequencySharpConstant x :=
  twoFrequencySharpConstant_strictAnti hx hy hxy

example (x : ℝ) :
    Matrix.PosSemidef (fun i j : Fin 2 =>
      if i = j then twoFrequencySharpConstant x - 1
      else Real.exp (-(x ^ 2)) *
        (twoFrequencySharpConstant x - (Real.cosh x)⁻¹)) :=
  twoFrequencySharpDifference_posSemidef x

example (x : ℝ) (z : Fin 2 → ℂ) :
    0 ≤ ∑ i, ∑ j,
      (if i = j then twoFrequencySharpConstant x - 1
        else Real.exp (-(x ^ 2)) *
          (twoFrequencySharpConstant x - (Real.cosh x)⁻¹)) *
      (star (z i) * z j).re :=
  twoFrequencySharpDifference_complex_nonneg x z

example : twoFrequencySharpDifference 0 = 0 := by
  ext i j
  simp [twoFrequencySharpDifference, twoFrequencySharpConstant_zero]
