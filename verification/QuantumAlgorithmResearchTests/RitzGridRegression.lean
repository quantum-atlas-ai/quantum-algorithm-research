import QuantumAlgorithmResearch.RitzQuantumAccess.Q1Rotation
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GridFourier
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GridZero
open Matrix
open QuantumAlgorithmResearch.RitzQuantumAccess

-- G6: actual orthogonality and rotation, not merely the existence of a matrix.
example (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    (q1Rotation c).transpose * q1Rotation c = 1 ∧
      q1Rotation c * (q1Rotation c).transpose = 1 :=
  q1_rotation_orthogonal c h0 h1

example (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    (q1Rotation c).transpose * Matrix.diagonal ![q1Lambda c, q1Lambda (-c)] *
      q1Rotation c = q1RotatedSymbol c := q1_rotation_symbol c h0 h1

example (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    ((1+c)/2) * Real.sqrt ((2+c)/3) / Real.sqrt ((1+2*c^2)/3) = q1PPlus c ∧
      ((1-c)/2) * Real.sqrt ((2-c)/3) / Real.sqrt ((1+2*c^2)/3) = q1PMinus c :=
  q1_mass_ratio c h0 h1

-- G7: these are the assembled matrices and actual interpolation, not free symbols.
example : q1GridMass 8 *ᵥ q1Wave8Plus =
    ((2 + (q1GridGamma : ℂ))/24) • q1Wave8Plus := q1_grid_mass8_plus
example : q1GridMass 8 *ᵥ q1Wave8Minus =
    ((2 - (q1GridGamma : ℂ))/24) • q1Wave8Minus := q1_grid_mass8_minus
example : q1GridStiffness 8 *ᵥ q1Wave8Plus =
    (16 * (1 - (q1GridGamma : ℂ))) • q1Wave8Plus := q1_grid_stiffness8_plus
example : q1GridStiffness 8 *ᵥ q1Wave8Minus =
    (16 * (1 + (q1GridGamma : ℂ))) • q1Wave8Minus := q1_grid_stiffness8_minus
example : q1GridMass 4 *ᵥ q1Wave4 = (1/6 : ℂ) • q1Wave4 := q1_grid_mass4_wave
example : q1GridStiffness 4 *ᵥ q1Wave4 = (8 : ℂ) • q1Wave4 := q1_grid_stiffness4_wave
example : q1GridInterpolation 4 *ᵥ q1Wave4 =
    ((1 + (q1GridGamma : ℂ))/2) • q1Wave8Plus +
      ((1 - (q1GridGamma : ℂ))/2) • q1Wave8Minus := q1_grid_interpolation8_alias
example : dotProduct (star q1Wave8Plus) q1Wave8Plus = 8 ∧
    dotProduct (star q1Wave8Minus) q1Wave8Minus = 8 ∧
    dotProduct (star q1Wave8Plus) q1Wave8Minus = 0 := q1_grid_wave8_gram
example (j : Fin 8) : q1Wave8Plus j =
    ((q1GridGamma : ℂ) + (q1GridGamma : ℂ) * Complex.I)^j.val := q1_grid_wave8_plus_power j
example (j : Fin 8) : q1Wave8Minus j = (-1 : ℂ)^j.val * q1Wave8Plus j :=
  q1_grid_wave8_minus_alias j

-- G8: Galerkin catches the doubled neighbor on the two-node coarse grid.
example : (q1GridInterpolation 2)ᴴ * q1GridMass 4 * q1GridInterpolation 2 = q1GridMass 2 ∧
    (q1GridInterpolation 2)ᴴ * q1GridStiffness 4 * q1GridInterpolation 2 = q1GridStiffness 2 :=
  q1_grid_galerkin_four
example : (q1GridInterpolation 4)ᴴ * q1GridMass 8 * q1GridInterpolation 4 = q1GridMass 4 ∧
    (q1GridInterpolation 4)ᴴ * q1GridStiffness 8 * q1GridInterpolation 4 = q1GridStiffness 4 :=
  q1_grid_galerkin_eight
example : q1ZeroGridFrameᴴ * q1GridMass 4 * q1ZeroGridFrame = 1 := q1_zero_grid_mass
example : q1ZeroGridFrameᴴ * q1GridStiffness 4 * q1ZeroGridFrame =
    Matrix.diagonal ![0,192] := q1_zero_grid_stiffness
example : q1ZeroGridFrame2Dᴴ * q1ZeroGridMass2D * q1ZeroGridFrame2D = 1 := q1_zero_grid_mass_2d
example : q1ZeroGridOperator = Matrix.diagonal
    (fun k : Fin 2 × Fin 2 => (![0,192] : Fin 2 → ℂ) k.1 + ![0,192] k.2) :=
  q1_zero_grid_operator
example :
    q1ZeroGridOperator * q1ZeroGridPseudoinverse = q1ZeroGridMeanZero ∧
    q1ZeroGridPseudoinverse * q1ZeroGridOperator = q1ZeroGridMeanZero ∧
    q1ZeroGridOperator * q1ZeroGridPseudoinverse * q1ZeroGridOperator = q1ZeroGridOperator ∧
    q1ZeroGridPseudoinverse * q1ZeroGridOperator * q1ZeroGridPseudoinverse = q1ZeroGridPseudoinverse ∧
    q1ZeroGridPseudoinverseᴴ = q1ZeroGridPseudoinverse ∧
    q1ZeroGridMeanZeroᴴ = q1ZeroGridMeanZero := q1_zero_grid_pseudoinverse

-- The three nonconstant aliases survive, including at the zero coarse mode.
example : q1ZeroGridPseudoinverse (0,1) (0,1) = 1/192 ∧
    q1ZeroGridPseudoinverse (1,0) (1,0) = 1/192 ∧
    q1ZeroGridPseudoinverse (1,1) (1,1) = 1/384 ∧
    q1ZeroGridPseudoinverse (0,0) (0,0) = 0 := by
  norm_num [q1ZeroGridPseudoinverse]

-- No accidental loss of the two distinct edges of the two-node periodic mesh.
example : q1GridMass 2 0 1 = 1/6 ∧ q1GridStiffness 2 0 1 = -4 := by
  norm_num [q1GridMass, q1GridStiffness]

example : q1GridStiffness 4 * q1ZeroGridFrame =
    q1GridMass 4 * q1ZeroGridFrame * Matrix.diagonal (![0,192] : Fin 2 → ℂ) := q1_zero_grid_invariant
example : q1ZeroGridStiffness2D * q1ZeroGridFrame2D =
    q1ZeroGridMass2D * q1ZeroGridFrame2D * q1ZeroGridOperator := q1_zero_grid_invariant_2d
example : q1GridInterpolation 2 *ᵥ (fun _ : Fin 2 => (1 : ℂ)) =
    fun i => q1ZeroGridFrame i 0 := q1_zero_grid_coarse_constant

example : (q1ZeroGridOperator * q1ZeroGridPseudoinverse)ᴴ =
    q1ZeroGridOperator * q1ZeroGridPseudoinverse ∧
    (q1ZeroGridPseudoinverse * q1ZeroGridOperator)ᴴ =
      q1ZeroGridPseudoinverse * q1ZeroGridOperator := by
  rw [q1_zero_grid_pseudoinverse.1, q1_zero_grid_pseudoinverse.2.1]
  exact ⟨q1_zero_grid_pseudoinverse.2.2.2.2.2, q1_zero_grid_pseudoinverse.2.2.2.2.2⟩

-- Both endpoints remain legal in the rotation, despite the separate zero-mode branch.
example : (q1Rotation 1).transpose * Matrix.diagonal ![q1Lambda 1, q1Lambda (-1)] *
    q1Rotation 1 = q1RotatedSymbol 1 := q1_rotation_symbol 1 (by norm_num) (by norm_num)
example : (q1Rotation 0).transpose * Matrix.diagonal ![q1Lambda 0, q1Lambda (-0)] *
    q1Rotation 0 = q1RotatedSymbol 0 := q1_rotation_symbol 0 (by norm_num) (by norm_num)

#print axioms q1_rotation_symbol
#print axioms q1_mass_ratio
#print axioms q1_grid_interpolation8_alias
#print axioms q1_grid_wave8_plus_power
#print axioms q1_grid_galerkin_eight
#print axioms q1_zero_grid_pseudoinverse
