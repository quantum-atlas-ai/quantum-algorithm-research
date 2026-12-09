module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.ProductStateDomination
public import Qatlib.Concepts.GibbsSource.SourceForms.FullMonomialDomination
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import QuantumAlgorithmResearch.GibbsParentForm.FormAlgebra.PauliCommutantFin
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpaceSechGapTransport

@[expose] public section

/-! # The sharp finite two-frequency CKG comparison

The exact normalized two-frequency comparison constant is strictly below
3/2 for each noncoincident frequency pair. At a coincident pair the two
kernels agree, so the chosen constant is 1. This verifies the scalar
and kernel step in the finite-input strictness argument; it does not assert
the physical exchange-cell gap-selection or limiting-family theorem.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- Exact optimal generalized eigenvalue of the normalized two-frequency
kernel pair at nonzero separation; the coincident pair has the constant 1. -/
noncomputable def twoFrequencySharpConstant (x : ℝ) : ℝ :=
  1 + (1 - (Real.cosh x)⁻¹) / (Real.exp (x ^ 2) - 1)

theorem twoFrequencySharpConstant_zero : twoFrequencySharpConstant 0 = 1 := by
  simp [twoFrequencySharpConstant]

theorem twoFrequencySharpConstant_one_le (x : ℝ) :
    1 ≤ twoFrequencySharpConstant x := by
  have hc : (Real.cosh x)⁻¹ ≤ 1 :=
    (inv_le_one₀ (Real.cosh_pos x)).2 (Real.one_le_cosh x)
  have he : 0 ≤ Real.exp (x ^ 2) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (sq_nonneg x))
  exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hc) he)

/-- The existing ideal two-level function has the same exact scalar formula.
This bridge reuses its proved strict bound rather than duplicating calculus. -/
theorem twoFrequencySharpConstant_eq_ideal (x : ℝ) (hx : x ≠ 0) :
    twoFrequencySharpConstant x = twoLevelRatio (2 * |x|) 0 0 1 := by
  rw [twoLevelRatio_ideal_eq _ _ (mul_ne_zero (by norm_num) (abs_ne_zero.mpr hx))
    (by norm_num)]
  have hq : (2 * |x|) ^ 2 / 4 = x ^ 2 := by nlinarith [sq_abs x]
  have hq2 : (2 * |x|) ^ 2 / 2 = x ^ 2 + x ^ 2 := by nlinarith [sq_abs x]
  have hh : 2 * |x| / 2 = |x| := by ring
  rw [hq, hq2, hh, Real.cosh_abs, Real.exp_neg, Real.exp_neg, Real.exp_add]
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have he : Real.exp (x ^ 2) ≠ 0 := (Real.exp_pos _).ne'
  have hE : Real.exp (x ^ 2) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (sq_pos_of_ne_zero hx))).ne'
  unfold twoFrequencySharpConstant
  field_simp [hc, he, hE]
  ring

theorem twoFrequencySharpConstant_lt_three_halves (x : ℝ) :
    twoFrequencySharpConstant x < (3 / 2 : ℝ) := by
  by_cases hx : x = 0
  · subst x
    rw [twoFrequencySharpConstant_zero]
    norm_num
  · rw [twoFrequencySharpConstant_eq_ideal x hx]
    exact twoLevelRatio_ideal_lt_three_halves (by norm_num)
      (mul_pos (by norm_num) (abs_pos.mpr hx))

theorem twoFrequencySharpConstant_neg (x : ℝ) :
    twoFrequencySharpConstant (-x) = twoFrequencySharpConstant x := by
  simp [twoFrequencySharpConstant]

/-- The exact two-frequency constant decreases strictly with positive
separation. This is usable when a genuine nonzero separation is available. -/
theorem twoFrequencySharpConstant_strictAnti :
    StrictAntiOn twoFrequencySharpConstant (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [twoFrequencySharpConstant_eq_ideal x hx.ne',
    twoFrequencySharpConstant_eq_ideal y hy.ne']
  have hax : |x| = x := abs_of_pos hx
  have hay : |y| = y := abs_of_pos hy
  rw [hax, hay]
  exact twoLevelRatio_ideal_strictAnti (by norm_num : (1 : ℝ) ≠ 0)
    (by change 0 < 2 * x; exact mul_pos two_pos hx)
    (by change 0 < 2 * y; exact mul_pos two_pos hy)
    (by linarith)

/-- The normalized matrix of c(x) P - G; self-weights have been removed
by a positive diagonal congruence. -/
noncomputable def twoFrequencySharpDifference (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = j then twoFrequencySharpConstant x - 1
    else Real.exp (-(x ^ 2)) * (twoFrequencySharpConstant x - (Real.cosh x)⁻¹)

private theorem twoFrequencySharpDifference_off (x : ℝ) (hx : x ≠ 0) :
    Real.exp (-(x ^ 2)) * (twoFrequencySharpConstant x - (Real.cosh x)⁻¹) =
      twoFrequencySharpConstant x - 1 := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have he : Real.exp (x ^ 2) ≠ 0 := (Real.exp_pos _).ne'
  have hE : Real.exp (x ^ 2) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (sq_pos_of_ne_zero hx))).ne'
  rw [Real.exp_neg]
  unfold twoFrequencySharpConstant
  field_simp [hc, he, hE]
  ring

/-- Exact positivity of the sharp two-frequency comparison matrix, including
coincident frequencies. -/
theorem twoFrequencySharpDifference_posSemidef (x : ℝ) :
    (twoFrequencySharpDifference x).PosSemidef := by
  by_cases hx : x = 0
  · subst x
    have hz : twoFrequencySharpDifference 0 = 0 := by
      ext i j
      simp [twoFrequencySharpDifference, twoFrequencySharpConstant_zero]
    rw [hz]
    exact Matrix.PosSemidef.zero
  · have heq : twoFrequencySharpDifference x =
        fun _ _ => twoFrequencySharpConstant x - 1 := by
      ext i j
      simp [twoFrequencySharpDifference, twoFrequencySharpDifference_off x hx]
    rw [heq]
    apply Qatlib.Concepts.GibbsSource.CkgBounds.posSemidef_two_two
    · intro i j
      rfl
    · exact sub_nonneg.mpr (twoFrequencySharpConstant_one_le x)
    · exact sub_nonneg.mpr (twoFrequencySharpConstant_one_le x)
    · exact le_refl _

/-- The sharp matrix inequality is valid for arbitrary complex factor values. -/
theorem twoFrequencySharpDifference_complex_nonneg (x : ℝ) (z : Fin 2 → ℂ) :
    0 ≤ ∑ i, ∑ j, twoFrequencySharpDifference x i j * (star (z i) * z j).re :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullRealKernel_scalar_nonneg _ (twoFrequencySharpDifference_posSemidef x) z

#print axioms twoFrequencySharpConstant_lt_three_halves
#print axioms twoFrequencySharpDifference_posSemidef

end QuantumAlgorithmResearch.GibbsParentHamiltonian
