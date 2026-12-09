module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2OddSector
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight

@[expose] public section

/-! # Strict positivity of the actual odd-swap comparison block

The scalar attenuation bound is consumed from the pinned CKG API. Its
nonnegative two-dimensional residual has a rank-one Gram decomposition.
The final lower bound and positive-definiteness theorem are about the actual
submatrix of `(3/2) H0 - Hg`, through `tfim2OddDifferenceBlock_eq`.

Only this two-dimensional sector is treated here. Positivity of the other
sectors, the complete `3/2` comparison, and kernel uniqueness are not asserted.
-/


namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

/-- The attenuation factor is strictly positive at every real argument. -/
theorem tfim2OddEta_pos (y : ℝ) : 0 < tfim2OddEta y := by
  have hdiv : 2 / Real.cosh y ≤ 2 := by
    apply (div_le_iff₀ (Real.cosh_pos y)).2
    nlinarith [Real.one_le_cosh y]
  unfold tfim2OddEta
  exact mul_pos (Real.exp_pos _) (by linarith)

/-- The pinned sech estimate controls the attenuation at all real
frequencies, using evenness for negative arguments. -/
theorem tfim2OddEta_le_one (y : ℝ) : tfim2OddEta y ≤ 1 := by
  have hkey : 3 - 2 / Real.cosh y ≤ Real.exp (y ^ 2) := by
    by_cases hy : 0 ≤ y
    · exact Qatlib.Concepts.GibbsSource.CkgBounds.three_sub_two_div_cosh_le_exp_sq hy
    · have hneg : 0 ≤ -y := by linarith
      simpa only [Real.cosh_neg, neg_sq] using Qatlib.Concepts.GibbsSource.CkgBounds.three_sub_two_div_cosh_le_exp_sq hneg
  unfold tfim2OddEta
  calc
    Real.exp (-(y ^ 2)) * (3 - 2 / Real.cosh y) ≤
        Real.exp (-(y ^ 2)) * Real.exp (y ^ 2) :=
      mul_le_mul_of_nonneg_left hkey (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem tfim2OddS_pos (J h β : ℝ) : 0 < tfim2OddS J h β := by
  unfold tfim2OddS
  exact add_pos (mul_pos (Real.exp_pos _) (Real.cosh_pos _))
    (mul_pos (Real.exp_pos _) (Real.cosh_pos _))

theorem tfim2OddT_pos (J β : ℝ) : 0 < tfim2OddT J β := by
  unfold tfim2OddT
  exact mul_pos (Real.exp_pos _) (Real.cosh_pos _)

/-- A two-dimensional residual is the sum of a nonnegative multiple of
the identity and a nonnegative multiple of the Gram of `(1,-1)`. -/
private theorem tfim2OddResidual_posSemidef (T η : ℝ)
    (hT : 0 ≤ T) (hη : 0 ≤ η) (hη₁ : η ≤ 1) :
    (!![(T : ℂ), -((T * η : ℝ) : ℂ);
        -((T * η : ℝ) : ℂ), (T : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
  let v : Fin 2 → ℂ := ![1, -1]
  have hI : (((T * (1 - η) : ℝ) : ℂ) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul
      (Complex.zero_le_real.mpr (mul_nonneg hT (sub_nonneg.mpr hη₁)))
  have hV : (((T * η : ℝ) : ℂ) • Matrix.vecMulVec v (star v)).PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star v).smul
      (Complex.zero_le_real.mpr (mul_nonneg hT hη))
  have hsum := hI.add hV
  convert hsum using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [v, Matrix.vecMulVec, Matrix.smul_apply, Matrix.add_apply] <;>
    ring

/-- A strict scalar floor for the actual comparison block, expressed as
positive semidefiniteness of the difference from `ckgC*S` times the identity.
The identity of this block with the physical matrix is explicitly consumed. -/
theorem tfim2OddDifferenceBlock_lowerBound (J h β : ℝ) (hJ : J ≠ 0) :
    (tfim2OddDifferenceBlock J h β -
      ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * tfim2OddS J h β : ℝ) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef := by
  rw [tfim2OddDifferenceBlock_eq J h β hJ]
  have hres :=
    (tfim2OddResidual_posSemidef (tfim2OddT J β) (tfim2OddEta (β * J))
      (tfim2OddT_pos J β).le (tfim2OddEta_pos (β * J)).le
      (tfim2OddEta_le_one (β * J))).smul (Complex.zero_le_real.mpr Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le)
  convert hres using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.sub_apply, Matrix.smul_apply] <;>
    ring

/-- The actual odd-swap sector of the complete comparison matrix is
positive definite, with no additional temperature or field hypothesis. -/
theorem tfim2OddDifferenceBlock_posDef (J h β : ℝ) (hJ : J ≠ 0) :
    (tfim2OddDifferenceBlock J h β).PosDef := by
  have hdiag : (((Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * tfim2OddS J h β : ℝ) : ℂ) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef :=
    Matrix.PosDef.one.smul
      (Complex.zero_lt_real.mpr (mul_pos Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos (tfim2OddS_pos J h β)))
  have hsum := hdiag.add_posSemidef (tfim2OddDifferenceBlock_lowerBound J h β hJ)
  have heq : ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * tfim2OddS J h β : ℝ) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (tfim2OddDifferenceBlock J h β -
        ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * tfim2OddS J h β : ℝ) : ℂ) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      tfim2OddDifferenceBlock J h β := by abel
  rwa [heq] at hsum

end QuantumAlgorithmResearch.GibbsParentHamiltonian
