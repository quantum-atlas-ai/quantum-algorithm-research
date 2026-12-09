module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2CoherenceContractions
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2ThetaModel
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2CoherenceTransport
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly

@[expose] public section

/-! # Complete entry calculation on both four-dimensional coherence sectors

The first model is precisely the full entry formula after substituting
the actual shared Theta matrix and the six-proposal cross contraction.
The final actual bridge supplies those substitutions from the source Gram.
All calculations here hold for arbitrary real thermal parameters.
-/


namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators

noncomputable def tfim2CohGapQuarterMinus (x y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -tfim2CohHalfA x y, y / 2, -x / 2;
    tfim2CohHalfA x y, 0, x / 2, -y / 2;
    -y / 2, -x / 2, 0, -tfim2CohHalfB x y;
    x / 2, y / 2, tfim2CohHalfB x y, 0]

noncomputable def tfim2CohGapQuarterPlus (x y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -tfim2CohHalfB x y, -y / 2, -x / 2;
    tfim2CohHalfB x y, 0, x / 2, y / 2;
    y / 2, -x / 2, 0, -tfim2CohHalfA x y;
    x / 2, -y / 2, tfim2CohHalfA x y, 0]

theorem tfim2CohGapQuarterMinus_eq (x y : ℝ) (i j : Fin 4) :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2ThermalLam x y) (tfim2CohMinusCoord i) -
      Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2ThermalLam x y) (tfim2CohMinusCoord j)) / 4 =
        tfim2CohGapQuarterMinus x y i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Qatlib.Concepts.GibbsSource.SourceForms.fullNu, tfim2ThermalLam, tfim2CohMinusCoord,
      tfim2CohGapQuarterMinus, tfim2CohHalfA, tfim2CohHalfB] <;> ring

theorem tfim2CohGapQuarterPlus_eq (x y : ℝ) (i j : Fin 4) :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2ThermalLam x y) (tfim2CohPlusCoord i) -
      Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2ThermalLam x y) (tfim2CohPlusCoord j)) / 4 =
        tfim2CohGapQuarterPlus x y i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Qatlib.Concepts.GibbsSource.SourceForms.fullNu, tfim2ThermalLam, tfim2CohPlusCoord,
      tfim2CohGapQuarterPlus, tfim2CohHalfA, tfim2CohHalfB] <;> ring

noncomputable def tfim2CohGaussianMinus (x y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let k := x ^ 2 / 4 + y ^ 2 / 2
  let v := 3 * x ^ 2 / 4
  !![0, 2 * (tfim2CohHalfA x y) ^ 2, k, v;
    2 * (tfim2CohHalfA x y) ^ 2, 0, v, k;
    k, v, 0, 2 * (tfim2CohHalfB x y) ^ 2;
    v, k, 2 * (tfim2CohHalfB x y) ^ 2, 0]

noncomputable def tfim2CohGaussianPlus (x y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let k := x ^ 2 / 4 + y ^ 2 / 2
  let v := 3 * x ^ 2 / 4
  !![0, 2 * (tfim2CohHalfB x y) ^ 2, k, v;
    2 * (tfim2CohHalfB x y) ^ 2, 0, v, k;
    k, v, 0, 2 * (tfim2CohHalfA x y) ^ 2;
    v, k, 2 * (tfim2CohHalfA x y) ^ 2, 0]

theorem tfim2CohGaussianMinus_eq (x y : ℝ) (i j : Fin 4) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight 1
      (tfim2ThermalLam x y (tfim2CohMinusCoord j).1 -
        tfim2ThermalLam x y (tfim2CohMinusCoord i).1)
      (tfim2ThermalLam x y (tfim2CohMinusCoord j).2 -
        tfim2ThermalLam x y (tfim2CohMinusCoord i).2) =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-tfim2CohGaussianMinus x y i j) := by
  unfold Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight
  congr 2
  fin_cases i <;> fin_cases j <;>
    simp [tfim2ThermalLam, tfim2CohMinusCoord,
      tfim2CohGaussianMinus, tfim2CohHalfA, tfim2CohHalfB] <;> ring

theorem tfim2CohGaussianPlus_eq (x y : ℝ) (i j : Fin 4) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight 1
      (tfim2ThermalLam x y (tfim2CohPlusCoord j).1 -
        tfim2ThermalLam x y (tfim2CohPlusCoord i).1)
      (tfim2ThermalLam x y (tfim2CohPlusCoord j).2 -
        tfim2ThermalLam x y (tfim2CohPlusCoord i).2) =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-tfim2CohGaussianPlus x y i j) := by
  unfold Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight
  congr 2
  fin_cases i <;> fin_cases j <;>
    simp [tfim2ThermalLam, tfim2CohPlusCoord,
      tfim2CohGaussianPlus, tfim2CohHalfA, tfim2CohHalfB] <;> ring

theorem tfim2CohCrossPhase_eq (x y : ℝ) (p q : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) :
    Real.cosh (((tfim2ThermalLam x y q.1 - tfim2ThermalLam x y p.1) -
      (tfim2ThermalLam x y q.2 - tfim2ThermalLam x y p.2)) / 4) =
      Real.cosh ((Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2ThermalLam x y) p -
        Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2ThermalLam x y) q) / 4) := by
  have he : ((tfim2ThermalLam x y q.1 - tfim2ThermalLam x y p.1) -
      (tfim2ThermalLam x y q.2 - tfim2ThermalLam x y p.2)) / 4 =
      -((Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2ThermalLam x y) p - Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2ThermalLam x y) q) / 4) := by
    unfold Qatlib.Concepts.GibbsSource.SourceForms.fullNu
    ring
  rw [he, Real.cosh_neg]

noncomputable def tfim2CohPlainEntryModel (x y u t : ℝ)
    (coord : Fin 4 → Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) (cross : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ := fun i j =>
  let p := coord i
  let q := coord j
  let ε := tfim2ThermalLam x y
  (if p.2 = q.2 then tfim2PlainThetaModel x y u t p.1 q.1 else 0) +
    (if p.1 = q.1 then tfim2PlainThetaModel x y u t q.2 p.2 else 0) -
    ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight 1 (ε q.1 - ε p.1) (ε q.2 - ε p.2) *
      Real.cosh (((ε q.1 - ε p.1) - (ε q.2 - ε p.2)) / 4) : ℝ) : ℂ) * cross i j

noncomputable def tfim2CohDifferenceEntryModel (x y u t : ℝ)
    (coord : Fin 4 → Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) (cross : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ := fun i j =>
  (((3 / 2 : ℝ) - 1 / Real.cosh ((Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2ThermalLam x y) (coord i) -
    Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2ThermalLam x y) (coord j)) / 4) : ℝ) : ℂ) *
      tfim2CohPlainEntryModel x y u t coord cross i j

def tfim2CohSixReal (d0 f0 g z d1 f1 : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(d0 : ℂ), (f0 : ℂ), (g : ℂ), (z : ℂ);
    (f0 : ℂ), (d0 : ℂ), (z : ℂ), (g : ℂ);
    (g : ℂ), (z : ℂ), (d1 : ℂ), (f1 : ℂ);
    (z : ℂ), (g : ℂ), (f1 : ℂ), (d1 : ℂ)]

noncomputable def tfim2CohMinusPlainClosed (x y u t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) • tfim2CohSixReal
    (tfim2ThetaD0 x y u t + tfim2ThetaD1 x y)
    (-2 * t * Real.exp (-2 * (tfim2CohHalfA x y) ^ 2) * Real.cosh (tfim2CohHalfA x y))
    (-2 * u * Real.exp (-(x ^ 2 / 4 + y ^ 2 / 2)) * Real.cosh (y / 2))
    (tfim2ThetaOff x u t)
    (tfim2ThetaD1 x y + tfim2ThetaD3 x y u t)
    (2 * t * Real.exp (-2 * (tfim2CohHalfB x y) ^ 2) * Real.cosh (tfim2CohHalfB x y))

noncomputable def tfim2CohPlusPlainClosed (x y u t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) • tfim2CohSixReal
    (tfim2ThetaD0 x y u t + tfim2ThetaD2 x y)
    (2 * t * Real.exp (-2 * (tfim2CohHalfB x y) ^ 2) * Real.cosh (tfim2CohHalfB x y))
    (2 * u * Real.exp (-(x ^ 2 / 4 + y ^ 2 / 2)) * Real.cosh (y / 2))
    (tfim2ThetaOff x u t)
    (tfim2ThetaD2 x y + tfim2ThetaD3 x y u t)
    (-2 * t * Real.exp (-2 * (tfim2CohHalfA x y) ^ 2) * Real.cosh (tfim2CohHalfA x y))

set_option maxHeartbeats 1600000 in
theorem tfim2CohMinusPlainEntry_eq_closed (x y u t : ℝ) :
    tfim2CohPlainEntryModel x y u t tfim2CohMinusCoord (tfim2CohMinusCross u t) =
      tfim2CohMinusPlainClosed x y u t := by
  ext i j
  simp only [tfim2CohPlainEntryModel, tfim2CohGaussianMinus_eq,
    tfim2CohCrossPhase_eq, tfim2CohGapQuarterMinus_eq]
  fin_cases i <;> fin_cases j <;>
    simp [tfim2CohMinusPlainClosed, tfim2CohSixReal, tfim2CohMinusCross,
      tfim2CohGaussianMinus, tfim2CohGapQuarterMinus, tfim2CohMinusCoord,
      tfim2PlainThetaModel, Matrix.smul_apply, smul_eq_mul, neg_div,
      -Complex.ofReal_exp] <;> ring

set_option maxHeartbeats 1600000 in
theorem tfim2CohPlusPlainEntry_eq_closed (x y u t : ℝ) :
    tfim2CohPlainEntryModel x y u t tfim2CohPlusCoord (tfim2CohPlusCross u t) =
      tfim2CohPlusPlainClosed x y u t := by
  ext i j
  simp only [tfim2CohPlainEntryModel, tfim2CohGaussianPlus_eq,
    tfim2CohCrossPhase_eq, tfim2CohGapQuarterPlus_eq]
  fin_cases i <;> fin_cases j <;>
    simp [tfim2CohPlusPlainClosed, tfim2CohSixReal, tfim2CohMinusCross,
      tfim2CohPlusCross, tfim2CohGaussianPlus, tfim2CohGapQuarterPlus, tfim2CohPlusCoord,
      tfim2PlainThetaModel, Matrix.smul_apply, smul_eq_mul, neg_div,
      -Complex.ofReal_exp] <;> ring

noncomputable def tfim2CohDampedThetaOff (x u t : ℝ) : ℝ :=
  -u * t * Real.exp (-(x ^ 2) / 2) * Real.sinh (x / 2) * tfim2OddEta (x / 2)

noncomputable def tfim2CohMinusClosed (x y u t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) • tfim2CohSixReal
    ((tfim2ThetaD0 x y u t + tfim2ThetaD1 x y) / 2)
    (-t * tfim2CohFa x y) (-u * tfim2CohM x y) (tfim2CohDampedThetaOff x u t)
    ((tfim2ThetaD1 x y + tfim2ThetaD3 x y u t) / 2) (t * tfim2CohFb x y)

noncomputable def tfim2CohPlusClosed (x y u t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) • tfim2CohSixReal
    ((tfim2ThetaD0 x y u t + tfim2ThetaD2 x y) / 2)
    (t * tfim2CohFb x y) (u * tfim2CohM x y) (tfim2CohDampedThetaOff x u t)
    ((tfim2ThetaD2 x y + tfim2ThetaD3 x y u t) / 2) (-t * tfim2CohFa x y)

private theorem tfim2Coh_exp_two (z : ℝ) :
    Real.exp (-2 * z ^ 2) = Real.exp (-(z ^ 2)) * Real.exp (-(z ^ 2)) := by
  rw [← Real.exp_add]
  congr 1
  ring

private theorem tfim2Coh_exp_mixed (x y : ℝ) :
    Real.exp (-(x ^ 2 / 4 + y ^ 2 / 2)) =
      Real.exp (-((tfim2CohHalfA x y) ^ 2 + (tfim2CohHalfB x y) ^ 2) / 2) *
        Real.exp (-((y / 2) ^ 2)) := by
  rw [← Real.exp_add]
  congr 1
  unfold tfim2CohHalfA tfim2CohHalfB
  ring

private theorem tfim2Coh_exp_three (x : ℝ) :
    Real.exp (-3 * x ^ 2 / 4) =
      Real.exp (-(x ^ 2) / 2) * Real.exp (-((x / 2) ^ 2)) := by
  rw [← Real.exp_add]
  congr 1
  ring

set_option maxHeartbeats 1800000 in
theorem tfim2CohMinusEntry_eq_closed (x y u t : ℝ) :
    tfim2CohDifferenceEntryModel x y u t tfim2CohMinusCoord (tfim2CohMinusCross u t) =
      tfim2CohMinusClosed x y u t := by
  unfold tfim2CohDifferenceEntryModel
  rw [tfim2CohMinusPlainEntry_eq_closed]
  ext i j
  rw [tfim2CohGapQuarterMinus_eq]
  simp only [tfim2CohMinusPlainClosed, tfim2CohMinusClosed, tfim2CohSixReal,
    tfim2ThetaOff, tfim2Coh_exp_two, tfim2Coh_exp_mixed, tfim2Coh_exp_three]
  fin_cases i <;> fin_cases j <;>
    simp [tfim2CohGapQuarterMinus, tfim2CohFa, tfim2CohFb, tfim2CohA, tfim2CohB,
      tfim2CohQa, tfim2CohQb, tfim2CohM, tfim2CohDampedThetaOff, tfim2OddEta,
      Matrix.smul_apply, smul_eq_mul, neg_div, -Complex.ofReal_exp] <;> ring

set_option maxHeartbeats 1800000 in
theorem tfim2CohPlusEntry_eq_closed (x y u t : ℝ) :
    tfim2CohDifferenceEntryModel x y u t tfim2CohPlusCoord (tfim2CohPlusCross u t) =
      tfim2CohPlusClosed x y u t := by
  unfold tfim2CohDifferenceEntryModel
  rw [tfim2CohPlusPlainEntry_eq_closed]
  ext i j
  rw [tfim2CohGapQuarterPlus_eq]
  simp only [tfim2CohPlusPlainClosed, tfim2CohPlusClosed, tfim2CohSixReal,
    tfim2ThetaOff, tfim2Coh_exp_two, tfim2Coh_exp_mixed, tfim2Coh_exp_three]
  fin_cases i <;> fin_cases j <;>
    simp [tfim2CohGapQuarterPlus, tfim2CohFa, tfim2CohFb, tfim2CohA, tfim2CohB,
      tfim2CohQa, tfim2CohQb, tfim2CohM, tfim2CohDampedThetaOff, tfim2OddEta,
      Matrix.smul_apply, smul_eq_mul, neg_div, -Complex.ofReal_exp] <;> ring

private theorem tfim2Coh_exp_thermal_neg (z : ℝ) :
    Real.exp (-(z ^ 2) - z) = Real.exp (-(z ^ 2)) * Real.exp (-z) := by
  rw [← Real.exp_add]
  congr 1

set_option maxHeartbeats 1800000 in
theorem tfim2CohMinusClosed_conjugate (x y u t : ℝ) :
    tfim2CohTransposeBasisᴴ * tfim2CohMinusClosed x y u t * tfim2CohTransposeBasis =
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) • tfim2CohJoin
        (tfim2CohXYMinus x y t u 1 + tfim2CohZ x t u 1 (Real.exp (-(y ^ 2) - y)))
        (tfim2CohXYMinus x y t u (-1) + tfim2CohZ x t u (-1) (Real.exp (-(y ^ 2) - y))) := by
  unfold tfim2CohMinusClosed tfim2CohSixReal
  rw [Matrix.mul_smul, Matrix.smul_mul, tfim2CohTransposeBasis_conj_six]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tfim2CohJoin, tfim2CohXYMinus, tfim2CohZ, fullRealSymmTwo,
      tfim2ThetaD0, tfim2ThetaD1, tfim2ThetaD3, tfim2CohDampedThetaOff,
      tfim2CohA, tfim2CohB, Real.cosh_eq, tfim2Coh_exp_thermal_neg,
      Real.exp_add, -Complex.ofReal_exp] <;> ring

set_option maxHeartbeats 1800000 in
theorem tfim2CohPlusClosed_conjugate (x y u t : ℝ) :
    tfim2CohTransposeBasisᴴ * tfim2CohPlusClosed x y u t * tfim2CohTransposeBasis =
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) • tfim2CohJoin
        (tfim2CohXYPlus x y t u 1 + tfim2CohZ x t u 1 (Real.exp (-(y ^ 2) + y)))
        (tfim2CohXYPlus x y t u (-1) + tfim2CohZ x t u (-1) (Real.exp (-(y ^ 2) + y))) := by
  unfold tfim2CohPlusClosed tfim2CohSixReal
  rw [Matrix.mul_smul, Matrix.smul_mul, tfim2CohTransposeBasis_conj_six]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tfim2CohJoin, tfim2CohXYPlus, tfim2CohZ, fullRealSymmTwo,
      tfim2ThetaD0, tfim2ThetaD2, tfim2ThetaD3, tfim2CohDampedThetaOff,
      tfim2CohA, tfim2CohB, Real.cosh_eq, tfim2Coh_exp_thermal_neg,
      Real.exp_add, -Complex.ofReal_exp] <;> ring

end QuantumAlgorithmResearch.GibbsParentHamiltonian
