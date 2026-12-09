module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2PopulationScalar
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly

@[expose] public section

/-! # Complete six-coordinate entry calculation in dimensionless variables

The first model is the complete physical entry formula with the shared
Theta coefficients and all six actual proposal contractions substituted.
The finite calculation identifies it with the positive edge model.
The subsequent actual-entry module supplies the physical scaling bridge.
-/


namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

noncomputable def tfim2PopulationGapQuarter (x : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, 0, 0, x / 2, -x / 2;
    0, 0, 0, 0, x / 2, -x / 2;
    0, 0, 0, 0, x / 2, -x / 2;
    0, 0, 0, 0, x / 2, -x / 2;
    -x / 2, -x / 2, -x / 2, -x / 2, 0, -x;
    x / 2, x / 2, x / 2, x / 2, x, 0]

theorem tfim2PopulationGapQuarter_eq (x y : ℝ) (i j : Fin 6) :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2PopulationEnergy x y) (tfim2PopulationCoord i) -
      Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2PopulationEnergy x y) (tfim2PopulationCoord j)) / 4 =
        tfim2PopulationGapQuarter x i j := by
  fin_cases i <;> fin_cases j <;>
    simp [tfim2PopulationGapQuarter, Qatlib.Concepts.GibbsSource.SourceForms.fullNu, tfim2PopulationCoord,
      tfim2PopulationEnergy] <;> ring

noncomputable def tfim2PopulationGaussian (x y : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let a := tfim2CohHalfA x y
  let b := tfim2CohHalfB x y
  let v := 3 * x ^ 2 / 4
  let w := x ^ 2 / 2 + y ^ 2 / 4
  !![0, a ^ 2, b ^ 2, x ^ 2, v, v;
    a ^ 2, 0, y ^ 2, b ^ 2, w, w;
    b ^ 2, y ^ 2, 0, a ^ 2, w, w;
    x ^ 2, b ^ 2, a ^ 2, 0, v, v;
    v, w, w, v, 0, 2 * x ^ 2;
    v, w, w, v, 2 * x ^ 2, 0]

set_option maxHeartbeats 2000000 in
theorem tfim2PopulationGaussian_eq (x y : ℝ) (i j : Fin 6) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight 1
        (tfim2PopulationEnergy x y (tfim2PopulationCoord j).1 -
          tfim2PopulationEnergy x y (tfim2PopulationCoord i).1)
        (tfim2PopulationEnergy x y (tfim2PopulationCoord j).2 -
          tfim2PopulationEnergy x y (tfim2PopulationCoord i).2) =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-tfim2PopulationGaussian x y i j) := by
  unfold Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight
  congr 2
  fin_cases i <;> fin_cases j <;>
    simp [tfim2PopulationGaussian, tfim2PopulationCoord,
      tfim2PopulationEnergy, tfim2CohHalfA, tfim2CohHalfB] <;> ring

theorem tfim2PopulationCrossPhase_eq (x y : ℝ) (i j : Fin 6) :
    Real.cosh
        ((tfim2PopulationEnergy x y (tfim2PopulationCoord j).1 -
          tfim2PopulationEnergy x y (tfim2PopulationCoord i).1 -
          tfim2PopulationEnergy x y (tfim2PopulationCoord j).2 +
          tfim2PopulationEnergy x y (tfim2PopulationCoord i).2) / 4) =
      Real.cosh (tfim2PopulationGapQuarter x i j) := by
  have he :
      (tfim2PopulationEnergy x y (tfim2PopulationCoord j).1 -
        tfim2PopulationEnergy x y (tfim2PopulationCoord i).1 -
        tfim2PopulationEnergy x y (tfim2PopulationCoord j).2 +
        tfim2PopulationEnergy x y (tfim2PopulationCoord i).2) / 4 =
      -((Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2PopulationEnergy x y) (tfim2PopulationCoord i) -
        Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2PopulationEnergy x y) (tfim2PopulationCoord j)) / 4) := by
    unfold Qatlib.Concepts.GibbsSource.SourceForms.fullNu
    ring
  rw [he, Real.cosh_neg, tfim2PopulationGapQuarter_eq]

noncomputable def tfim2PopulationCrossRate (x y u t : ℝ) :
    Matrix (Fin 6) (Fin 6) ℂ := fun i j =>
  let a := tfim2PopulationCoord i
  let b := tfim2PopulationCoord j
  let e := tfim2PopulationEnergy x y
  ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight 1 (e b.1 - e a.1) (e b.2 - e a.2) *
    Real.cosh ((e b.1 - e a.1 - e b.2 + e a.2) / 4) : ℝ) : ℂ) *
      tfim2PopulationCross u t i j

noncomputable def tfim2PopulationCrossRateClosed (x y u t : ℝ) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  let qa := tfim2CohQa x y
  let qb := tfim2CohQb x y
  let qx := Real.exp (-(x ^ 2))
  let qy := Real.exp (-(y ^ 2))
  let r : ℝ := 2 * u * t * Real.exp (-3 * x ^ 2 / 4) * Real.cosh (x / 2)
  let v : ℝ := 2 * t ^ 2 * Real.exp (-2 * x ^ 2) * Real.cosh x
  (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) •
    !![((2 * u ^ 2 : ℝ) : ℂ), ((2 * qa : ℝ) : ℂ), ((2 * qb : ℝ) : ℂ),
        ((2 * t ^ 2 * qx : ℝ) : ℂ), -(r : ℂ), -(r : ℂ);
      ((2 * qa : ℝ) : ℂ), 0, ((2 * qy : ℝ) : ℂ), ((2 * qb : ℝ) : ℂ), 0, 0;
      ((2 * qb : ℝ) : ℂ), ((2 * qy : ℝ) : ℂ), 0, ((2 * qa : ℝ) : ℂ), 0, 0;
      ((2 * t ^ 2 * qx : ℝ) : ℂ), ((2 * qb : ℝ) : ℂ), ((2 * qa : ℝ) : ℂ),
        ((2 * u ^ 2 : ℝ) : ℂ), (r : ℂ), (r : ℂ);
      -(r : ℂ), 0, 0, (r : ℂ), -((2 * u ^ 2 : ℝ) : ℂ), (v : ℂ);
      -(r : ℂ), 0, 0, (r : ℂ), (v : ℂ), -((2 * u ^ 2 : ℝ) : ℂ)]

set_option maxHeartbeats 2000000 in
theorem tfim2PopulationCrossRate_eq_closed (x y u t : ℝ) :
    tfim2PopulationCrossRate x y u t = tfim2PopulationCrossRateClosed x y u t := by
  ext i j
  simp only [tfim2PopulationCrossRate, tfim2PopulationGaussian_eq,
    tfim2PopulationCrossPhase_eq]
  fin_cases i <;> fin_cases j <;>
    simp [tfim2PopulationCrossRateClosed, tfim2PopulationCross,
      tfim2PopulationGaussian, tfim2PopulationGapQuarter, tfim2CohQa, tfim2CohQb,
      smul_eq_mul, neg_div, -Complex.ofReal_exp] <;> ring

/-- The exact complete plain entry expression after the actual proposal and
Theta substitutions, before using any positivity representation. -/
noncomputable def tfim2PopulationPlainEntryModel (x y u t : ℝ) :
    Matrix (Fin 6) (Fin 6) ℂ := fun i j =>
  let a := tfim2PopulationCoord i
  let b := tfim2PopulationCoord j
  (if a.2 = b.2 then tfim2PlainThetaModel x y u t a.1 b.1 else 0) +
    (if a.1 = b.1 then tfim2PlainThetaModel x y u t b.2 a.2 else 0) -
      tfim2PopulationCrossRate x y u t i j

noncomputable def tfim2PopulationPlainClosed (x y u t : ℝ) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  let K := tfim2PopulationHalfKClosed x y t
  let r : Fin 4 → ℂ := fun i =>
    ((2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * u * t * Real.exp (-3 * x ^ 2 / 4) : ℝ) : ℂ) *
      tfim2PopulationW x i
  let a := ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (4 * u ^ 2 + 2 * tfim2PopulationS x y +
    2 * t ^ 2 * tfim2PopulationThermal x) : ℝ) : ℂ)
  let b := ((-2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * t ^ 2 * Real.exp (-2 * x ^ 2) * Real.cosh x : ℝ) : ℂ)
  !![2 * K 0 0, 2 * K 0 1, 2 * K 0 2, 2 * K 0 3, r 0, r 0;
    2 * K 1 0, 2 * K 1 1, 2 * K 1 2, 2 * K 1 3, r 1, r 1;
    2 * K 2 0, 2 * K 2 1, 2 * K 2 2, 2 * K 2 3, r 2, r 2;
    2 * K 3 0, 2 * K 3 1, 2 * K 3 2, 2 * K 3 3, r 3, r 3;
    r 0, r 1, r 2, r 3, a, b;
    r 0, r 1, r 2, r 3, b, a]

set_option maxHeartbeats 2000000 in
theorem tfim2PopulationPlainEntryModel_eq_closed (x y u t : ℝ) :
    tfim2PopulationPlainEntryModel x y u t = tfim2PopulationPlainClosed x y u t := by
  have hn (z : ℝ) : Real.exp (-(z ^ 2) - z) =
      Real.exp (-(z ^ 2)) * Real.exp (-z) := by
    simpa only [sub_eq_add_neg] using Real.exp_add (-(z ^ 2)) (-z)
  have hp (z : ℝ) : Real.exp (-(z ^ 2) + z) =
      Real.exp (-(z ^ 2)) * Real.exp z := Real.exp_add _ _
  ext i j
  unfold tfim2PopulationPlainEntryModel
  rw [tfim2PopulationCrossRate_eq_closed]
  fin_cases i <;> fin_cases j <;>
    simp [tfim2PopulationPlainClosed, tfim2PopulationCrossRateClosed,
      tfim2PlainThetaModel, tfim2ThetaD0, tfim2ThetaD1, tfim2ThetaD2,
      tfim2ThetaD3, tfim2ThetaOff, tfim2PopulationHalfKClosed,
      tfim2PopulationCoord, tfim2PopulationW, tfim2PopulationS,
      tfim2CohA, tfim2CohB, tfim2PopulationThermal, Matrix.smul_apply,
      smul_eq_mul, Real.cosh_eq, Real.sinh_eq, hn, hp, neg_div,
      -Complex.ofReal_exp] <;> ring

/-- The exact comparison multiplier in the six original coordinates. -/
noncomputable def tfim2PopulationDamping (x : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let s := (3 / 2 : ℝ) - 1 / Real.cosh (x / 2)
  let r := (3 / 2 : ℝ) - 1 / Real.cosh x
  !![1 / 2, 1 / 2, 1 / 2, 1 / 2, s, s;
    1 / 2, 1 / 2, 1 / 2, 1 / 2, s, s;
    1 / 2, 1 / 2, 1 / 2, 1 / 2, s, s;
    1 / 2, 1 / 2, 1 / 2, 1 / 2, s, s;
    s, s, s, s, 1 / 2, r;
    s, s, s, s, r, 1 / 2]

set_option maxHeartbeats 1000000 in
theorem tfim2PopulationDamping_eq_frequency (x y : ℝ) (i j : Fin 6) :
    tfim2PopulationDamping x i j =
      3 / 2 - 1 / Real.cosh
        ((Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2PopulationEnergy x y) (tfim2PopulationCoord i) -
          Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2PopulationEnergy x y) (tfim2PopulationCoord j)) / 4) := by
  rw [tfim2PopulationGapQuarter_eq]
  fin_cases i <;> fin_cases j <;>
    norm_num [tfim2PopulationDamping, tfim2PopulationGapQuarter, neg_div]

noncomputable def tfim2PopulationDifferenceEntryModel (x y u t : ℝ) :
    Matrix (Fin 6) (Fin 6) ℂ := fun i j =>
  (tfim2PopulationDamping x i j : ℂ) * tfim2PopulationPlainEntryModel x y u t i j

set_option maxHeartbeats 2000000 in
theorem tfim2PopulationDifferenceEntryModel_eq_closed (x y u t : ℝ) :
    tfim2PopulationDifferenceEntryModel x y u t =
      tfim2PopulationClosed x y u t (tfim2PopulationS x y) := by
  have he : (Real.exp (-2 * x ^ 2) : ℂ) = (Real.exp (-(x ^ 2)) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow]
    congr 1
    calc
      Real.exp (-2 * x ^ 2) = Real.exp (-(x ^ 2) + -(x ^ 2)) := by
        congr 1
        ring
      _ = Real.exp (-(x ^ 2)) * Real.exp (-(x ^ 2)) := Real.exp_add _ _
      _ = Real.exp (-(x ^ 2)) ^ 2 := by ring
  ring_nf at he
  unfold tfim2PopulationDifferenceEntryModel
  rw [tfim2PopulationPlainEntryModel_eq_closed]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tfim2PopulationDamping, tfim2PopulationPlainClosed,
      tfim2PopulationClosed, tfim2PopulationHalfK_eq_closed,
      tfim2PopulationCoupling_eq_source, tfim2PopulationW,
      tfim2PopulationDiag, tfim2PopulationOffdiag, tfim2PopulationThermal,
      tfim2OddEta, -Complex.ofReal_exp] <;>
    ring_nf <;> (try rw [he])

end QuantumAlgorithmResearch.GibbsParentHamiltonian
