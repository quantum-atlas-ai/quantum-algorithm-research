module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpaceEntryFormula
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2ThetaModel
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight

@[expose] public section

/-! # The actual complete Theta matrix

The fixed intermediate level is retained when the six actual proposal
products are contracted. Its exact factor two cancels the physical half
in `fullPlainTheta`. Thermal rescaling and elementary exponential identities
then give the shared closed matrix. No frequency-injectivity premise is used.
-/

open Qatlib.Foundations.PureStateMath

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators

/-- Exact thermal rescaling of the source-transported weight. -/
theorem tfim2SourceWeight_rescale (β ν μ : ℝ) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β ν μ = Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight 1 (β * ν) (β * μ) := by
  unfold Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight
  congr 2
  ring

theorem tfim2FullLam_scaled (J h β : ℝ) (i : Fin 4) :
    β * tfim2FullLam J h i =
      tfim2ThermalLam (tfim2FullX J h β) (tfim2FullY J β) i := by
  fin_cases i <;>
    simp [tfim2FullLam, tfim2ThermalLam, tfim2FullX, tfim2FullY, tfim2FullRadius]

/-- One actual intermediate-level coefficient, with its index unchanged. -/
theorem tfim2ThetaWeight_physical (J h β : ℝ) (r i k : Fin 4) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (tfim2FullLam J h r - tfim2FullLam J h i)
        (tfim2FullLam J h r - tfim2FullLam J h k) *
      Real.exp (-(β * (2 * tfim2FullLam J h r - tfim2FullLam J h i -
        tfim2FullLam J h k)) / 4) =
    tfim2ThetaWeight (tfim2FullX J h β) (tfim2FullY J β) r i k := by
  rw [tfim2SourceWeight_rescale]
  unfold tfim2ThetaWeight
  rw [← tfim2FullLam_scaled J h β r, ← tfim2FullLam_scaled J h β i,
    ← tfim2FullLam_scaled J h β k]
  congr 1
  · congr 1 <;> ring
  · congr 1
    ring

/-- The complete source sum equals the four indexed thermal paths. -/
theorem tfim2FullPlainTheta_eq_thermal (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    fullPlainTheta (tfim2FullLam J h) β (tfim2FullProposal J h) =
      tfim2ThermalTheta (tfim2FullX J h β) (tfim2FullY J β)
        (tfim2FullU J h) (tfim2FullT J h) := by
  ext i k
  unfold fullPlainTheta tfim2ThermalTheta
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  let w := Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (tfim2FullLam J h r - tfim2FullLam J h i)
    (tfim2FullLam J h r - tfim2FullLam J h k)
  let e := Real.exp (-(β * (2 * tfim2FullLam J h r - tfim2FullLam J h i -
    tfim2FullLam J h k)) / 4)
  change (∑ P : Fin 6, ((w / 2 * e : ℝ) : ℂ) *
    tfim2FullProposal J h P i r * tfim2FullProposal J h P r k) = _
  calc
    _ = ((w / 2 * e : ℝ) : ℂ) *
        (∑ P : Fin 6, tfim2FullProposal J h P i r * tfim2FullProposal J h P r k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro P _
      ring
    _ = ((w / 2 * e : ℝ) : ℂ) *
        (2 * tfim2CovarianceTable (tfim2FullU J h) (tfim2FullT J h) r i k) := by
      rw [tfim2FullProposal_middle_contraction J h hJ hh]
    _ = ((w * e : ℝ) : ℂ) *
        tfim2CovarianceTable (tfim2FullU J h) (tfim2FullT J h) r i k := by
      push_cast
      ring
    _ = _ := by rw [show w * e =
        tfim2ThetaWeight (tfim2FullX J h β) (tfim2FullY J β) r i k from
      tfim2ThetaWeight_physical J h β r i k]

/-- Diagonal paths depend only on the signed half-gap. -/
theorem tfim2ThetaWeight_diag (x y : ℝ) (r i : Fin 4) :
    tfim2ThetaWeight x y r i i =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-(((tfim2ThermalLam x y r - tfim2ThermalLam x y i) / 2) ^ 2)) *
        Real.exp (-((tfim2ThermalLam x y r - tfim2ThermalLam x y i) / 2)) := by
  rw [tfim2ThetaWeight, Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_self]
  have hq : -(1 ^ 2 / 4 : ℝ) * (tfim2ThermalLam x y r - tfim2ThermalLam x y i) ^ 2 =
      -(((tfim2ThermalLam x y r - tfim2ThermalLam x y i) / 2) ^ 2) := by ring
  have he : -(2 * tfim2ThermalLam x y r - tfim2ThermalLam x y i -
      tfim2ThermalLam x y i) / 4 =
      -((tfim2ThermalLam x y r - tfim2ThermalLam x y i) / 2) := by ring
  rw [hq, he]

theorem tfim2ThermalLam_half_sub (x y : ℝ) (r i : Fin 4) :
    (tfim2ThermalLam x y r - tfim2ThermalLam x y i) / 2 =
      !![0, -tfim2CohHalfA x y, -tfim2CohHalfB x y, -x;
        tfim2CohHalfA x y, 0, -y, -tfim2CohHalfB x y;
        tfim2CohHalfB x y, y, 0, -tfim2CohHalfA x y;
        x, tfim2CohHalfB x y, tfim2CohHalfA x y, 0] r i := by
  fin_cases r <;> fin_cases i <;>
    norm_num [tfim2ThermalLam, tfim2CohHalfA, tfim2CohHalfB] <;> ring

theorem tfim2ThetaWeight_symm (x y : ℝ) (r i k : Fin 4) :
    tfim2ThetaWeight x y r i k = tfim2ThetaWeight x y r k i := by
  unfold tfim2ThetaWeight
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_symm]
  congr 2
  ring

theorem tfim2ThetaWeight_003 (x y : ℝ) :
    tfim2ThetaWeight x y 0 0 3 =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-3 * x ^ 2 / 4) * Real.exp (x / 2) := by
  change Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight 1 (-x - -x) (-x - x) *
    Real.exp (-(2 * -x - -x - x) / 4) = _
  unfold Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight
  congr 1
  · congr 2
    ring
  · congr 1
    ring

theorem tfim2ThetaWeight_303 (x y : ℝ) :
    tfim2ThetaWeight x y 3 0 3 =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-3 * x ^ 2 / 4) * Real.exp (-(x / 2)) := by
  change Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight 1 (x - -x) (x - x) *
    Real.exp (-(2 * x - -x - x) / 4) = _
  unfold Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight
  congr 1
  · congr 2
    ring
  · congr 1
    ring

theorem tfim2ThetaWeight_030 (x y : ℝ) :
    tfim2ThetaWeight x y 0 3 0 =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-3 * x ^ 2 / 4) * Real.exp (x / 2) := by
  rw [tfim2ThetaWeight_symm, tfim2ThetaWeight_003]

theorem tfim2ThetaWeight_330 (x y : ℝ) :
    tfim2ThetaWeight x y 3 3 0 =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-3 * x ^ 2 / 4) * Real.exp (-(x / 2)) := by
  rw [tfim2ThetaWeight_symm, tfim2ThetaWeight_303]

set_option maxHeartbeats 1600000 in
/-- Explicit evaluation of all four paths, without deleting equal gaps. -/
theorem tfim2ThermalTheta_eq_model (x y u t : ℝ) :
    tfim2ThermalTheta x y u t = tfim2PlainThetaModel x y u t := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp only [tfim2ThermalTheta, Fin.sum_univ_four,
      tfim2ThetaWeight_diag, tfim2ThermalLam_half_sub] <;>
    simp [tfim2CovarianceTable, Fin.isValue,
      tfim2PlainThetaModel, tfim2ThetaD0, tfim2ThetaD1, tfim2ThetaD2, tfim2ThetaD3,
      tfim2ThetaOff,
      tfim2ThetaWeight_003, tfim2ThetaWeight_303, tfim2ThetaWeight_030,
      tfim2ThetaWeight_330, tfim2CohQa, tfim2CohQb, Real.sinh_eq,
      Real.exp_add, sub_eq_add_neg, -Complex.ofReal_exp] <;>
    push_cast <;> ring

/-- The shared closed Theta matrix is the actual full source coefficient. -/
theorem tfim2FullPlainTheta_eq (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    fullPlainTheta (tfim2FullLam J h) β (tfim2FullProposal J h) =
      tfim2PlainThetaModel (tfim2FullX J h β) (tfim2FullY J β)
        (tfim2FullU J h) (tfim2FullT J h) := by
  rw [tfim2FullPlainTheta_eq_thermal J h β hJ hh, tfim2ThermalTheta_eq_model]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
