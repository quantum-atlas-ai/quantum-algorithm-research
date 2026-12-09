module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianProposal
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.WeightedCommutatorLipschitz
public import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# Quantitative Gaussian filtering in the same physical Gibbs norm

These bounds concern actual original-coordinate proposals, the actual H,
and the same Gibbs state as the parent source. The constants contain no
ambient dimension. Locality estimates for the commutator norms on the right
remain separate: no global-H norm is silently replaced by a local strength.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

theorem kmsInner_hermPhysicalCoordinates
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A B : Operator D) :
    kmsInner (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH A) (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH B) =
      kmsInner (gibbsDiag hH.eigenvalues β) A B := by
  rw [← hsInner_thermalSandwich, thermalSandwich_hermPhysicalCoordinates,
    thermalSandwich_hermPhysicalCoordinates]
  unfold Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates
  rw [hsInner_unitary_conj _ _ _ (hermUnitary_star_mul H hH), hsInner_thermalSandwich]

theorem kmsInner_hermEnergyCoordinates
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A B : Operator D) :
    kmsInner (gibbsDiag hH.eigenvalues β)
        (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A) (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH B) =
      kmsInner (hermGibbs H hH β) A B := by
  have h := kmsInner_hermPhysicalCoordinates H hH β
    (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A) (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH B)
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.hermPhysical_energy_inverse] using h.symm

theorem kmsNorm_hermEnergyCoordinates
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    kmsNorm (gibbsDiag hH.eigenvalues β) (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A) =
      kmsNorm (hermGibbs H hH β) A := by
  unfold kmsNorm
  rw [kmsInner_hermEnergyCoordinates]

/-- Entrywise comparison in the actual Gibbs norm, with all Gibbs weights retained. -/
theorem gibbsDiag_kmsNorm_le_of_entry_norm_le
    (lam : Fin D → ℝ) (β : ℝ) (A B : Operator D) (L : ℝ) (hL : 0 ≤ L)
    (hAB : ∀ i j, ‖A i j‖ ≤ L * ‖B i j‖) :
    kmsNorm (gibbsDiag lam β) A ≤ L * kmsNorm (gibbsDiag lam β) B := by
  let r : Fin D → ℂ := fun i =>
    ((Real.sqrt (Real.sqrt (Real.exp (-(β * lam i)) /
      ∑ j : Fin D, Real.exp (-(β * lam j))))) : ℂ)
  have hR : fourthRoot (gibbsDiag lam β) = Matrix.diagonal r := by
    unfold gibbsDiag
    exact fourthRoot_diagonal _ (fun i => gibbsDiag_entry_nonneg lam β i)
  have henergy (X : Operator D) :
      (kmsInner (gibbsDiag lam β) X X).re = diagonalHSEnergy r X := by
    rw [← hsInner_thermalSandwich]
    simp only [thermalSandwich, hR, diagonalHSEnergy]
  have h := entryWeightedEnergy_le_of_entry_norm_le
    (fun i j => ‖r i‖ ^ 2 * ‖r j‖ ^ 2)
    (fun i j => mul_nonneg (sq_nonneg _) (sq_nonneg _)) A B L hL hAB
  rw [← diagonalHSEnergy_eq_entryWeightedEnergy,
    ← diagonalHSEnergy_eq_entryWeightedEnergy, ← henergy, ← henergy] at h
  have hs := Real.sqrt_le_sqrt h
  simpa only [kmsNorm, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq_eq_abs,
    abs_of_nonneg hL] using hs

/-- Transport the finite entrywise estimate back to the same original Gibbs state. -/
theorem physical_kmsNorm_le_of_energy_entry_norm_le
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A B : Operator D) (L : ℝ) (hL : 0 ≤ L)
    (hAB : ∀ i j, ‖Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j‖ ≤
      L * ‖Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH B i j‖) :
    kmsNorm (hermGibbs H hH β) A ≤ L * kmsNorm (hermGibbs H hH β) B := by
  rw [← kmsNorm_hermEnergyCoordinates H hH β A,
    ← kmsNorm_hermEnergyCoordinates H hH β B]
  exact gibbsDiag_kmsNorm_le_of_entry_norm_le hH.eigenvalues β _ _ L hL hAB

theorem hermEnergyCoordinates_sub (H : Operator D) (hH : H.IsHermitian)
    (A B : Operator D) :
    Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (A - B) =
      Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A - Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH B := by
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates, Matrix.mul_sub, Matrix.sub_mul]

theorem hermEnergyCoordinates_hamiltonian (H : Operator D) (hH : H.IsHermitian) :
    Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH H =
      Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
  have h := congrArg (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH) (hermSpectral_representation H hH)
  change Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH H =
    Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH
      (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)))) at h
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.hermEnergy_physical_inverse] using h

theorem hermEnergyCoordinates_commutator_entry
    (H : Operator D) (hH : H.IsHermitian) (A : Operator D) (i j : Fin D) :
    Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (H * A - A * H) i j =
      ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ) *
        Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j := by
  rw [hermEnergyCoordinates_sub, Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates_mul,
    Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates_mul, hermEnergyCoordinates_hamiltonian]
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Complex.ofReal_sub]
  ring

theorem dllGaussianFilter_nonneg (β ν : ℝ) : 0 ≤ dllGaussianFilter β ν :=
  Real.exp_nonneg _

theorem dllGaussianFilter_le_one (β ν : ℝ) : dllGaussianFilter β ν ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have h : 0 ≤ β ^ 2 * ν ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

theorem one_sub_dllGaussianFilter_le (β ν : ℝ) :
    1 - dllGaussianFilter β ν ≤ (β ^ 2 / 8) * ν ^ 2 := by
  have h := Real.add_one_le_exp (-(β ^ 2 * ν ^ 2) / 8)
  unfold dllGaussianFilter
  linarith

theorem abs_dllGaussianFilter_sub_one_le_first (β ν : ℝ) :
    |dllGaussianFilter β ν - 1| ≤ Real.sqrt (β ^ 2 / 8) * |ν| := by
  have hq0 := dllGaussianFilter_nonneg β ν
  have hq1 := dllGaussianFilter_le_one β ν
  have hu := one_sub_dllGaussianFilter_le β ν
  have hroot := Real.sq_sqrt (show 0 ≤ β ^ 2 / 8 by positivity)
  have hprod : 0 ≤ Real.sqrt (β ^ 2 / 8) * |ν| := by positivity
  have hprodsq : (Real.sqrt (β ^ 2 / 8) * |ν|) ^ 2 = (β ^ 2 / 8) * ν ^ 2 := by
    rw [mul_pow, hroot, sq_abs]
  have hsq : (1 - dllGaussianFilter β ν) ^ 2 ≤ (β ^ 2 / 8) * ν ^ 2 := by
    nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq1)]
  rw [abs_of_nonpos (sub_nonpos.mpr hq1)]
  nlinarith [sq_nonneg (Real.sqrt (β ^ 2 / 8) * |ν| +
    (1 - dllGaussianFilter β ν))]

theorem abs_dllGaussianFilter_sub_one_le_second (β ν : ℝ) :
    |dllGaussianFilter β ν - 1| ≤ (β ^ 2 / 8) * |ν| ^ 2 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (dllGaussianFilter_le_one β ν)), sq_abs]
  linarith [one_sub_dllGaussianFilter_le β ν]

/-- Gaussian proposal filtering is contractive in the same physical KMS norm. -/
theorem physicalFilteredProposal_kmsNorm_le
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    kmsNorm (hermGibbs H hH β) (physicalFilteredProposal H hH β A) ≤
      kmsNorm (hermGibbs H hH β) A := by
  have h := physical_kmsNorm_le_of_energy_entry_norm_le H hH β
    (physicalFilteredProposal H hH β A) A 1 zero_le_one (by
      intro i j
      rw [hermEnergyCoordinates_physicalFilteredProposal]
      change ‖(dllGaussianFilter β (hH.eigenvalues i - hH.eigenvalues j) : ℂ) *
        Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (dllGaussianFilter_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right (dllGaussianFilter_le_one _ _) (norm_nonneg _))
  simpa only [one_mul] using h

/-- Exact first-order commutator control for the physical real-time orbit. -/
theorem physicalRealTimeEvolution_sub_kmsNorm_le
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ) (A : Operator D) :
    kmsNorm (hermGibbs H hH β) (physicalRealTimeEvolution H hH t A - A) ≤
      |t| * kmsNorm (hermGibbs H hH β) (H * A - A * H) := by
  apply physical_kmsNorm_le_of_energy_entry_norm_le H hH β _ _ |t| (abs_nonneg _)
  intro i j
  rw [hermEnergyCoordinates_sub, hermEnergyCoordinates_physicalRealTimeEvolution,
    hermEnergyCoordinates_commutator_entry]
  change ‖Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hH.eigenvalues i - hH.eigenvalues j) t *
      Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j - Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j‖ ≤ _
  rw [show Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hH.eigenvalues i - hH.eigenvalues j) t *
      Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j - Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j =
    (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hH.eigenvalues i - hH.eigenvalues j) t - 1) *
      Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j by ring]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hp := norm_bohrPhase_sub_le (hH.eigenvalues i - hH.eigenvalues j) 0 t
  simp only [bohrPhase_zero_frequency, sub_zero] at hp
  calc
    _ ≤ (|t| * |hH.eigenvalues i - hH.eigenvalues j|) *
        ‖Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j‖ :=
      mul_le_mul_of_nonneg_right hp (norm_nonneg _)
    _ = _ := by ring

/-- First-order filter error with a dimension-free coefficient and the actual commutator. -/
theorem physicalFilteredProposal_sub_kmsNorm_le_commutator
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    kmsNorm (hermGibbs H hH β) (physicalFilteredProposal H hH β A - A) ≤
      Real.sqrt (β ^ 2 / 8) * kmsNorm (hermGibbs H hH β) (H * A - A * H) := by
  apply physical_kmsNorm_le_of_energy_entry_norm_le H hH β _ _
    (Real.sqrt (β ^ 2 / 8)) (Real.sqrt_nonneg _)
  intro i j
  rw [hermEnergyCoordinates_sub, hermEnergyCoordinates_physicalFilteredProposal,
    hermEnergyCoordinates_commutator_entry]
  change ‖(dllGaussianFilter β (hH.eigenvalues i - hH.eigenvalues j) : ℂ) *
      Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j - Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j‖ ≤ _
  rw [show (dllGaussianFilter β (hH.eigenvalues i - hH.eigenvalues j) : ℂ) *
      Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j - Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j =
    ((dllGaussianFilter β (hH.eigenvalues i - hH.eigenvalues j) - 1 : ℝ) : ℂ) *
      Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j by push_cast; ring]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (Real.sqrt (β ^ 2 / 8) * |hH.eigenvalues i - hH.eigenvalues j|) *
        ‖Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j‖ :=
      mul_le_mul_of_nonneg_right (abs_dllGaussianFilter_sub_one_le_first _ _) (norm_nonneg _)
    _ = _ := by ring

/-- The centered Gaussian filter also has a second-order, quadratic-temperature error. -/
theorem physicalFilteredProposal_sub_kmsNorm_le_double_commutator
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    kmsNorm (hermGibbs H hH β) (physicalFilteredProposal H hH β A - A) ≤
      (β ^ 2 / 8) * kmsNorm (hermGibbs H hH β)
        (H * (H * A - A * H) - (H * A - A * H) * H) := by
  apply physical_kmsNorm_le_of_energy_entry_norm_le H hH β _ _ (β ^ 2 / 8) (by positivity)
  intro i j
  rw [hermEnergyCoordinates_sub, hermEnergyCoordinates_physicalFilteredProposal,
    hermEnergyCoordinates_commutator_entry, hermEnergyCoordinates_commutator_entry]
  change ‖(dllGaussianFilter β (hH.eigenvalues i - hH.eigenvalues j) : ℂ) *
      Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j - Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j‖ ≤ _
  rw [show (dllGaussianFilter β (hH.eigenvalues i - hH.eigenvalues j) : ℂ) *
      Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j - Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j =
    ((dllGaussianFilter β (hH.eigenvalues i - hH.eigenvalues j) - 1 : ℝ) : ℂ) *
      Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j by push_cast; ring]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ((β ^ 2 / 8) * |hH.eigenvalues i - hH.eigenvalues j| ^ 2) *
        ‖Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j‖ :=
      mul_le_mul_of_nonneg_right (abs_dllGaussianFilter_sub_one_le_second _ _) (norm_nonneg _)
    _ = _ := by ring

end QuantumAlgorithmResearch.GibbsParentHamiltonian
