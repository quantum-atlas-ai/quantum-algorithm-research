import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ImaginaryTimeMultipliers
import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianProposal
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelThermalBridge
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalDllParent
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.CkgBounds.ParentResidual
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCellFrame
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns


/-!
# Hermitian Gaussian thermal contraction on the full operator space

Both quarter-Gibbs conjugates of the actual Gaussian proposal contract the
Hilbert--Schmidt norm of a Hermitian source. The argument pairs every spectral
entry with its adjoint entry, without a spectral gap, a chosen eigenbasis,
a positive-temperature restriction, or a restriction to three energy levels.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianThermalContraction


set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable section

variable {D : ℕ}

theorem gain_neg_eq (s : ℝ) : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain (-s) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.halfWeight s * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain s := by
  unfold Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.halfWeight
  rw [← Real.exp_add]
  congr 1
  ring

theorem gain_pair_sq_le_two (s : ℝ) : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain s ^ 2 + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain (-s) ^ 2 ≤ 2 := by
  rw [gain_neg_eq]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.paired_thermal_gaussian_bound s

theorem hermitian_entry_normSq_swap (A : Operator D) (hA : A.IsHermitian)
    (i j : Fin D) : Complex.normSq (A j i) = Complex.normSq (A i j) := by
  rw [← hA.apply i j]
  simp

/-- The full entry sum pairs signed frequencies using the actual Hermitian
source. No pointwise contraction of a single signed amplitude is claimed. -/
theorem hermitian_gain_sum_le (lam : Fin D → ℝ) (β : ℝ)
    (A : Operator D) (hA : A.IsHermitian) :
    (∑ i, ∑ j, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain (β * (lam i-lam j)) ^ 2 * Complex.normSq (A i j)) ≤
      ∑ i, ∑ j, Complex.normSq (A i j) := by
  have hswap :
      (∑ i, ∑ j, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain (-(β * (lam i-lam j))) ^ 2 * Complex.normSq (A i j)) =
      ∑ i, ∑ j, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain (β * (lam i-lam j)) ^ 2 * Complex.normSq (A i j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show -(β * (lam j-lam i)) = β * (lam i-lam j) by ring,
      hermitian_entry_normSq_swap A hA i j]
  have hpair :
      (∑ i, ∑ j, (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain (β * (lam i-lam j)) ^ 2 +
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain (-(β * (lam i-lam j))) ^ 2) * Complex.normSq (A i j)) ≤
      ∑ i, ∑ j, 2 * Complex.normSq (A i j) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right (gain_pair_sq_le_two _) (Complex.normSq_nonneg _)
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hpair
  rw [hswap] at hpair
  linarith

theorem bohrMultiplier_gain_hsSquare_le (lam : Fin D → ℝ) (β : ℝ)
    (A : Operator D) (hA : A.IsHermitian) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (bohrMultiplier lam (fun ν => (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain (β*ν) : ℂ)) A)
      (bohrMultiplier lam (fun ν => (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain (β*ν) : ℂ)) A)).re ≤
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner A A).re := by
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re_sum, bohrMultiplier, Complex.normSq_mul,
    Complex.normSq_ofReal]
  simpa only [pow_two] using hermitian_gain_sum_le lam β A hA

/-- Exact flat multiplier, with the physical Gaussian variance and the actual
quarter-Gibbs normalization. Valid at beta zero. -/
theorem flat_gaussian_diagonal (lam : Fin D → ℝ) (β : ℝ) (A : Operator D) :
    flat (gibbsDiag lam β)
      (bohrMultiplier lam (fun ν => (dllGaussianFilter β ν : ℂ)) A) =
      bohrMultiplier lam (fun ν => (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain (β*ν) : ℂ)) A := by
  rw [flat_gibbsDiag_eq_exponential_conj]
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, bohrMultiplier]
  have he :
      Real.exp ((β/4)*lam i) * dllGaussianFilter β (lam i-lam j) *
        Real.exp ((-β/4)*lam j) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain (β*(lam i-lam j)) := by
    unfold dllGaussianFilter Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hc := congrArg Complex.ofReal he
  simp only [Complex.ofReal_mul] at hc
  linear_combination (A i j) * hc

theorem sharp_gaussian_diagonal (lam : Fin D → ℝ) (β : ℝ) (A : Operator D) :
    sharp (gibbsDiag lam β)
      (bohrMultiplier lam (fun ν => (dllGaussianFilter β ν : ℂ)) A) =
      bohrMultiplier lam (fun ν => (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain ((-β)*ν) : ℂ)) A := by
  rw [sharp_gibbsDiag_eq_exponential_conj]
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, bohrMultiplier]
  have he :
      Real.exp ((-β/4)*lam i) * dllGaussianFilter β (lam i-lam j) *
        Real.exp ((β/4)*lam j) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain ((-β)*(lam i-lam j)) := by
    unfold dllGaussianFilter Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hc := congrArg Complex.ofReal he
  simp only [Complex.ofReal_mul] at hc
  linear_combination (A i j) * hc

theorem hermEnergyCoordinates_isHermitian
    (H : Operator D) (hH : H.IsHermitian) (A : Operator D) (hA : A.IsHermitian) :
    (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_mul (hermUnitary H hH) hA

theorem hsInner_hermEnergyCoordinates
    (H : Operator D) (hH : H.IsHermitian) (A B : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A) (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH B) =
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner A B := by
  unfold Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates
  have hU : (hermUnitary H hH) * (hermUnitary H hH)ᴴ = 1 :=
    mul_eq_one_comm.mp (hermUnitary_star_mul H hH)
  simpa only [Matrix.conjTranspose_conjTranspose] using
    hsInner_unitary_conj (hermUnitary H hH)ᴴ A B (by simpa using hU)

/-- Exact actual flat source in physical coordinates. -/
theorem flat_physicalFilteredProposal_eq_gain
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    flat (hermGibbs H hH β) (physicalFilteredProposal H hH β A) =
      Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH
        (bohrMultiplier hH.eigenvalues (fun ν => (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain (β*ν) : ℂ))
          (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A)) := by
  let B := bohrMultiplier hH.eigenvalues (fun ν => (dllGaussianFilter β ν : ℂ))
    (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A)
  have hu := flat_unitary_conj (hermUnitary H hH) (gibbsDiag hH.eigenvalues β) B
    (hermUnitary_star_mul H hH) (gibbsDiag_nonneg _ _)
    (fourthRoot_isUnit (Qatlib.Concepts.GibbsSource.SourceForms.gibbsDiag_posDef _ _))
  rw [physicalFilteredProposal_eq_spectralMultiplier]
  change flat (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH B) = _
  change flat (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH B) =
    Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH (flat _ B) at hu
  rw [hu, flat_gaussian_diagonal]

theorem sharp_physicalFilteredProposal_eq_gain
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    sharp (hermGibbs H hH β) (physicalFilteredProposal H hH β A) =
      Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH
        (bohrMultiplier hH.eigenvalues (fun ν => (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain ((-β)*ν) : ℂ))
          (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A)) := by
  let B := bohrMultiplier hH.eigenvalues (fun ν => (dllGaussianFilter β ν : ℂ))
    (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A)
  have hu := sharp_unitary_conj (hermUnitary H hH) (gibbsDiag hH.eigenvalues β) B
    (hermUnitary_star_mul H hH) (gibbsDiag_nonneg _ _)
    (fourthRoot_isUnit (Qatlib.Concepts.GibbsSource.SourceForms.gibbsDiag_posDef _ _))
  rw [physicalFilteredProposal_eq_spectralMultiplier]
  change sharp (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH B) = _
  change sharp (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH B) =
    Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH (sharp _ B) at hu
  rw [hu, sharp_gaussian_diagonal]

/-- The sharp transform of the actual Gaussian proposal is HS-contractive
on every Hermitian source, in any finite dimension and for every real beta. -/
theorem sharp_physicalFilteredProposal_hsSquare_le
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : Operator D) (hA : A.IsHermitian) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (sharp (hermGibbs H hH β) (physicalFilteredProposal H hH β A))
      (sharp (hermGibbs H hH β) (physicalFilteredProposal H hH β A))).re ≤
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner A A).re := by
  rw [sharp_physicalFilteredProposal_eq_gain]
  unfold Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates
  rw [hsInner_unitary_conj _ _ _ (hermUnitary_star_mul H hH)]
  exact (bohrMultiplier_gain_hsSquare_le hH.eigenvalues (-β) _
    (hermEnergyCoordinates_isHermitian H hH A hA)).trans_eq
      (congrArg Complex.re (hsInner_hermEnergyCoordinates H hH A A))

theorem flat_physicalFilteredProposal_hsSquare_le
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : Operator D) (hA : A.IsHermitian) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (flat (hermGibbs H hH β) (physicalFilteredProposal H hH β A))
      (flat (hermGibbs H hH β) (physicalFilteredProposal H hH β A))).re ≤
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner A A).re := by
  rw [flat_physicalFilteredProposal_eq_gain]
  unfold Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates
  rw [hsInner_unitary_conj _ _ _ (hermUnitary_star_mul H hH)]
  exact (bohrMultiplier_gain_hsSquare_le hH.eigenvalues β _
    (hermEnergyCoordinates_isHermitian H hH A hA)).trans_eq
      (congrArg Complex.re (hsInner_hermEnergyCoordinates H hH A A))

theorem sharp_physicalFilteredProposal_sourceHSNorm_le
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : Operator D) (hA : A.IsHermitian) :
    sourceHSNorm (sharp (hermGibbs H hH β) (physicalFilteredProposal H hH β A)) ≤
      sourceHSNorm A :=
  Real.sqrt_le_sqrt (sharp_physicalFilteredProposal_hsSquare_le H hH β A hA)

theorem flat_physicalFilteredProposal_sourceHSNorm_le
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : Operator D) (hA : A.IsHermitian) :
    sourceHSNorm (flat (hermGibbs H hH β) (physicalFilteredProposal H hH β A)) ≤
      sourceHSNorm A :=
  Real.sqrt_le_sqrt (flat_physicalFilteredProposal_hsSquare_le H hH β A hA)


/-- Multiplication by the complete orthonormal matrix units, with all entries
retained. -/
theorem mul_matUnit_entry (S : Operator D) (i j k l : Fin D) :
    (S * matUnit i j 1) k l = if l = j then S k i else 0 := by
  simp [Matrix.mul_apply, matUnit_apply, ite_and]

theorem matUnit_mul_entry (F : Operator D) (i j k l : Fin D) :
    (matUnit i j 1 * F) k l = if k = i then F j l else 0 := by
  simp [Matrix.mul_apply, matUnit_apply, ite_and]

theorem hsInner_left_matUnit (S : Operator D) (i j : Fin D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (S * matUnit i j 1) (S * matUnit i j 1) =
      ∑ k, star (S k i) * S k i := by
  simp [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_eq_sum, mul_matUnit_entry, apply_ite]

theorem hsInner_right_matUnit (F : Operator D) (i j : Fin D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (matUnit i j 1 * F) (matUnit i j 1 * F) =
      ∑ l, star (F j l) * F j l := by
  simp [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_eq_sum, matUnit_mul_entry, apply_ite]

theorem hsInner_cross_matUnit (S F : Operator D) (i j : Fin D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (S * matUnit i j 1) (matUnit i j 1 * F) =
      star (S i i) * F j j := by
  simp [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_eq_sum, mul_matUnit_entry, matUnit_mul_entry, apply_ite]

/-- Exact full-space trace identity for a left-minus-right multiplier. -/
theorem sum_matrixUnit_gradient_square (S F : Operator D) :
    (∑ i, ∑ j, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (S * matUnit i j 1 - matUnit i j 1 * F)
      (S * matUnit i j 1 - matUnit i j 1 * F)) =
      (D : ℂ) * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner S S + (D : ℂ) * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner F F -
        star (Matrix.trace S) * Matrix.trace F -
        star (Matrix.trace F) * Matrix.trace S := by
  have hrev (i j : Fin D) :
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (matUnit i j 1 * F) (S * matUnit i j 1) =
        star (F j j) * S i i := by
    rw [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_conj_swap, hsInner_cross_matUnit]
    simp [mul_comm]
  have hleft :
      (∑ i, ∑ j, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (S * matUnit i j 1) (S * matUnit i j 1)) =
      (D : ℂ) * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner S S := by
    simp only [hsInner_left_matUnit, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_eq_sum]
  have hright :
      (∑ i, ∑ j, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (matUnit i j 1 * F) (matUnit i j 1 * F)) =
      (D : ℂ) * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner F F := by
    simp_rw [hsInner_right_matUnit]
    simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_eq_sum]
  have hc₁ : (∑ i, ∑ j, star (S i i) * F j j) =
      star (Matrix.trace S) * Matrix.trace F := by
    simp only [Matrix.trace, Matrix.diag_apply, star_sum, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_comm
  have hc₂ : (∑ i, ∑ j, star (F j j) * S i i) =
      star (Matrix.trace F) * Matrix.trace S := by
    rw [Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag_apply, star_sum, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_comm
  simp only [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sub_left, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_sub_right, Finset.sum_sub_distrib]
  rw [hleft, hright]
  simp_rw [hsInner_cross_matUnit, hrev]
  rw [hc₁, hc₂]
  ring

theorem trace_hermPhysicalCoordinates
    (H : Operator D) (hH : H.IsHermitian) (A : Operator D) :
    Matrix.trace (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH A) = Matrix.trace A := by
  unfold Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hermUnitary_star_mul, Matrix.one_mul]

theorem trace_hermEnergyCoordinates
    (H : Operator D) (hH : H.IsHermitian) (A : Operator D) :
    Matrix.trace (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A) = Matrix.trace A := by
  have h := trace_hermPhysicalCoordinates H hH (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A)
  rw [Qatlib.Concepts.GibbsSource.SourceForms.hermPhysical_energy_inverse] at h
  exact h.symm

theorem trace_bohrMultiplier_gain (lam : Fin D → ℝ) (β : ℝ) (A : Operator D) :
    Matrix.trace (bohrMultiplier lam (fun ν => (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain (β*ν) : ℂ)) A) =
      Matrix.trace A := by
  simp [Matrix.trace, Matrix.diag_apply, bohrMultiplier, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain]

theorem trace_sharp_physicalFilteredProposal
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    Matrix.trace (sharp (hermGibbs H hH β) (physicalFilteredProposal H hH β A)) =
      Matrix.trace A := by
  rw [sharp_physicalFilteredProposal_eq_gain, trace_hermPhysicalCoordinates,
    trace_bohrMultiplier_gain, trace_hermEnergyCoordinates]

theorem trace_flat_physicalFilteredProposal
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    Matrix.trace (flat (hermGibbs H hH β) (physicalFilteredProposal H hH β A)) =
      Matrix.trace A := by
  rw [flat_physicalFilteredProposal_eq_gain, trace_hermPhysicalCoordinates,
    trace_bohrMultiplier_gain, trace_hermEnergyCoordinates]

/-- Exact actual parent-factor trace. The cross term is a norm square because
both thermal multipliers preserve the source trace. -/
theorem sum_parentFactor_matrixUnit_square
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    (∑ i, ∑ j, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
      (parentFactor (hermGibbs H hH β) (physicalFilteredProposal H hH β A) (matUnit i j 1))
      (parentFactor (hermGibbs H hH β) (physicalFilteredProposal H hH β A) (matUnit i j 1))).re) =
      (D : ℝ) *
        ((Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (sharp (hermGibbs H hH β) (physicalFilteredProposal H hH β A))
          (sharp (hermGibbs H hH β) (physicalFilteredProposal H hH β A))).re +
         (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (flat (hermGibbs H hH β) (physicalFilteredProposal H hH β A))
          (flat (hermGibbs H hH β) (physicalFilteredProposal H hH β A))).re) -
      2 * Complex.normSq (Matrix.trace A) := by
  have h := congrArg Complex.re (sum_matrixUnit_gradient_square
    (sharp (hermGibbs H hH β) (physicalFilteredProposal H hH β A))
    (flat (hermGibbs H hH β) (physicalFilteredProposal H hH β A)))
  rw [trace_sharp_physicalFilteredProposal, trace_flat_physicalFilteredProposal] at h
  simp only [Complex.re_sum, Complex.sub_re, Complex.add_re, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at h
  simp only [parentFactor_apply]
  rw [h]
  simp only [Complex.normSq_apply, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- A uniform full-source trace bound, with no source trace-zero assumption. -/
theorem sum_parentFactor_matrixUnit_square_le
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : Operator D) (hA : A.IsHermitian) :
    (∑ i, ∑ j, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
      (parentFactor (hermGibbs H hH β) (physicalFilteredProposal H hH β A) (matUnit i j 1))
      (parentFactor (hermGibbs H hH β) (physicalFilteredProposal H hH β A) (matUnit i j 1))).re) ≤
      2 * (D : ℝ) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner A A).re := by
  rw [sum_parentFactor_matrixUnit_square]
  have hs := sharp_physicalFilteredProposal_hsSquare_le H hH β A hA
  have hf := flat_physicalFilteredProposal_hsSquare_le H hH β A hA
  have hp := mul_le_mul_of_nonneg_left (add_le_add hs hf) (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
  nlinarith [Complex.normSq_nonneg (Matrix.trace A)]


/-- The trace is taken in all D-squared matrix units of the actual physical
DLL parent, including its original half mass. -/
theorem physicalDllPlainParent_trace_eq_half_factorSum
    {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) :
    (Matrix.trace (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix (physicalDllPlainParentOp H hH β A))).re =
      (1/2 : ℝ) * ∑ p, ∑ i, ∑ j, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
        (parentFactor (hermGibbs H hH β) (physicalFilteredProposal H hH β (A p)) (matUnit i j 1))
        (parentFactor (hermGibbs H hH β) (physicalFilteredProposal H hH β (A p)) (matUnit i j 1))).re := by
  have htrace :
      (Matrix.trace (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix (physicalDllPlainParentOp H hH β A))).re =
      ∑ a : Fin D × Fin D, physicalDllPlainEnergy H hH β A (matUnit a.1 a.2 1) := by
    simp only [Matrix.trace, Matrix.diag_apply, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix, Complex.re_sum,
      physicalDllPlainEnergy_eq_parentOp, Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left]
  rw [htrace]
  simp_rw [ThreeLevelThermalBridge.physicalDllPlainEnergy_eq_factorSum]
  have he (X : Operator D) :
      ((1 / 2 : ℂ) * ∑ p, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
        (parentFactor (hermGibbs H hH β) (physicalFilteredProposal H hH β (A p)) X)
        (parentFactor (hermGibbs H hH β) (physicalFilteredProposal H hH β (A p)) X)).re =
      (1/2 : ℝ) * ∑ p, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
        (parentFactor (hermGibbs H hH β) (physicalFilteredProposal H hH β (A p)) X)
        (parentFactor (hermGibbs H hH β) (physicalFilteredProposal H hH β (A p)) X)).re := by
    norm_num [Complex.mul_re, Complex.re_sum]
  simp_rw [he]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type]

theorem physicalDllPlainParent_trace_le
    {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (hA : ∀ p, (A p).IsHermitian) :
    (Matrix.trace (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix (physicalDllPlainParentOp H hH β A))).re ≤
      (D : ℝ) * ∑ p, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (A p) (A p)).re := by
  rw [physicalDllPlainParent_trace_eq_half_factorSum]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset P))
    (fun p _ => sum_parentFactor_matrixUnit_square_le H hH β (A p) (hA p))
  have hp := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1/2)
  simp only [← Finset.mul_sum] at hp
  nlinarith

/-- A normalized Hermitian source frame gives a dimension-squared trace cap.
The frame identity is checked internally for the physical local Pauli family
by the following consumer. -/
theorem physicalDllPlainParent_trace_le_dimension_sq
    {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (hA : ∀ p, (A p).IsHermitian)
    (hframe : ∑ p, (A p)ᴴ * A p = 1) :
    (Matrix.trace (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix (physicalDllPlainParentOp H hH β A))).re ≤
      (D : ℝ)^2 := by
  have ht := congrArg (fun X : Operator D => (Matrix.trace X).re) hframe
  have hsum : (∑ p, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (A p) (A p)).re) = (D : ℝ) := by
    simpa only [Matrix.trace_sum, Complex.re_sum, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.trace_one,
      Fintype.card_fin, Complex.natCast_re] using ht
  exact (physicalDllPlainParent_trace_le H hH β A hA).trans_eq (by rw [hsum]; ring)

/-- The actual complete normalized local Pauli source, in any number of
qubits, has trace at most D squared, uniformly in every real beta and H. -/
theorem physicalLocalPauliDllPlainParent_trace_le {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ) :
    (Matrix.trace (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix
      (physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)))).re ≤
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n : ℝ)^2 :=
  physicalDllPlainParent_trace_le_dimension_sq H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli_isHermitian n) (Qatlib.Concepts.GibbsSource.SourceForms.sum_normalizedLocalPauli_adjoint_mul hn)

/-- In particular, the literal full sixteen-dimensional two-qubit parent
has trace at most sixteen for every Hermitian Hamiltonian. -/
theorem physicalTwoQubitDllPlainParent_trace_le_sixteen
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian) (β : ℝ) :
    (Matrix.trace (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix
      (physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)))).re ≤ 16 := by
  have h := physicalLocalPauliDllPlainParent_trace_le (by norm_num : 0 < 2) H hH β
  norm_num [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim] at h
  exact h


theorem literal_source_isHermitian (k : Fin 6) :
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k).IsHermitian := by
  apply Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg.injective
  rw [← Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg_star, ← Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.original_source]
  exact Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 2 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.sourceLabel k)

theorem literal_source_self_mul (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k = 1 := by
  apply Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg.injective
  rw [map_mul, map_one, ← Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.original_source]
  exact Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 2 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.sourceLabel k)

theorem normalized_literal_source_isHermitian (k : Fin 6) :
    (Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k).IsHermitian := by
  change (Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k)ᴴ =
    Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k
  rw [Matrix.conjTranspose_smul, Qatlib.Concepts.GibbsSource.SourceForms.star_localPauliScale,
    (literal_source_isHermitian k).eq]

/-- The same six literal Pauli sources and their actual one-over-square-root
six normalization, checked without an external frame premise. -/
theorem normalized_literal_source_frame :
    (∑ k : Fin 6, (Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k)ᴴ *
      (Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k)) = (1 : Operator 4) := by
  simp only [Matrix.conjTranspose_smul, Qatlib.Concepts.GibbsSource.SourceForms.star_localPauliScale,
    (literal_source_isHermitian _).eq, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale_mul_self (by norm_num : 0 < 2),
    literal_source_self_mul]
  rw [← Finset.sum_smul]
  norm_num

theorem literalTwoQubitDllPlainParent_trace_le_sixteen
    (H : Operator 4) (hH : H.IsHermitian) (β : ℝ) :
    (Matrix.trace (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix (physicalDllPlainParentOp H hH β
      (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k)))).re ≤ 16 := by
  have h := physicalDllPlainParent_trace_le_dimension_sq H hH β _
    normalized_literal_source_isHermitian normalized_literal_source_frame
  norm_num at h
  exact h

/-- The trace-sixteen ingredient for the existing three-level certificate,
with its actual six sources, Gibbs state and full physical parent. -/
theorem threeLevelDllPlainParent_trace_le_sixteen
    (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) (β : ℝ) :
    (Matrix.trace (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix
      (physicalDllPlainParentOp (ThreeLevelPhysicalBridge.spectralHamiltonian σ E)
        (ThreeLevelPhysicalBridge.spectralHamiltonian_isHermitian σ E) β
        (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k)))).re ≤ 16 :=
  literalTwoQubitDllPlainParent_trace_le_sixteen _ _ β


/-- A single signed amplitude can grow. This explicit matrix unit explains
why Hermiticity is needed for the HS contraction statement. -/
theorem nonHermitian_gain_amplification :
    let lam : Fin 2 → ℝ := ![0, 1]
    let A : Operator 2 := matUnit 1 0 1
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner A A).re <
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
        (flat (gibbsDiag lam 1)
          (bohrMultiplier lam (fun ν => (dllGaussianFilter 1 ν : ℂ)) A))
        (flat (gibbsDiag lam 1)
          (bohrMultiplier lam (fun ν => (dllGaussianFilter 1 ν : ℂ)) A))).re := by
  dsimp only
  rw [flat_gaussian_diagonal]
  norm_num [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re_sum, bohrMultiplier, matUnit_apply, Fin.sum_univ_succ,
    Complex.normSq_mul, Complex.normSq_ofReal]
  have h : 1 < Real.exp (1/4 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
  have he : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain 1 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain 1 = Real.exp (1/4 : ℝ) := by
    unfold Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain
    rw [← Real.exp_add]
    congr 1
    norm_num
  rw [he]
  have hc : (Finset.univ.filter (fun x : Fin 2 => x = 0)).card = 1 := by decide
  rw [hc]
  simpa only [Nat.cast_one] using h

theorem matrixUnit10_not_isHermitian :
    ¬ (matUnit (1 : Fin 2) 0 (1 : ℂ)).IsHermitian := by
  intro h
  have he := h.apply 1 0
  norm_num [matUnit_apply] at he

#print axioms matrixUnit10_not_isHermitian
#print axioms nonHermitian_gain_amplification
#print axioms normalized_literal_source_frame
#print axioms literalTwoQubitDllPlainParent_trace_le_sixteen
#print axioms threeLevelDllPlainParent_trace_le_sixteen
#print axioms sum_matrixUnit_gradient_square
#print axioms sum_parentFactor_matrixUnit_square
#print axioms physicalDllPlainParent_trace_le
#print axioms physicalLocalPauliDllPlainParent_trace_le
#print axioms physicalTwoQubitDllPlainParent_trace_le_sixteen
#print axioms hermitian_gain_sum_le
#print axioms flat_gaussian_diagonal
#print axioms sharp_gaussian_diagonal
#print axioms sharp_physicalFilteredProposal_hsSquare_le
#print axioms flat_physicalFilteredProposal_hsSquare_le
#print axioms sharp_physicalFilteredProposal_sourceHSNorm_le
#print axioms flat_physicalFilteredProposal_sourceHSNorm_le

end

end QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianThermalContraction
