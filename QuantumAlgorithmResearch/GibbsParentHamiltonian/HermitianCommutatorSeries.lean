module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalFilterEstimates
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.ImaginaryTimeMultipliers
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# Actual Hermitian conjugation as a nested-commutator power series

All spectral components, including repeated frequencies, are retained. The
Hadamard series converges to the original matrix-exponential conjugation.
Its induced-operator-norm majorant is conditional on a genuine all-order
commutator bound; locality must be supplied separately, not assumed here.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {D : ℕ}

noncomputable def hamiltonianCommutatorIterate (H : Operator D) : ℕ → Operator D → Operator D
  | 0, A => A
  | m + 1, A => H * hamiltonianCommutatorIterate H m A - hamiltonianCommutatorIterate H m A * H

theorem hermEnergyCoordinates_commutatorIterate_entry
    (H : Operator D) (hH : H.IsHermitian) (A : Operator D) (m : ℕ) (i j : Fin D) :
    Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (hamiltonianCommutatorIterate H m A) i j =
      ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ) ^ m *
        Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j := by
  induction m with
  | zero => simp [hamiltonianCommutatorIterate]
  | succ m ih =>
      rw [hamiltonianCommutatorIterate, hermEnergyCoordinates_commutator_entry, ih, pow_succ]
      ring

theorem hasSum_commutatorIterate_energy (H : Operator D) (hH : H.IsHermitian)
    (A : Operator D) (z : ℂ) :
    HasSum (fun m : ℕ => (z ^ m / (m.factorial : ℂ)) •
      Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (hamiltonianCommutatorIterate H m A))
      (fun i j => Complex.exp (z * ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ)) *
        Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j) := by
  apply Pi.hasSum.mpr
  intro i
  apply Pi.hasSum.mpr
  intro j
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    (z * ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ))).mul_right
      (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j)
  convert h using 1
  · funext m
    simp only [Matrix.smul_apply, smul_eq_mul,
      hermEnergyCoordinates_commutatorIterate_entry, mul_pow, div_eq_mul_inv]
    ring
  · rw [Complex.exp_eq_exp_ℂ]

theorem hermPhysicalCoordinates_exp_bohrMultiplier
    (H : Operator D) (hH : H.IsHermitian) (A : Operator D) (z : ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH
      (fun i j => Complex.exp (z * ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ)) *
        Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j) =
      NormedSpace.exp (z • H) * A * NormedSpace.exp ((-z) • H) := by
  rw [matrixExp_smul_hermSpectral H hH z, matrixExp_smul_hermSpectral H hH (-z)]
  have hd : (fun i j => Complex.exp (z * ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ)) *
        Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j) =
      Matrix.diagonal (fun i => Complex.exp (z * (hH.eigenvalues i : ℂ))) *
        Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A *
        Matrix.diagonal (fun i => Complex.exp ((-z) * (hH.eigenvalues i : ℂ))) := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [show Complex.exp (z * ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ)) =
        Complex.exp (z * (hH.eigenvalues i : ℂ)) *
          Complex.exp ((-z) * (hH.eigenvalues j : ℂ)) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
    ring
  rw [hd]
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates, Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates, Matrix.mul_assoc]

theorem hasSum_hamiltonianCommutatorIterate (H : Operator D) (hH : H.IsHermitian)
    (A : Operator D) (z : ℂ) :
    HasSum (fun m : ℕ => (z ^ m / (m.factorial : ℂ)) • hamiltonianCommutatorIterate H m A)
      (NormedSpace.exp (z • H) * A * NormedSpace.exp ((-z) • H)) := by
  let L : Operator D →+ Operator D :=
    { toFun := Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH
      map_zero' := by simp [Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates]
      map_add' := by intros; simp [Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates, Matrix.mul_add, Matrix.add_mul] }
  have hc : Continuous L := by
    change Continuous (fun A : Operator D => hermUnitary H hH * A * (hermUnitary H hH)ᴴ)
    fun_prop
  have h := (hasSum_commutatorIterate_energy H hH A z).map L hc
  change HasSum (fun m : ℕ => Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH
      ((z ^ m / (m.factorial : ℂ)) • Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH
        (hamiltonianCommutatorIterate H m A)))
      (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH (fun i j =>
        Complex.exp (z * ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ)) *
          Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j)) at h
  simpa only [hermPhysicalCoordinates_smul, Qatlib.Concepts.GibbsSource.SourceForms.hermPhysical_energy_inverse,
    hermPhysicalCoordinates_exp_bohrMultiplier] using h


/-- The spectral Hadamard series consumes a genuine all-order commutator bound.
This generic statement does not itself establish locality. -/
theorem norm_matrixExp_conj_le_of_commutatorIterate_bound
    (H : Operator D) (hH : H.IsHermitian) (A : Operator D) (z : ℂ)
    (C : ℝ) (hC : 0 ≤ C)
    (hiter : ∀ m : ℕ, ‖hamiltonianCommutatorIterate H m A‖ ≤ C ^ m * (m.factorial : ℝ))
    (hz : ‖z‖ * C < 1) :
    ‖NormedSpace.exp (z • H) * A * NormedSpace.exp ((-z) • H)‖ ≤
      (1 - ‖z‖ * C)⁻¹ := by
  have hnonneg : 0 ≤ ‖z‖ * C := mul_nonneg (norm_nonneg _) hC
  have hsum := hasSum_geometric_of_norm_lt_one
    (show ‖‖z‖ * C‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg hnonneg])
  apply (hasSum_hamiltonianCommutatorIterate H hH A z).norm_le_of_bounded hsum
  intro m
  rw [norm_smul, norm_div, norm_pow]
  have hfac : ‖(m.factorial : ℂ)‖ = (m.factorial : ℝ) := by
    simp
  rw [hfac]
  calc
    _ ≤ (‖z‖ ^ m / (m.factorial : ℝ)) * (C ^ m * (m.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (hiter m) (by positivity)
    _ = _ := by
      have hf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      rw [mul_pow]
      field_simp

end QuantumAlgorithmResearch.GibbsParentHamiltonian
