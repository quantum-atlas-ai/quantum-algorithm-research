module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalFilterEstimates
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# Finite functional calculus in the actual Hermitian spectral coordinates

Every eigenvalue and matrix entry is retained. A matrix commuting with T
also commutes with any scalar function of T, including when T has repeated
eigenvalues. Applying this twice transports a scalar commutator estimate
through the same physical Gibbs sandwich without assuming a common basis.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

/-- Full finite spectral calculus of the actual Hermitian matrix T. -/
noncomputable def hermFunctionalCalculus (T : Operator D) (hT : T.IsHermitian)
    (f : ℝ → ℂ) : Operator D :=
  Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates T hT (Matrix.diagonal (fun i => f (hT.eigenvalues i)))

theorem hermEnergyCoordinates_injective (T : Operator D) (hT : T.IsHermitian) :
    Function.Injective (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates T hT) := by
  intro A B h
  have h' := congrArg (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates T hT) h
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.hermPhysical_energy_inverse] using h'

theorem hermEnergyCoordinates_hermFunctionalCalculus
    (T : Operator D) (hT : T.IsHermitian) (f : ℝ → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates T hT (hermFunctionalCalculus T hT f) =
      Matrix.diagonal (fun i => f (hT.eigenvalues i)) :=
  Qatlib.Concepts.GibbsSource.SourceForms.hermEnergy_physical_inverse T hT _

theorem hermFunctionalCalculus_id (T : Operator D) (hT : T.IsHermitian) :
    hermFunctionalCalculus T hT (fun x => (x : ℂ)) = T := by
  apply hermEnergyCoordinates_injective T hT
  rw [hermEnergyCoordinates_hermFunctionalCalculus, hermEnergyCoordinates_hamiltonian]

theorem hermFunctionalCalculus_mul
    (T : Operator D) (hT : T.IsHermitian) (f g : ℝ → ℂ) :
    hermFunctionalCalculus T hT (fun x => f x * g x) =
      hermFunctionalCalculus T hT f * hermFunctionalCalculus T hT g := by
  apply hermEnergyCoordinates_injective T hT
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates_mul, hermEnergyCoordinates_hermFunctionalCalculus,
    Matrix.diagonal_mul_diagonal]

/-- The finite calculus agrees with Mathlib's actual matrix exponential. -/
theorem hermFunctionalCalculus_complex_exp
    (T : Operator D) (hT : T.IsHermitian) (z : ℂ) :
    hermFunctionalCalculus T hT (fun x => Complex.exp (z * (x : ℂ))) =
      NormedSpace.exp (z • T) := by
  simpa only [hermFunctionalCalculus, Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates] using
    (matrixExp_smul_hermSpectral T hT z).symm

theorem hermFunctionalCalculus_real_exp
    (T : Operator D) (hT : T.IsHermitian) (s : ℝ) :
    hermFunctionalCalculus T hT (fun x => (Real.exp (s * x) : ℂ)) =
      NormedSpace.exp ((s : ℂ) • T) := by
  simpa only [← Complex.ofReal_mul, ← Complex.ofReal_exp] using
    hermFunctionalCalculus_complex_exp T hT (s : ℂ)

/-- A centralizer preserves every scalar spectral function, including degeneracies. -/
theorem commute_diagonal_function_of_commute
    (tau : Fin D → ℝ) (f : ℝ → ℂ) (A : Operator D)
    (hcomm : Commute A (Matrix.diagonal (fun i => (tau i : ℂ)))) :
    Commute A (Matrix.diagonal (fun i => f (tau i))) := by
  change A * Matrix.diagonal (fun i => f (tau i)) =
    Matrix.diagonal (fun i => f (tau i)) * A
  ext i j
  have hij := congrArg (fun X : Operator D => X i j) hcomm.eq
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij ⊢
  by_cases ha : A i j = 0
  · simp only [ha, zero_mul, mul_zero]
  · have he : (tau j : ℂ) = (tau i : ℂ) := by
      apply mul_left_cancel₀ ha
      simpa only [mul_comm] using hij
    have he' : tau j = tau i := by exact_mod_cast he
    rw [he']
    exact mul_comm _ _

/-- Commutation is derived in T's own complete spectral coordinates. -/
theorem commute_hermFunctionalCalculus_of_commute
    (T : Operator D) (hT : T.IsHermitian) (A : Operator D)
    (hcomm : Commute A T) (f : ℝ → ℂ) :
    Commute A (hermFunctionalCalculus T hT f) := by
  have hd : Commute (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates T hT A)
      (Matrix.diagonal (fun i => (hT.eigenvalues i : ℂ))) := by
    change Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates T hT A *
      Matrix.diagonal (fun i => (hT.eigenvalues i : ℂ)) =
      Matrix.diagonal (fun i => (hT.eigenvalues i : ℂ)) * Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates T hT A
    rw [← hermEnergyCoordinates_hamiltonian T hT,
      ← Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates_mul, ← Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates_mul, hcomm.eq]
  have hf := commute_diagonal_function_of_commute hT.eigenvalues f
    (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates T hT A) hd
  change A * hermFunctionalCalculus T hT f = hermFunctionalCalculus T hT f * A
  apply hermEnergyCoordinates_injective T hT
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates_mul, hermEnergyCoordinates_hermFunctionalCalculus]
    using hf.eq

/-- The existing quarter-Gibbs matrix is a scalar function of the same total H. -/
theorem fourthRoot_hermGibbs_eq_hermFunctionalCalculus
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) :
    fourthRoot (hermGibbs H hH β) = hermFunctionalCalculus H hH
      (fun x => (Real.sqrt (Real.sqrt (Real.exp (-(β * x)) /
        ∑ j : Fin D, Real.exp (-(β * hH.eigenvalues j)))) : ℂ)) := by
  have hroot : fourthRoot (gibbsDiag hH.eigenvalues β) =
      Matrix.diagonal (fun i => (Real.sqrt (Real.sqrt
        (Real.exp (-(β * hH.eigenvalues i)) /
          ∑ j : Fin D, Real.exp (-(β * hH.eigenvalues j)))) : ℂ)) := by
    unfold gibbsDiag
    exact fourthRoot_diagonal _ (fun i => gibbsDiag_entry_nonneg hH.eigenvalues β i)
  change fourthRoot (hermUnitary H hH * gibbsDiag hH.eigenvalues β *
    (hermUnitary H hH)ᴴ) = _
  rw [fourthRoot_conj _ _ (hermUnitary_star_mul H hH) (gibbsDiag_nonneg _ _), hroot]
  rfl

/-- No common eigenbasis is supplied: the actual Gibbs quarter root commutes. -/
theorem commute_fourthRoot_hermGibbs_of_commute
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D)
    (hcomm : Commute A H) :
    Commute A (fourthRoot (hermGibbs H hH β)) := by
  rw [fourthRoot_hermGibbs_eq_hermFunctionalCalculus]
  exact commute_hermFunctionalCalculus_of_commute H hH A hcomm _

end QuantumAlgorithmResearch.GibbsParentHamiltonian
