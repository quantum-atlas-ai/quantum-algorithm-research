module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPopulationDirichlet
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGibbs

@[expose] public section

/-! # Ground-state transform of the actual population source form

Multiplication by the unnormalized Gibbs square root turns each physical
population amplitude into a positive edge factor times an ordinary difference.
Centering the test function by any constant does not alter those amplitudes.
All test functions may be complex.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

variable {D : ℕ}

@[simp] theorem fullPopulationGibbsVector_apply (lam : Fin D → ℝ) (β : ℝ)
    (i : Fin D) : fullPopulationGibbsVector lam β i =
      (Real.exp (-(β * lam i) / 2) : ℂ) :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector_diag lam β i

/-- The exact Gibbs ground-state transform for a complete transition. -/
theorem fullPopulationAmplitude_gibbs_mul (lam : Fin D → ℝ) (β : ℝ)
    (f : Fin D → ℂ) (a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) :
    fullPopulationAmplitude lam β
      (fun i => fullPopulationGibbsVector lam β i * f i) a =
      (Real.exp (-(β * (lam a.1 + lam a.2)) / 4) : ℂ) * (f a.2 - f a.1) := by
  have hl : Real.exp (-(β * Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a) / 4) *
      Real.exp (-(β * lam a.2) / 2) =
        Real.exp (-(β * (lam a.1 + lam a.2)) / 4) := by
    rw [← Real.exp_add]
    congr 1
    unfold Qatlib.Concepts.GibbsSource.SourceForms.fullNu
    ring
  have hr : Real.exp (β * Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a / 4) *
      Real.exp (-(β * lam a.1) / 2) =
        Real.exp (-(β * (lam a.1 + lam a.2)) / 4) := by
    rw [← Real.exp_add]
    congr 1
    unfold Qatlib.Concepts.GibbsSource.SourceForms.fullNu
    ring
  have hlc : (Real.exp (-(β * Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a) / 4) : ℂ) *
      (Real.exp (-(β * lam a.2) / 2) : ℂ) =
        (Real.exp (-(β * (lam a.1 + lam a.2)) / 4) : ℂ) := by exact_mod_cast hl
  have hrc : (Real.exp (β * Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a / 4) : ℂ) *
      (Real.exp (-(β * lam a.1) / 2) : ℂ) =
        (Real.exp (-(β * (lam a.1 + lam a.2)) / 4) : ℂ) := by exact_mod_cast hr
  simp only [fullPopulationAmplitude, fullPopulationGibbsVector_apply]
  rw [← mul_assoc, ← mul_assoc, hlc, hrc, mul_sub]

@[simp] theorem fullPopulationAmplitude_gibbs (lam : Fin D → ℝ) (β : ℝ)
    (a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) :
    fullPopulationAmplitude lam β (fullPopulationGibbsVector lam β) a = 0 := by
  simpa only [mul_one, sub_self, mul_zero] using
    fullPopulationAmplitude_gibbs_mul lam β (fun _ => 1) a

/-- Subtracting any constant from a Gibbs-weighted test function preserves
its actual thermal edge amplitude, before taking a real part or a norm. -/
theorem fullPopulationAmplitude_gibbs_centered (lam : Fin D → ℝ) (β : ℝ)
    (f : Fin D → ℂ) (c : ℂ) (a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) :
    fullPopulationAmplitude lam β
      (fun i => fullPopulationGibbsVector lam β i * (f i - c)) a =
      (Real.exp (-(β * (lam a.1 + lam a.2)) / 4) : ℂ) * (f a.2 - f a.1) := by
  rw [fullPopulationAmplitude_gibbs_mul]
  congr 1
  ring

variable {ι : Type*} [Fintype ι]

/-- The literal population compression is a weighted difference form after
the proved Gibbs transform, with its original physical half unchanged. -/
theorem fullPopulationMatrix_rayleigh_ground_transform
    (lam : Fin D → ℝ) (β : ℝ) (A : ι → Operator D) (f : Fin D → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullPopulationMatrix lam β A)
      (fun i => fullPopulationGibbsVector lam β i * f i) =
      ∑ P, ∑ a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D,
        (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a) / 2) *
          Complex.normSq (A P a.1 a.2) *
          Real.exp (-(β * (lam a.1 + lam a.2)) / 2) *
          Complex.normSq (f a.2 - f a.1) := by
  rw [fullPopulationMatrix_rayleigh_eq_dirichlet_sum]
  simp_rw [fullPopulationAmplitude_gibbs_mul, Complex.normSq_mul,
    Complex.normSq_ofReal]
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun a _ => ?_
  have he : Real.exp (-(β * (lam a.1 + lam a.2)) / 4) *
      Real.exp (-(β * (lam a.1 + lam a.2)) / 4) =
        Real.exp (-(β * (lam a.1 + lam a.2)) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  ring

end QuantumAlgorithmResearch.GibbsParentHamiltonian
