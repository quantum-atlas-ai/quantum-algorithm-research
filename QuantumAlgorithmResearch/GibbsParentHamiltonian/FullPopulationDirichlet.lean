module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPopulationSource
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSourceKernel
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
public import Qatlib.Concepts.GibbsSource.SourceForms.MatrixUnitFactors

@[expose] public section

/-! # Exact Dirichlet form of the actual population compression

On a diagonal input each individual transition factor has exactly one output
matrix unit. Distinct transitions are orthogonal as matrices, including when
their Bohr frequencies coincide. The complete source double sum therefore
reduces to an explicit sum of squared two-coordinate amplitudes. No monomial,
Hermiticity, nondegeneracy, or population-invariance assumption is used.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

variable {D : ℕ}

/-- The two population coordinates seen by the actual transition `E_ij`. -/
noncomputable def fullPopulationAmplitude (lam : Fin D → ℝ) (β : ℝ)
    (z : Fin D → ℂ) (a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) : ℂ :=
  (Real.exp (-(β * Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a) / 4) : ℂ) * z a.2 -
    (Real.exp (β * Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a / 4) : ℂ) * z a.1

@[simp] theorem fullPopulationAmplitude_diag (lam : Fin D → ℝ) (β : ℝ)
    (z : Fin D → ℂ) (i : Fin D) :
    fullPopulationAmplitude lam β z (i, i) = 0 := by
  simp [fullPopulationAmplitude, Qatlib.Concepts.GibbsSource.SourceForms.fullNu]

/-- This is an identity for the actual thermal factor, not a proposed
population graph supplied as a premise. -/
theorem fullTransitionFactor_diagonal (lam : Fin D → ℝ) (β : ℝ)
    (A : Operator D) (a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) (z : Fin D → ℂ) :
    parentFactor (gibbsDiag lam β) (Qatlib.Concepts.GibbsSource.SourceForms.fullTransition A a) (Matrix.diagonal z) =
      matUnit a.1 a.2 (A a.1 a.2 * fullPopulationAmplitude lam β z a) := by
  classical
  ext i j
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullTransition_eq_smul, Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul, Matrix.smul_apply, smul_eq_mul,
    Qatlib.Concepts.GibbsSource.SourceForms.parentFactor_matUnit_entry]
  by_cases hi : i = a.1 <;> by_cases hj : j = a.2 <;>
    simp [matUnit_apply, fullPopulationAmplitude,
      Qatlib.Concepts.GibbsSource.SourceForms.fullNu, hi, hj, eq_comm]

private theorem fullPopulation_matUnit_hsInner (a b : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) (x y : ℂ) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (matUnit a.1 a.2 x) (matUnit b.1 b.2 y) =
      if a = b then star x * y else 0 := by
  classical
  by_cases h₁ : a.1 = b.1 <;> by_cases h₂ : a.2 = b.2 <;>
    simp_all [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_eq_sum, matUnit_apply, apply_ite, ite_and,
      Prod.ext_iff, eq_comm]

/-- Distinct full transition labels are orthogonal on every complex diagonal
input. Coincident frequencies do not identify their output matrix units. -/
theorem fullTransitionFactor_diagonal_hsInner (lam : Fin D → ℝ) (β : ℝ)
    (A : Operator D) (a b : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) (z : Fin D → ℂ) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
      (parentFactor (gibbsDiag lam β) (Qatlib.Concepts.GibbsSource.SourceForms.fullTransition A a) (Matrix.diagonal z))
      (parentFactor (gibbsDiag lam β) (Qatlib.Concepts.GibbsSource.SourceForms.fullTransition A b) (Matrix.diagonal z))).re =
        if a = b then Complex.normSq (A a.1 a.2) *
          Complex.normSq (fullPopulationAmplitude lam β z a) else 0 := by
  rw [fullTransitionFactor_diagonal, fullTransitionFactor_diagonal,
    fullPopulation_matUnit_hsInner]
  by_cases h : a = b
  · subst b
    simp only [if_true]
    rw [show star (A a.1 a.2 * fullPopulationAmplitude lam β z a) *
        (A a.1 a.2 * fullPopulationAmplitude lam β z a) =
        ((Complex.normSq (A a.1 a.2 * fullPopulationAmplitude lam β z a) : ℝ) : ℂ)
      from by rw [mul_comm]; exact Complex.mul_conj _]
    simp only [Complex.ofReal_re, Complex.normSq_mul]
  · simp [h]

variable {ι : Type*} [Fintype ι]

/-- The exact complete-source population Dirichlet form. The physical half
is retained, and the input amplitudes may be arbitrary complex numbers. -/
theorem fullPopulationMatrix_rayleigh_eq_dirichlet_sum
    (lam : Fin D → ℝ) (β : ℝ) (A : ι → Operator D) (z : Fin D → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullPopulationMatrix lam β A) z =
      ∑ P, ∑ a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D,
        (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a) / 2) *
          Complex.normSq (A P a.1 a.2) *
          Complex.normSq (fullPopulationAmplitude lam β z a) := by
  classical
  rw [← fullGramMatrix_plain_population_rayleigh lam β A z,
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_plain_rayleigh_source]
  change (∑ P, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag lam β) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam)
    (Qatlib.Concepts.GibbsSource.SourceForms.fullTransition (A P)) (Matrix.diagonal z)).re) = _
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm, Qatlib.Concepts.GibbsSource.CkgBounds.wplainForm_re_eq]
  simp_rw [fullTransitionFactor_diagonal_hsInner]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- In particular the population compression is nonnegative for arbitrary
real inverse temperature, even without a unique-kernel premise. -/
theorem fullPopulationMatrix_rayleigh_nonneg (lam : Fin D → ℝ) (β : ℝ)
    (A : ι → Operator D) (z : Fin D → ℂ) :
    0 ≤ Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullPopulationMatrix lam β A) z := by
  rw [fullPopulationMatrix_rayleigh_eq_dirichlet_sum]
  exact Finset.sum_nonneg fun P _ => Finset.sum_nonneg fun a _ =>
    mul_nonneg (mul_nonneg (div_nonneg (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β _ _).le (by norm_num))
      (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)

/-- The same exact sum is obtained from the complete damped source on the
same diagonal input, with no change to its normalization. -/
theorem fullGramMatrix_damped_diagonal_dirichlet_sum
    (lam : Fin D → ℝ) (β : ℝ) (A : ι → Operator D) (z : Fin D → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) A)
      (fullDiagonalVec z) =
      ∑ P, ∑ a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D,
        (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a) / 2) *
          Complex.normSq (A P a.1 a.2) *
          Complex.normSq (fullPopulationAmplitude lam β z a) := by
  rw [fullGramMatrix_damped_population_rayleigh,
    fullPopulationMatrix_rayleigh_eq_dirichlet_sum]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
