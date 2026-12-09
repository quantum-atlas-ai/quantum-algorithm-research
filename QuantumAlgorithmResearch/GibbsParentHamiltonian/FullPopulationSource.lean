module

public import Qatlib.Concepts.GibbsSource.SourceForms.FullSourceGapForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSourceGap
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceComparison
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGibbs
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpacePositivity
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceRayleighMinimum
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpaceSechGapTransport

@[expose] public section

/-! # Population compression of the complete source parents

Every diagonal matrix-unit coordinate has zero Bohr frequency. The complete
plain and damped source matrices therefore have exactly the same population
compression. This statement keeps arbitrary complex proposals, repeated
energies, and arbitrary complex population vectors.

The variational upper bounds below only use the diagonal isometric embedding.
They require no population-invariance assumption and do not assert that a
general complete-source gap equals its population compression gap.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

variable {D : ℕ} {ι : Type*} [Fintype ι]

/-- The actual complete plain matrix compressed to diagonal coordinates. -/
noncomputable def fullPopulationMatrix (lam : Fin D → ℝ) (β : ℝ)
    (A : ι → Operator D) : Matrix (Fin D) (Fin D) ℂ :=
  (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) A).submatrix
    (fun i => (i, i)) (fun i => (i, i))

/-- Population amplitudes embedded as a diagonal operator in the full space. -/
def fullDiagonalVec (z : Fin D → ℂ) : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → ℂ :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullVec (Matrix.diagonal z)

noncomputable def fullPopulationGibbsVector (lam : Fin D → ℝ) (β : ℝ) :
    Fin D → ℂ := fun i => Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector lam β (i, i)

theorem fullPopulationMatrix_kernel (lam : Fin D → ℝ) (β : ℝ)
    (kern : ℝ → ℝ) (hkern : kern 0 = 1) (A : ι → Operator D) :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A).submatrix
      (fun i => (i, i)) (fun i => (i, i)) = fullPopulationMatrix lam β A := by
  ext i j
  change Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A (i, i) (j, j) =
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) A (i, i) (j, j)
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_kernel_entry]
  simp [Qatlib.Concepts.GibbsSource.SourceForms.fullNu, hkern]

/-- The physical damped source has the same population compression, with
the same built-in half and no change in normalization. -/
theorem fullPopulationMatrix_damped (lam : Fin D → ℝ) (β : ℝ)
    (A : ι → Operator D) :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) A).submatrix
      (fun i => (i, i)) (fun i => (i, i)) = fullPopulationMatrix lam β A := by
  apply fullPopulationMatrix_kernel
  norm_num [Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_self]

theorem fullDiagonalVec_starDot (g z : Fin D → ℂ) :
    star (fullDiagonalVec g) ⬝ᵥ fullDiagonalVec z = star g ⬝ᵥ z := by
  classical
  simp [dotProduct, fullDiagonalVec, Qatlib.Concepts.GibbsSource.SourceForms.fullVec, Matrix.diagonal_apply,
    Fintype.sum_prod_type, apply_ite, ite_mul]

theorem fullNormSq_fullDiagonalVec (z : Fin D → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq (fullDiagonalVec z) = Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z := by
  unfold Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq
  rw [fullDiagonalVec_starDot]

/-- Compressing a quadratic form is exactly evaluation on the diagonal
embedding; all entries of the input vector may be complex. -/
theorem fullRayleigh_fullDiagonalVec
    (M : Matrix (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) ℂ) (z : Fin D → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M (fullDiagonalVec z) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (M.submatrix (fun i => (i, i)) (fun i => (i, i))) z := by
  classical
  simp [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh, Matrix.mulVec, dotProduct, fullDiagonalVec, Qatlib.Concepts.GibbsSource.SourceForms.fullVec,
    Matrix.diagonal_apply, Fintype.sum_prod_type, Matrix.submatrix,
    apply_ite, ite_mul]

theorem fullDiagonalVec_populationGibbs (lam : Fin D → ℝ) (β : ℝ) :
    fullDiagonalVec (fullPopulationGibbsVector lam β) = Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector lam β := by
  funext p
  simp [fullDiagonalVec, Qatlib.Concepts.GibbsSource.SourceForms.fullVec, Matrix.diagonal_apply, fullPopulationGibbsVector,
    Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector, Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsMatrix]

theorem fullUnitOrthogonal_fullDiagonalVec (lam : Fin D → ℝ) (β : ℝ)
    (z : Fin D → ℂ) (hz : z ∈ Qatlib.Concepts.GibbsSource.SourceForms.fullUnitOrthogonal (fullPopulationGibbsVector lam β)) :
    fullDiagonalVec z ∈ Qatlib.Concepts.GibbsSource.SourceForms.fullUnitOrthogonal (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector lam β) := by
  constructor
  · simpa only [fullNormSq_fullDiagonalVec] using hz.1
  · rw [← fullDiagonalVec_populationGibbs lam β, fullDiagonalVec_starDot]
    exact hz.2

theorem fullGramMatrix_plain_population_rayleigh (lam : Fin D → ℝ) (β : ℝ)
    (A : ι → Operator D) (z : Fin D → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) A) (fullDiagonalVec z) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullPopulationMatrix lam β A) z :=
  fullRayleigh_fullDiagonalVec _ z

theorem fullGramMatrix_damped_population_rayleigh (lam : Fin D → ℝ) (β : ℝ)
    (A : ι → Operator D) (z : Fin D → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) A)
      (fullDiagonalVec z) = Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullPopulationMatrix lam β A) z := by
  rw [fullRayleigh_fullDiagonalVec, fullPopulationMatrix_damped]

theorem fullGramMatrix_parents_diagonal_rayleigh (lam : Fin D → ℝ) (β : ℝ)
    (A : ι → Operator D) (z : Fin D → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) A)
      (fullDiagonalVec z) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) A) (fullDiagonalVec z) := by
  rw [fullGramMatrix_damped_population_rayleigh,
    fullGramMatrix_plain_population_rayleigh]

noncomputable def fullPopulationGap (lam : Fin D → ℝ) (β : ℝ)
    (A : ι → Operator D) : ℝ :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap (fullPopulationMatrix lam β A) (fullPopulationGibbsVector lam β)

/-- The complete plain minimum is at most the minimum over population
vectors. Invariance of the population subspace is unnecessary. -/
theorem fullSourcePlainGap_le_population_of_nonempty (lam : Fin D → ℝ) (β : ℝ)
    (A : ι → Operator D)
    (hS : (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitOrthogonal (fullPopulationGibbsVector lam β)).Nonempty) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap lam β A ≤ fullPopulationGap lam β A := by
  obtain ⟨z, hz, he, _⟩ := Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap_attained
    (fullPopulationMatrix lam β A) (fullPopulationGibbsVector lam β) hS
  have hle := Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap_le (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) A)
    (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector lam β) (fullDiagonalVec z)
    (fullUnitOrthogonal_fullDiagonalVec lam β z hz)
  rw [fullGramMatrix_plain_population_rayleigh, ← he] at hle
  exact hle

/-- The same variational upper bound holds for the actual damped matrix. -/
theorem fullSourceDampedGap_le_population_of_nonempty (lam : Fin D → ℝ) (β : ℝ)
    (A : ι → Operator D)
    (hS : (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitOrthogonal (fullPopulationGibbsVector lam β)).Nonempty) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap lam β A ≤ fullPopulationGap lam β A := by
  obtain ⟨z, hz, he, _⟩ := Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap_attained
    (fullPopulationMatrix lam β A) (fullPopulationGibbsVector lam β) hS
  have hle := Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap_le
    (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) A)
    (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector lam β) (fullDiagonalVec z)
    (fullUnitOrthogonal_fullDiagonalVec lam β z hz)
  rw [fullGramMatrix_damped_population_rayleigh, ← he] at hle
  exact hle

/-- Two population coordinates supply a normalized Gibbs-orthogonal vector. -/
theorem fullPopulationUnitOrthogonal_nonempty (hD : 2 ≤ D)
    (lam : Fin D → ℝ) (β : ℝ) :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitOrthogonal (fullPopulationGibbsVector lam β)).Nonempty := by
  classical
  let i : Fin D := ⟨0, by omega⟩
  let j : Fin D := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have he := congrArg Fin.val h
    dsimp only [i, j] at he
    omega
  let g := fullPopulationGibbsVector lam β
  let z : Fin D → ℂ := Pi.single i (star (g j)) - Pi.single j (star (g i))
  have hgj : g j ≠ 0 := by
    dsimp only [g, fullPopulationGibbsVector]
    rw [Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector_diag]
    exact_mod_cast (Real.exp_ne_zero (-(β * lam j) / 2))
  have hz0 : z ≠ 0 := by
    intro he
    have hi := congrFun he i
    have hs : star (g j) = 0 := by
      simpa [z, hij, Ne.symm hij] using hi
    apply hgj
    simpa only [star_star, star_zero] using congrArg star hs
  have hzorth : star g ⬝ᵥ z = 0 := by
    simp [z, dotProduct, Pi.single_apply, mul_sub, Finset.sum_sub_distrib,
      mul_ite, mul_comm]
  have hn : 0 < Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z := Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_pos z hz0
  have hs : (Real.sqrt (Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z)) ^ 2 = Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z := Real.sq_sqrt hn.le
  have hs0 : Real.sqrt (Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn)
  let c : ℂ := ((Real.sqrt (Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z))⁻¹ : ℝ)
  have hscale : Complex.normSq c * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z = 1 := by
    dsimp only [c]
    rw [Complex.normSq_ofReal]
    calc
      (Real.sqrt (Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z))⁻¹ * (Real.sqrt (Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z))⁻¹ * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z =
          (Real.sqrt (Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z))⁻¹ * (Real.sqrt (Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z))⁻¹ *
            (Real.sqrt (Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z)) ^ 2 := by rw [hs]
      _ = 1 := by field_simp [hs0]
  refine ⟨c • z, ?_, ?_⟩
  · rw [Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_smul, hscale]
  · change star g ⬝ᵥ (c • z) = 0
    rw [dotProduct_smul, hzorth, smul_zero]

theorem fullSourcePlainGap_le_population (hD : 2 ≤ D)
    (lam : Fin D → ℝ) (β : ℝ) (A : ι → Operator D) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap lam β A ≤ fullPopulationGap lam β A :=
  fullSourcePlainGap_le_population_of_nonempty lam β A
    (fullPopulationUnitOrthogonal_nonempty hD lam β)

theorem fullSourceDampedGap_le_population (hD : 2 ≤ D)
    (lam : Fin D → ℝ) (β : ℝ) (A : ι → Operator D) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap lam β A ≤ fullPopulationGap lam β A :=
  fullSourceDampedGap_le_population_of_nonempty lam β A
    (fullPopulationUnitOrthogonal_nonempty hD lam β)


/-- The actual source population compression is positive semidefinite.
No population-invariance or unique-kernel premise is required. -/
theorem fullPopulationMatrix_posSemidef (lam : Fin D → ℝ) {β : ℝ}
    (hβ : 0 < β) (A : ι → Operator D) :
    (fullPopulationMatrix lam β A).PosSemidef :=
  (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_plain_posSemidef hβ lam A).submatrix (fun i => (i, i))

end QuantumAlgorithmResearch.GibbsParentHamiltonian
