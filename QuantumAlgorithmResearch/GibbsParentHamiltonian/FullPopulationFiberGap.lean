module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpaceFiberGap
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPopulationSource
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry

@[expose] public section

/-! # The two-fiber bound for the actual source population matrix

A bijective coordinate change preserves the actual orthogonal Rayleigh
infimum. Applying the two-fiber theorem after such a change gives a lower
bound for the mean of two principal compressions of the complete source
population matrix. The matrix, reference Gibbs vector, and gap are all the
existing actual source objects. No invariant-subspace or gap-equality premise
is imposed on the proposals.
-/

open Qatlib.Foundations.PureStateMath

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem fullStarDot_comp_equiv (e : κ ≃ ι) (g z : ι → ℂ) :
    star (g ∘ e) ⬝ᵥ (z ∘ e) = star g ⬝ᵥ z := by
  change (∑ k, star (g (e k)) * z (e k)) = ∑ i, star (g i) * z i
  exact Equiv.sum_comp e (fun i => star (g i) * z i)

theorem fullNormSq_comp_equiv (e : κ ≃ ι) (z : ι → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq (z ∘ e) = Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z := by
  unfold Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq
  rw [fullStarDot_comp_equiv]

theorem fullMatrix_mulVec_comp_equiv (M : Matrix ι ι ℂ)
    (e : κ ≃ ι) (z : ι → ℂ) :
    M.submatrix e e *ᵥ (z ∘ e) = (M *ᵥ z) ∘ e := by
  rw [Matrix.submatrix_mulVec_equiv]
  have he : (z ∘ e) ∘ e.symm = z := by
    funext i
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rw [he]

theorem fullRayleigh_comp_equiv (M : Matrix ι ι ℂ)
    (e : κ ≃ ι) (z : ι → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (M.submatrix e e) (z ∘ e) = Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M z := by
  unfold Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh
  rw [fullMatrix_mulVec_comp_equiv, fullStarDot_comp_equiv]

theorem fullUnitOrthogonal_comp_equiv (e : κ ≃ ι) (g z : ι → ℂ) :
    z ∘ e ∈ Qatlib.Concepts.GibbsSource.SourceForms.fullUnitOrthogonal (g ∘ e) ↔ z ∈ Qatlib.Concepts.GibbsSource.SourceForms.fullUnitOrthogonal g := by
  change (Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq (z ∘ e) = 1 ∧ star (g ∘ e) ⬝ᵥ (z ∘ e) = 0) ↔ _
  rw [fullNormSq_comp_equiv, fullStarDot_comp_equiv]
  rfl

/-- A bijective relabeling preserves the exact infimum, without assuming
nonemptiness, positive semidefiniteness, or a kernel theorem. -/
theorem fullRayleighGap_comp_equiv (M : Matrix ι ι ℂ)
    (e : κ ≃ ι) (g : ι → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap (M.submatrix e e) (g ∘ e) = Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap M g := by
  have hcomp (z : κ → ℂ) : (z ∘ e.symm) ∘ e = z := by
    funext k
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  unfold Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap
  congr 1
  ext r
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z ∘ e.symm, ?_, ?_⟩
    · apply (fullUnitOrthogonal_comp_equiv e g (z ∘ e.symm)).mp
      simpa only [hcomp] using hz
    · simpa only [hcomp] using (fullRayleigh_comp_equiv M e (z ∘ e.symm)).symm
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z ∘ e, (fullUnitOrthogonal_comp_equiv e g z).mpr hz,
      fullRayleigh_comp_equiv M e z⟩

variable {D : ℕ} {η : Type*} [Fintype η]

/-- A mean of the two actual population-fiber principal matrices is bounded
below by half the actual population gap. The equivalence only selects the
two equal-size coordinate fibers; no matrix identity is supplied as input. -/
theorem fullPopulationFiberAverage_gap_lowerBound [DecidableEq κ]
    (lam : Fin D → ℝ) {β : ℝ} (hβ : 0 < β) (A : η → Operator D)
    (e : (Fin 2 × κ) ≃ Fin D) :
    (fullPairFiberAverage ((fullPopulationMatrix lam β A).submatrix e e) -
      ((fullPopulationGap lam β A / 2 : ℝ) : ℂ) •
        (1 : Matrix κ κ ℂ)).PosSemidef := by
  have h := fullPairFiberAverage_gap_lowerBound
    ((fullPopulationMatrix_posSemidef lam hβ A).submatrix e)
    (fullPopulationGibbsVector lam β ∘ e)
  simpa only [fullRayleighGap_comp_equiv, fullPopulationGap] using h

/-- The corresponding inequality keeps an arbitrary complex fiber vector. -/
theorem fullPopulationFiberAverage_gap_quadratic
    (lam : Fin D → ℝ) {β : ℝ} (hβ : 0 < β) (A : η → Operator D)
    (e : (Fin 2 × κ) ≃ Fin D) (z : κ → ℂ) :
    (fullPopulationGap lam β A / 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh
        (fullPairFiberAverage ((fullPopulationMatrix lam β A).submatrix e e)) z := by
  have h := fullPairFiberAverage_gap_quadratic
    ((fullPopulationMatrix_posSemidef lam hβ A).submatrix e)
    (fullPopulationGibbsVector lam β ∘ e) z
  simpa only [fullRayleighGap_comp_equiv, fullPopulationGap] using h

end QuantumAlgorithmResearch.GibbsParentHamiltonian
