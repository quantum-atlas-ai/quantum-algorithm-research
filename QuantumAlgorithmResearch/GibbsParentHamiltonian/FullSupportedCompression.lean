module

public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.SiteFlipDomination

@[expose] public section

/-! # Exact compression of image-supported complex vectors

An injective coordinate map identifies a principal compression with the
full quadratic form on vectors supported in its image. These equalities
retain the complex coordinates and do not assume that the image is an
invariant subspace. Invariance is needed separately when combining blocks.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A finite sum supported in an injective image can be reindexed by its
source without any cardinality or nonemptiness hypothesis. -/
theorem fullSum_supported_injection {α : Type*} [AddCommMonoid α]
    (e : κ → ι) (he : Function.Injective e) (f : ι → α)
    (hf : ∀ i, i ∉ Set.range e → f i = 0) :
    (∑ i, f i) = ∑ k, f (e k) := by
  classical
  calc
    (∑ i, f i) = ∑ i ∈ Finset.univ.image e, f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      apply hf i
      rintro ⟨k, rfl⟩
      exact hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    _ = ∑ k, f (e k) := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact he hab

theorem fullNormSq_supported_injection (e : κ → ι)
    (he : Function.Injective e) (z : ι → ℂ)
    (hz : ∀ i, i ∉ Set.range e → z i = 0) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z = Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq (fun k => z (e k)) := by
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_eq_sum, Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_eq_sum]
  apply fullSum_supported_injection e he
  intro i hi
  simp [hz i hi]

/-- The full quadratic evaluation equals that of the actual principal
compression when the vector vanishes outside the coordinate image. -/
theorem fullRayleigh_supported_injection (e : κ → ι)
    (he : Function.Injective e) (M : Matrix ι ι ℂ) (z : ι → ℂ)
    (hz : ∀ i, i ∉ Set.range e → z i = 0) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M z = Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (M.submatrix e e) (fun k => z (e k)) := by
  unfold Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh
  apply congrArg Complex.re
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix, Matrix.of_apply, Pi.star_apply]
  rw [fullSum_supported_injection e he
    (fun i => star (z i) * ∑ j, M i j * z j) (by
      intro i hi
      simp [hz i hi])]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  exact fullSum_supported_injection e he (fun j => M (e k) j * z j) (by
    intro j hj
    simp [hz j hj])

/-- Transport a proved compressed lower bound back to the supported full
vector. This is exact coordinate transport, with no spectral comparison. -/
theorem fullRayleigh_lower_supported_injection (e : κ → ι)
    (he : Function.Injective e) (M : Matrix ι ι ℂ) (r : ℝ)
    (hblock : ∀ w : κ → ℂ,
      r * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq w ≤ Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (M.submatrix e e) w)
    (z : ι → ℂ) (hz : ∀ i, i ∉ Set.range e → z i = 0) :
    r * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z ≤ Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M z := by
  rw [fullNormSq_supported_injection e he z hz,
    fullRayleigh_supported_injection e he M z hz]
  exact hblock _

end QuantumAlgorithmResearch.GibbsParentHamiltonian
