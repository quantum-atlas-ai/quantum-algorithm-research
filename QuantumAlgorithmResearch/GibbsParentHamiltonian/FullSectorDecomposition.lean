module

public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.SiteFlipDomination

@[expose] public section

/-! # Exact finite-sector decomposition of complex quadratic forms

A coordinate label partitions the full complex vector space. If the
actual matrix has no entries between distinct labels, its quadratic form
is the sum of the quadratic forms of the supported parts. The result does
not require Hermiticity, positivity, or nonempty individual sectors.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]

/-- Keep exactly the coordinates with the specified label. -/
def fullSectorPart (f : ι → σ) (s : σ) (z : ι → ℂ) : ι → ℂ :=
  fun i => if f i = s then z i else 0

omit [Fintype ι] [Fintype σ] in
theorem fullSectorPart_supported (f : ι → σ) (s : σ) (z : ι → ℂ)
    (i : ι) (hi : f i ≠ s) : fullSectorPart f s z i = 0 := by
  simp [fullSectorPart, hi]

omit [Fintype ι] in
theorem fullSectorPart_sum (f : ι → σ) (z : ι → ℂ) :
    (∑ s, fullSectorPart f s z) = z := by
  classical
  funext i
  simp [fullSectorPart]

/-- The squared norm splits exactly, including empty sectors. -/
theorem fullNormSq_sector_sum (f : ι → σ) (z : ι → ℂ) :
    (∑ s, Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq (fullSectorPart f s z)) = Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z := by
  classical
  simp_rw [Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [fullSectorPart, apply_ite]

omit [Fintype σ] in
/-- Coordinate projection commutes with a matrix whose entries respect
the labels. No symmetry assumption is needed. -/
theorem fullSectorPart_mulVec (f : ι → σ) (M : Matrix ι ι ℂ)
    (hM : ∀ i j, f i ≠ f j → M i j = 0) (s : σ) (z : ι → ℂ) :
    M *ᵥ fullSectorPart f s z = fullSectorPart f s (M *ᵥ z) := by
  classical
  funext i
  by_cases hi : f i = s
  · simp only [Matrix.mulVec, dotProduct, fullSectorPart, if_pos hi]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : f j = s
    · simp [hj]
    · have hij : f i ≠ f j := fun he => hj (he.symm.trans hi)
      simp [hj, hM i j hij]
  · simp only [Matrix.mulVec, dotProduct, fullSectorPart, if_neg hi]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : f j = s
    · have hij : f i ≠ f j := fun he => hi (he.trans hj)
      simp [hj, hM i j hij]
    · simp [hj]

omit [Fintype σ] in
theorem fullSectorPart_rayleigh (f : ι → σ) (M : Matrix ι ι ℂ)
    (hM : ∀ i j, f i ≠ f j → M i j = 0) (s : σ) (z : ι → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M (fullSectorPart f s z) =
      ∑ i, if f i = s then (star (z i) * (M *ᵥ z) i).re else 0 := by
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh, fullSectorPart_mulVec f M hM s z]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : f i = s <;> simp [fullSectorPart, hi]

/-- The actual quadratic form is the sum of its sector evaluations. -/
theorem fullRayleigh_sector_sum (f : ι → σ) (M : Matrix ι ι ℂ)
    (hM : ∀ i j, f i ≠ f j → M i j = 0) (z : ι → ℂ) :
    (∑ s, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M (fullSectorPart f s z)) = Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M z := by
  classical
  simp_rw [fullSectorPart_rayleigh f M hM]
  rw [Finset.sum_comm]
  simp [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh, dotProduct, Complex.re_sum]

/-- A common lower bound on vectors supported in each sector is a lower
bound on every vector. The supplied hypotheses refer to the actual matrix. -/
theorem fullRayleigh_lower_of_sectors (f : ι → σ) (M : Matrix ι ι ℂ)
    (hM : ∀ i j, f i ≠ f j → M i j = 0) (r : ℝ)
    (hsector : ∀ (s : σ) (w : ι → ℂ), (∀ i, f i ≠ s → w i = 0) →
      r * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq w ≤ Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M w) (z : ι → ℂ) :
    r * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z ≤ Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M z := by
  calc
    r * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z = ∑ s, r * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq (fullSectorPart f s z) := by
      rw [← Finset.mul_sum, fullNormSq_sector_sum]
    _ ≤ ∑ s, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M (fullSectorPart f s z) := by
      apply Finset.sum_le_sum
      intro s _
      exact hsector s (fullSectorPart f s z) (fullSectorPart_supported f s z)
    _ = Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M z := fullRayleigh_sector_sum f M hM z

/-- The same assembly restricted to vectors vanishing on a distinguished
coordinate set. Each sector projection preserves this vanishing condition. -/
theorem fullRayleigh_lower_of_sectors_vanishing
    (f : ι → σ) (M : Matrix ι ι ℂ)
    (hM : ∀ i j, f i ≠ f j → M i j = 0) (r : ℝ) (V : Set ι)
    (hsector : ∀ (s : σ) (w : ι → ℂ), (∀ i, f i ≠ s → w i = 0) →
      (∀ i ∈ V, w i = 0) → r * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq w ≤ Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M w)
    (z : ι → ℂ) (hz : ∀ i ∈ V, z i = 0) :
    r * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z ≤ Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M z := by
  calc
    r * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z = ∑ s, r * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq (fullSectorPart f s z) := by
      rw [← Finset.mul_sum, fullNormSq_sector_sum]
    _ ≤ ∑ s, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M (fullSectorPart f s z) := by
      apply Finset.sum_le_sum
      intro s _
      apply hsector s (fullSectorPart f s z) (fullSectorPart_supported f s z)
      intro i hi
      simp [fullSectorPart, hz i hi]
    _ = Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M z := fullRayleigh_sector_sum f M hM z

end QuantumAlgorithmResearch.GibbsParentHamiltonian
