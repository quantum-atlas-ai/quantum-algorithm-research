module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullMonomialPopulation
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliSparse
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSourceGap
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGibbs
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceRayleighGap
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceRayleighMinimum

@[expose] public section

/-! # Population and coherence decomposition of the actual source

The coordinate projections are orthogonal on the full complex space. For
actual monomial proposals, the already derived cross-block zeros give an
exact sum of the two quadratic forms. A lower bound on coherence can then
be combined with the true population gap, without assuming that population
is the slowest sector.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

variable {D : ℕ} {ι : Type*} [Fintype ι]

/-- The diagonal coordinates of a full complex operator vector. -/
def fullPopulationPart (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → ℂ) : Fin D → ℂ := fun i => z (i, i)

/-- The complementary off-diagonal coordinates, retaining complex phases. -/
def fullCoherenceVec (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → ℂ) : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → ℂ :=
  fun p => if p.1 = p.2 then 0 else z p

@[simp] theorem fullCoherenceVec_diagonal (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → ℂ) (i : Fin D) :
    fullCoherenceVec z (i, i) = 0 := by simp [fullCoherenceVec]

theorem fullPopulation_add_coherence (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → ℂ) :
    fullDiagonalVec (fullPopulationPart z) + fullCoherenceVec z = z := by
  funext p
  rcases p with ⟨a, b⟩
  by_cases hab : a = b
  · subst b
    simp [fullDiagonalVec, Qatlib.Concepts.GibbsSource.SourceForms.fullVec, fullPopulationPart, fullCoherenceVec]
  · simp [fullDiagonalVec, Qatlib.Concepts.GibbsSource.SourceForms.fullVec, fullCoherenceVec, hab]

theorem fullDiagonalVec_starDot_any (g : Fin D → ℂ) (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → ℂ) :
    star (fullDiagonalVec g) ⬝ᵥ z = star g ⬝ᵥ fullPopulationPart z := by
  classical
  simp [dotProduct, fullDiagonalVec, Qatlib.Concepts.GibbsSource.SourceForms.fullVec, fullPopulationPart,
    Matrix.diagonal_apply, Fintype.sum_prod_type, apply_ite, ite_mul]

theorem fullCoherenceVec_starDot_diagonal (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → ℂ) (g : Fin D → ℂ) :
    star (fullCoherenceVec z) ⬝ᵥ fullDiagonalVec g = 0 := by
  classical
  simp [dotProduct, fullCoherenceVec, fullDiagonalVec, Qatlib.Concepts.GibbsSource.SourceForms.fullVec,
    Matrix.diagonal_apply, Fintype.sum_prod_type, apply_ite, ite_mul]

/-- The split is an orthogonal split of the Hilbert--Schmidt norm. -/
theorem fullNormSq_population_coherence (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z = Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq (fullPopulationPart z) +
      Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq (fullCoherenceVec z) := by
  classical
  rw [← fullNormSq_fullDiagonalVec (fullPopulationPart z)]
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨a, b⟩ _
  by_cases hab : a = b
  · subst b
    simp [fullDiagonalVec, Qatlib.Concepts.GibbsSource.SourceForms.fullVec, fullPopulationPart, fullCoherenceVec]
  · simp [fullDiagonalVec, Qatlib.Concepts.GibbsSource.SourceForms.fullVec, fullCoherenceVec, hab]

theorem fullPopulationPart_gibbs_orthogonal (lam : Fin D → ℝ) (β : ℝ)
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → ℂ) (hz : star (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector lam β) ⬝ᵥ z = 0) :
    star (fullPopulationGibbsVector lam β) ⬝ᵥ fullPopulationPart z = 0 := by
  rw [← fullDiagonalVec_populationGibbs lam β, fullDiagonalVec_starDot_any] at hz
  exact hz

/-- Exact quadratic decomposition for the actual complete monomial source.
Both cross terms vanish; neither Hermiticity nor kernel symmetry is assumed. -/
theorem fullGramMatrix_monomial_rayleigh_split
    (lam : Fin D → ℝ) (β : ℝ) (kern : ℝ → ℝ) (hkern : kern 0 = 1)
    (A : ι → Operator D) (hA : ∀ P, Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse (A P))
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A) z =
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullPopulationMatrix lam β A) (fullPopulationPart z) +
        Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A) (fullCoherenceVec z) := by
  let M := Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A
  let u := fullDiagonalVec (fullPopulationPart z)
  let v := fullCoherenceVec z
  have huv : star u ⬝ᵥ (M *ᵥ v) = 0 := by
    rw [fullDiagonalVec_starDot_any]
    have he : fullPopulationPart (M *ᵥ v) = 0 := by
      funext i
      exact fullGramMatrix_monomial_coherence_mulVec lam β kern A hA v
        (fullCoherenceVec_diagonal z) i
    rw [he, dotProduct_zero]
  have hvu : star v ⬝ᵥ (M *ᵥ u) = 0 := by
    change star (fullCoherenceVec z) ⬝ᵥ
      (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A *ᵥ fullDiagonalVec (fullPopulationPart z)) = 0
    rw [fullGramMatrix_monomial_diagonal_mulVec lam β kern hkern A hA]
    exact fullCoherenceVec_starDot_diagonal z _
  have he : u + v = z := fullPopulation_add_coherence z
  calc
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M z = Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M u + Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M v := by
      rw [← he]
      simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh, Matrix.mulVec_add, star_add, add_dotProduct,
        dotProduct_add, huv, hvu, zero_add, add_zero, Complex.add_re]
    _ = _ := by
      change Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A)
          (fullDiagonalVec (fullPopulationPart z)) + _ = _
      rw [fullRayleigh_fullDiagonalVec, fullPopulationMatrix_kernel lam β kern hkern A]

/-- Combining an actual coherence estimate with the exact population
minimum produces a valid bound on every full Gibbs-orthogonal vector. -/
theorem fullGramMatrix_monomial_lower_of_coherence
    (lam : Fin D → ℝ) (β : ℝ) (kern : ℝ → ℝ) (hkern : kern 0 = 1)
    (A : ι → Operator D) (hA : ∀ P, Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse (A P)) (m : ℝ)
    (hcoh : ∀ w : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → ℂ, (∀ i, w (i, i) = 0) →
      m * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq w ≤ Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A) w)
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → ℂ) (hz : star (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector lam β) ⬝ᵥ z = 0) :
    min (fullPopulationGap lam β A) m * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A) z := by
  have hp := Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap_mul_normSq_le (fullPopulationMatrix lam β A)
    (fullPopulationGibbsVector lam β) (fullPopulationPart z)
    (fullPopulationPart_gibbs_orthogonal lam β z hz)
  have hc := hcoh (fullCoherenceVec z) (fullCoherenceVec_diagonal z)
  have hmp := mul_le_mul_of_nonneg_right (min_le_left (fullPopulationGap lam β A) m)
    (Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_nonneg (fullPopulationPart z))
  have hmc := mul_le_mul_of_nonneg_right (min_le_right (fullPopulationGap lam β A) m)
    (Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_nonneg (fullCoherenceVec z))
  rw [fullGramMatrix_monomial_rayleigh_split lam β kern hkern A hA z,
    fullNormSq_population_coherence z, mul_add]
  exact add_le_add (hmp.trans hp) (hmc.trans hc)

/-- An actual plain coherence estimate bounds the true full Rayleigh gap. -/
theorem fullSourcePlainGap_monomial_lower_of_coherence (hD : 2 ≤ D)
    (lam : Fin D → ℝ) (β : ℝ) (A : ι → Operator D)
    (hA : ∀ P, Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse (A P)) (m : ℝ)
    (hcoh : ∀ w : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → ℂ, (∀ i, w (i, i) = 0) →
      m * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq w ≤ Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) A) w) :
    min (fullPopulationGap lam β A) m ≤ Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap lam β A := by
  obtain ⟨z, hz, he, _⟩ := Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap_attained
    (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) A) (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector lam β)
    (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsUnitOrthogonal_nonempty hD lam β)
  have hb := fullGramMatrix_monomial_lower_of_coherence lam β (fun _ => 1) rfl
    A hA m hcoh z hz.2
  rw [hz.1, mul_one, ← he] at hb
  exact hb

end QuantumAlgorithmResearch.GibbsParentHamiltonian
