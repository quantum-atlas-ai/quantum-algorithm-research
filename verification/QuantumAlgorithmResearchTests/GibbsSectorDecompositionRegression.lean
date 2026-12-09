import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSectorDecomposition
import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSupportedCompression
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry


namespace QuantumAlgorithmResearchTests.GibbsSectorDecompositionRegression

open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

-- Labels may have empty fibers. This concrete Fin 2 → Fin 3 map leaves
-- label 2 empty, while the matrix has genuinely complex diagonal entries.
example (z : Fin 2 → ℂ) :
    (∑ s : Fin 3,
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Matrix.diagonal (fun i : Fin 2 =>
        if i = 0 then (1 : ℂ) + Complex.I else 2 - Complex.I))
        (fun i : Fin 2 => if (⟨i.val, by omega⟩ : Fin 3) = s then z i else 0)) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Matrix.diagonal (fun i : Fin 2 =>
        if i = 0 then (1 : ℂ) + Complex.I else 2 - Complex.I)) z := by
  apply fullRayleigh_sector_sum (fun i : Fin 2 => (⟨i.val, by omega⟩ : Fin 3))
  intro i j hij
  have hne : i ≠ j := by
    intro h
    subst j
    exact hij rfl
  simp [hne]

-- Arbitrary complex vectors split orthogonally for every finite label map.
example {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    (f : ι → σ) (z : ι → ℂ) :
    (∑ s, (star (fun i => if f i = s then z i else (0 : ℂ)) ⬝ᵥ
      (fun i => if f i = s then z i else (0 : ℂ))).re) = (star z ⬝ᵥ z).re :=
  fullNormSq_sector_sum f z

-- Projection commutes with the actual supplied matrix, without requiring
-- either Hermiticity or a positive-semidefinite premise.
example {ι σ : Type*} [Fintype ι] [DecidableEq σ]
    (f : ι → σ) (M : Matrix ι ι ℂ)
    (hM : ∀ i j, f i ≠ f j → M i j = 0) (s : σ) (z : ι → ℂ) :
    M *ᵥ (fun i => if f i = s then z i else 0) =
      (fun i => if f i = s then (M *ᵥ z) i else 0) :=
  fullSectorPart_mulVec f M hM s z

-- Image-supported compression preserves the complete complex evaluation;
-- the submatrix is written literally and need not be invariant.
example {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ → ι) (he : Function.Injective e) (M : Matrix ι ι ℂ) (z : ι → ℂ)
    (hz : ∀ i, i ∉ Set.range e → z i = 0) :
    (star z ⬝ᵥ (M *ᵥ z)).re =
      (star (fun k => z (e k)) ⬝ᵥ
        ((fun k l => M (e k) (e l)) *ᵥ (fun k => z (e k)))).re :=
  fullRayleigh_supported_injection e he M z hz

-- This norm transport also permits an empty source, in which case the
-- support premise forces every full coordinate to vanish.
example {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ → ι) (he : Function.Injective e) (z : ι → ℂ)
    (hz : ∀ i, i ∉ Set.range e → z i = 0) :
    (∑ i, Complex.normSq (z i)) = ∑ k, Complex.normSq (z (e k)) := by
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_eq_sum] using fullNormSq_supported_injection e he z hz

end QuantumAlgorithmResearchTests.GibbsSectorDecompositionRegression
