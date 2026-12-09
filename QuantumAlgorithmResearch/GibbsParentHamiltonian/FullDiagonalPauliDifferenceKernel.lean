module

public import Qatlib.Concepts.GibbsSource.SourceForms.FullMonomialDomination
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPauliDephasing
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPopulationDecomposition
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPopulationSpectrum
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliSparse
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGibbs
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceRayleighGap

@[expose] public section

/-! # Exact Gibbs kernel of the diagonal Pauli comparison difference

The actual difference `(3/2) G_plain - G_damped` contains half of the
source-derived Z dephasing matrix. The remaining X/Y differences are
positive by their actual one-sparse source domination. Consequently every
coherence vector receives at least C times its squared norm. On population
the same difference is exactly half of the common population matrix.

The exact population/coherence split therefore determines the difference
kernel without the separate exact-gap theorem: for every register size and
positive inverse temperature it is precisely the complex Gibbs line. The
reference-orthogonal lower bound is positive for every nonempty register;
it is a finite-instance bound, not a uniform absolute spectral gap.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

variable {n : ℕ}

/-- The actual complete-source comparison difference, with the physical
normalization of both parents unchanged. -/
noncomputable def fullDiagonalPauliDifference
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) :
    Matrix (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) ℂ :=
  (3 / 2 : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) -
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)

theorem fullDiagonalPauliDifference_posSemidef
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) :
    (fullDiagonalPauliDifference lam β).PosSemidef :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_monomial_domination lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_oneSparse n)

/-- Removing half the actual Z matrix leaves exactly the independent
positive X/Y comparison differences. This holds for arbitrary real β. -/
theorem fullDiagonalPauliDifference_sub_half_Z_posSemidef
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) :
    (fullDiagonalPauliDifference lam β -
      (1 / 2 : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n)).PosSemidef := by
  have hk : (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) 0 = 1 := by
    norm_num [Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_self]
  have hZ : Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n) := by
    rw [fullPauliZ_gram_eq_diagonal lam β _ hk,
      fullPauliZ_gram_eq_diagonal lam β _ rfl]
  have he : fullDiagonalPauliDifference lam β -
      (1 / 2 : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n) =
      ((3 / 2 : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX n) -
        Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX n)) +
      ((3 / 2 : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY n) -
        Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY n)) := by
    rw [fullDiagonalPauliDifference, fullPauliXYZ_gram_split,
      fullPauliXYZ_gram_split, hZ]
    ext p q
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [he]
  exact (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_monomial_domination lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX n)
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX_oneSparse n)).add
      (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_monomial_domination lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY n)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_oneSparse n))

theorem fullDiagonalPauliDifference_rayleigh
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullDiagonalPauliDifference lam β) z =
      3 / 2 * Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) z -
        Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) z := by
  have hc : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by norm_num
  rw [fullDiagonalPauliDifference, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_sub, hc, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_real_smul]

/-- Every complex coherence vector has a strictly positive fixed source
mass in the comparison difference, independent of its energy table. -/
theorem fullDiagonalPauliDifference_coherence_lowerBound
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) (hz : ∀ i, z (i, i) = 0) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z ≤ Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullDiagonalPauliDifference lam β) z := by
  have hr := Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_nonneg
    (fullDiagonalPauliDifference_sub_half_Z_posSemidef lam β) z
  have hc : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_sub, hc, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_real_smul] at hr
  have hZ := fullPauliZ_coherence_lowerBound lam β (fun _ => 1) rfl z hz
  linarith

/-- Exact decomposition of the actual difference. Its population part is
one half of the common population parent, including all escape rates. -/
theorem fullDiagonalPauliDifference_rayleigh_split
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullDiagonalPauliDifference lam β) z =
      1 / 2 * Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))
        (fullPopulationPart z) +
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullDiagonalPauliDifference lam β) (fullCoherenceVec z) := by
  have hk : (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) 0 = 1 := by
    norm_num [Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_self]
  simp only [fullDiagonalPauliDifference_rayleigh]
  rw [fullGramMatrix_monomial_rayleigh_split lam β (fun _ => 1) rfl
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_oneSparse n) z,
    fullGramMatrix_monomial_rayleigh_split lam β
      (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) hk
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_oneSparse n) z]
  ring

theorem fullDiagonalPauliDifference_gibbsVector_eq_zero
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) :
    fullDiagonalPauliDifference lam β *ᵥ Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector lam β = 0 := by
  simp only [fullDiagonalPauliDifference, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_gibbsVector_eq_zero, smul_zero, sub_self]

/-- Exact Gibbs-line kernel of the actual comparison difference. This
also includes the zero-site register; no positive-size hypothesis is needed. -/
theorem fullDiagonalPauliDifference_kernel
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β)
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) :
    fullDiagonalPauliDifference lam β *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c • Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector lam β := by
  constructor
  · intro hz
    have hq : Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullDiagonalPauliDifference lam β) z = 0 := by
      simp [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh, hz]
    have hs := fullDiagonalPauliDifference_rayleigh_split lam β z
    have hp := Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_nonneg
      (fullPopulationMatrix_posSemidef lam hβ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))
      (fullPopulationPart z)
    have hc := fullDiagonalPauliDifference_coherence_lowerBound lam β
      (fullCoherenceVec z) (fullCoherenceVec_diagonal z)
    have hcoh : fullCoherenceVec z = 0 := by
      by_contra hne
      have hpos := mul_pos Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos (Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_pos (fullCoherenceVec z) hne)
      linarith
    have hqcoh : Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullDiagonalPauliDifference lam β)
        (fullCoherenceVec z) = 0 := by simp [hcoh, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh]
    have hqpop : Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))
        (fullPopulationPart z) = 0 := by linarith
    have hker := (Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_eq_zero_iff
      (fullPopulationMatrix_posSemidef lam hβ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))
      (fullPopulationPart z)).mp hqpop
    obtain ⟨c, hcpop⟩ := (fullDiagonalPauli_population_kernel n lam hβ
      (fullPopulationPart z)).mp hker
    refine ⟨c, ?_⟩
    have he := fullPopulation_add_coherence z
    rw [hcoh, add_zero] at he
    rw [← he, hcpop, fullDiagonalVec_smul, fullDiagonalVec_populationGibbs]
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, fullDiagonalPauliDifference_gibbsVector_eq_zero, smul_zero]

/-- An explicit lower bound on every Gibbs-orthogonal complex vector.
It is assembled from the true population minimum and the exact Z mass. -/
theorem fullDiagonalPauliDifference_orthogonal_lowerBound
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ)
    (hz : star (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector lam β) ⬝ᵥ z = 0) :
    min (fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) / 2) Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullDiagonalPauliDifference lam β) z := by
  have hp := Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap_mul_normSq_le
    (fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))
    (fullPopulationGibbsVector lam β) (fullPopulationPart z)
    (fullPopulationPart_gibbs_orthogonal lam β z hz)
  have hc := fullDiagonalPauliDifference_coherence_lowerBound lam β
    (fullCoherenceVec z) (fullCoherenceVec_diagonal z)
  have hmp := mul_le_mul_of_nonneg_right
    (min_le_left (fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) / 2) Qatlib.Concepts.GibbsSource.CkgBounds.ckgC)
    (Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_nonneg (fullPopulationPart z))
  have hmc := mul_le_mul_of_nonneg_right
    (min_le_right (fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) / 2) Qatlib.Concepts.GibbsSource.CkgBounds.ckgC)
    (Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_nonneg (fullCoherenceVec z))
  change fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *
    Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq (fullPopulationPart z) ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))
        (fullPopulationPart z) at hp
  rw [fullNormSq_population_coherence, fullDiagonalPauliDifference_rayleigh_split, mul_add]
  nlinarith

/-- Positivity of the displayed finite-instance lower bound, without any
claim of a uniform absolute population gap. -/
theorem fullDiagonalPauliDifference_floor_pos (hn : 0 < n)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β) :
    0 < min (fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) / 2) Qatlib.Concepts.GibbsSource.CkgBounds.ckgC := by
  exact lt_min (div_pos (fullDiagonalPauli_populationGap_pos n hn lam hβ)
    (by norm_num)) Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos

end QuantumAlgorithmResearch.GibbsParentHamiltonian
