module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSectorDecomposition
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSupportedCompression
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPauliSingleMismatchGap
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullDiagonalPauliGapBounds
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliSparse
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSourceGap
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry

@[expose] public section

/-! # Exact full gaps for arbitrary diagonal energies and complete local Pauli proposals

The actual fine-sector decomposition separates the one-mismatch blocks
from sectors with at least two mismatches. The former satisfy the actual
population-fiber comparison; the latter receive at least 4 C from the
actual Z proposals. Since the true population gap is at most 4 C, every
coherence vector has energy at least the population minimum times its
squared norm. The earlier population compression and Schur bounds then
identify both complete gaps with that same true minimum.

The quantifiers cover every nonempty register, arbitrary real diagonal
energy tables, positive inverse temperature, and full complex operator
vectors. They do not assert a result for a general noncommuting Hamiltonian.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

variable {n : ℕ}

/-- A vector in one actual fine sector and vanishing on the population
coordinates satisfies the true population-gap lower bound. -/
theorem fullDiagonalPauli_sector_coherence_gap_lowerBound (hn : 0 < n)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β)
    (s : Fin n → Option (ZMod 2)) (w : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ)
    (hs : ∀ p, fullPauliSector n p ≠ s → w p = 0)
    (hwdiag : ∀ i, w (i, i) = 0) :
    fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq w ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) w := by
  classical
  by_cases hw : w = 0
  · simp [hw, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh]
  obtain ⟨p, hp⟩ : ∃ p, w p ≠ 0 := by
    by_contra he
    apply hw
    funext p
    by_contra hp
    exact he ⟨p, hp⟩
  have hps : fullPauliSector n p = s := by
    by_contra h
    exact hp (hs p h)
  have hpne : p.1 ≠ p.2 := by
    intro he
    rcases p with ⟨a, b⟩
    change a = b at he
    subst b
    exact hp (hwdiag a)
  have hpos := fullPauliMismatchCount_pos n p.1 p.2 hpne
  by_cases hone : fullPauliMismatchCount n p.1 p.2 = 1
  · obtain ⟨j, a, hpa⟩ := fullPauliSector_of_mismatchCount_one n p hone
    apply fullRayleigh_lower_supported_injection
      (fullPauliSingleMismatchCoord n j a)
      (fullPauliSingleMismatchCoord_injective n j a)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))
      (fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))
    · intro v
      exact fullPauliSingleMismatch_gap_quadratic n j a lam hβ v
    · intro q hq
      apply hs q
      intro hqs
      apply hq
      exact (fullPauliSingleMismatchCoord_range_iff n j a q).mp
        (hqs.trans (hps.symm.trans hpa))
  · have htwo : 2 ≤ fullPauliMismatchCount n p.1 p.2 := by omega
    have hmass := fullPauliXYZ_plain_mismatch_lowerBound lam hβ 2 w (by
      intro q hq
      have hqs : fullPauliSector n q = s := by
        by_contra h
        exact hq (hs q h)
      rw [fullPauliMismatchCount_eq_of_sector_eq n q p (hqs.trans hps.symm)]
      exact htwo)
    have hpop := mul_le_mul_of_nonneg_right
      (fullDiagonalPauli_populationGap_le_fourC hn lam β) (Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_nonneg w)
    norm_num only [Nat.cast_ofNat] at hmass
    nlinarith

/-- Every full complex coherence vector obeys the true population-gap
floor. Its fine sectors are summed using their actual matrix invariance. -/
theorem fullDiagonalPauli_coherence_population_gap_lowerBound (hn : 0 < n)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β)
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) (hz : ∀ i, z (i, i) = 0) :
    fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) z := by
  classical
  apply fullRayleigh_lower_of_sectors_vanishing (fullPauliSector n)
    (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))
    (fullDiagonalPauli_off_sector n lam β (fun _ => 1))
    (fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) {p | p.1 = p.2}
  · intro s w hs hw
    apply fullDiagonalPauli_sector_coherence_gap_lowerBound hn lam hβ s w hs
    intro i
    exact hw (i, i) rfl
  · rintro ⟨a, b⟩ hab
    change a = b at hab
    subst b
    exact hz a

/-- The actual plain full-space gap is at least the true population gap,
with no additional bound on the latter assumed. -/
theorem fullDiagonalPauli_populationGap_le_plainGap (hn : 0 < n)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β) :
    fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) := by
  have h := fullSourcePlainGap_monomial_lower_of_coherence
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim_ge_two n hn) lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_oneSparse n) (fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))
    (fullDiagonalPauli_coherence_population_gap_lowerBound hn lam hβ)
  simpa only [min_self] using h

/-- Both actual complete parents have exactly the true population gap for
arbitrary computational-basis diagonal energies and all positive β. -/
theorem fullDiagonalPauli_gaps_eq_population (hn : 0 < n)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) =
        fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) =
        fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) := by
  have hl := fullDiagonalPauli_populationGap_le_plainGap hn lam hβ
  have hchain := fullDiagonalPauli_population_gap_chain hn lam hβ
  constructor
  · exact le_antisymm (hchain.2.2.1.trans hchain.2.2.2.1) hl
  · exact le_antisymm hchain.2.2.2.1 (hl.trans hchain.2.2.1)

theorem fullDiagonalPauli_plainGap_eq_dampedGap (hn : 0 < n)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) := by
  have he := fullDiagonalPauli_gaps_eq_population hn lam hβ
  exact he.1.trans he.2.symm

end QuantumAlgorithmResearch.GibbsParentHamiltonian
